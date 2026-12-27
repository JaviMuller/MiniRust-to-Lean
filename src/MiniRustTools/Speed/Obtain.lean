import Lean.Elab.Tactic.RCases

/-!
# `obtain` on long `∃`/`∧` patterns (optimisation)

`obtain ⟨x, h₁, …, hₙ⟩ := e` as one proof term with one new goal. Lean's `rcases` runs `cases` once per component and rewrites, each time, its
substitution of all components so far: quadratic in the length of the pattern, with the whole invariant in every entry. What else a pattern
asks for (`rfl`, `|`, `@`, other types than `∃` and `∧`) is left to `rcases`, after the rest. Same names, same hypotheses.
-/
open Lean Elab Tactic Meta Lean.Elab.Tactic.RCases Lean.Parser.Tactic
namespace MiniRust.FastObtain

/-- The two patterns of an `∃` or `∧` in a tuple `⟨p, ps…⟩`, if it has two parts. -/
def two? : RCasesPatt → Option (RCasesPatt × RCasesPatt)
  | .paren _ p => two? p
  | .alts _ [p] => two? p
  | .tuple _ [p, q] => some (p, q)
  | .tuple ref (p :: q :: r :: ps) => some (p, .tuple ref (q :: r :: ps))
  | _ => none

structure Leaf where
  var : Expr
  pat : RCasesPatt
  /-- For `rcases` afterwards. -/
  later : Bool
deriving Inhabited

partial def go (e ty : Expr) (tgt : Expr) (pat : RCasesPatt) (acc : Array Leaf) (k : Array Leaf → MetaM Expr) : MetaM Expr := do
  let leaf (later : Bool) := k (acc.push ⟨e, pat, later⟩)
  match pat with
  | .one _ n => leaf (n == `rfl)
  | .clear _ => leaf false
  | _ =>
    let some (p, q) := two? pat | leaf true
    let ty ← whnfD ty
    let nm : RCasesPatt → MetaM Name := fun p => do
      match p with | .one _ n => if n == `rfl || n == `_ then mkFreshUserName `h else pure n | _ => mkFreshUserName `h
    match_expr ty with
    | And a b =>
      withLocalDeclD (← nm p) a fun x => do withLocalDeclD (← nm q) b fun y => do
        let body ← go x a tgt p acc fun acc => go y b tgt q acc k
        return mkApp5 (.const ``And.casesOn [Level.zero]) a b (.lam `x ty tgt .default) e (← mkLambdaFVars #[x, y] body)
    | Exists α f =>
      let .const _ us := ty.getAppFn | leaf true
      withLocalDeclD (← nm p) α fun x => do
        let b := (mkApp f x).headBeta
        withLocalDeclD (← nm q) b fun y => do
          let body ← go x α tgt p acc fun acc => go y b tgt q acc k
          return mkApp5 (.const ``Exists.casesOn us) α f (.lam `x ty tgt .default) e (← mkLambdaFVars #[x, y] body)
    | _ => leaf true

def fast (g : MVarId) (e ty : Expr) (pat : RCasesPatt) : TermElabM (List MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let leaves ← IO.mkRef (#[] : Array Leaf)
  let pf ← go e ty tgt pat #[] fun ls => do
    leaves.set ls
    let xs := ls.map (·.var)
    let t ← mkForallFVars xs tgt
    let ng ← g.withContext do mkFreshExprSyntheticOpaqueMVar t (← g.getTag)
    leaves.set (ls.push ⟨ng, default, false⟩)
    return mkAppN ng xs
  let ls ← leaves.get
  let ng := ls.back!.var.mvarId!
  let ls := ls.pop
  g.assign pf
  let (vs, g) ← ng.introNP ls.size
  -- names of what `rcases` does afterwards, stable under its substitutions
  let mut g := g
  let mut todo := #[]
  let mut clears : Array FVarId := if e.isFVar then #[e.fvarId!] else #[]
  for v in vs, l in ls do
    if l.later then
      let n ← mkFreshUserName `later
      g ← g.rename v n
      todo := todo.push (n, l.pat)
    else match l.pat with
      | .clear _ => clears := clears.push v
      | .one ref n => if n != `_ then g.withContext <| Term.addLocalVarInfo ref (mkFVar v)
      | _ => pure ()
  let mut gs := [← tryClearMany' g clears]
  for (n, p) in todo do
    gs := (← gs.mapM fun g => g.withContext do
      -- as an identifier: then `rcases` clears it, as in the original
      rcases #[(none, (mkIdent n).raw)] p g).flatten
  return gs
where tryClearMany' (goal : MVarId) (fvarIds : Array FVarId) : MetaM MVarId := goal.tryClearMany fvarIds

partial def parse (stx : Syntax) : MetaM RCasesPatt :=
  match stx with
  | `(rcasesPatMed| $ps:rcasesPat|*) => return match (← ps.getElems.toList.mapM (parse ·.raw)) with | [p] => p | ps => .alts stx ps
  | `(rcasesPatLo| $pat:rcasesPatMed : $t:term) => return .typed stx (← parse pat) t
  | `(rcasesPatLo| $pat:rcasesPatMed) => parse pat
  | `(rcasesPat| _) => return .one stx `_
  | `(rcasesPat| $h:ident) => return .one h h.getId
  | `(rcasesPat| -) => return .clear stx
  | `(rcasesPat| @$pat) => return .explicit stx (← parse pat)
  | `(rcasesPat| ⟨$ps,*⟩) => return .tuple stx (← ps.getElems.toList.mapM (parse ·.raw))
  | `(rcasesPat| ($pat)) => return .paren stx (← parse pat)
  | _ => Lean.Elab.throwUnsupportedSyntax

partial def nested : RCasesPatt → Bool | .paren _ p => nested p | p => (two? p).isSome

@[tactic Lean.Parser.Tactic.obtain] def obtainFast : Tactic := fun stx => do
  match stx with
  | `(tactic| obtain $pat:rcasesPatMed $[: $ty?]? := $val) =>
    let p ← parse pat
    unless nested p do Lean.Elab.throwUnsupportedSyntax
    let g ← getMainGoal
    g.withContext do
      unless ← isProp (← g.getType) do Lean.Elab.throwUnsupportedSyntax
      let e ← Term.withSynthesize do
        let ty ← ty?.mapM fun t => Term.elabType t
        Term.ensureHasType ty (← Term.elabTerm val ty)
      let e ← instantiateMVars e
      let ty ← match ty? with
        | some t => Term.withSynthesize (Term.elabType t)
        | none => inferType e
      let w ← whnfD ty
      unless w.isAppOf ``And || w.isAppOf ``Exists do Lean.Elab.throwUnsupportedSyntax
      -- a hypothesis that the goal or another hypothesis mentions is replaced there as well: `rcases`
      if e.isFVar then
        if (← collectForwardDeps #[e] false).size > 1 || (← instantiateMVars (← g.getType)).containsFVar e.fvarId! then
          Lean.Elab.throwUnsupportedSyntax
      replaceMainGoal (← fast g e (← instantiateMVars ty) p)
  | _ => Lean.Elab.throwUnsupportedSyntax
end MiniRust.FastObtain
