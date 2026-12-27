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
  /-- How many leaves there were when the pair with this leaf was opened: `rcases` introduces both halves of a pair at once. -/
  start : Nat
deriving Inhabited

partial def go (e ty : Expr) (tgt : Expr) (pat : RCasesPatt) (acc : Array Leaf) (start : Nat) (k : Array Leaf → MetaM Expr) : MetaM Expr := do
  let leaf (later : Bool) := k (acc.push ⟨e, pat, later, start⟩)
  match pat with
  | .one _ n => leaf (n == `rfl)
  | .clear _ => leaf false
  | _ =>
    let some (p, q) := two? pat | leaf true
    let ty ← whnfD ty
    let nm : RCasesPatt → Name → MetaM Name := fun p x => do
      match p with | .one _ n => if n == `rfl || n == `_ then mkFreshUserName x else pure n | _ => mkFreshUserName x
    match_expr ty with
    | And a b =>
      withLocalDeclD (← nm p `left) a fun x => do withLocalDeclD (← nm q `right) b fun y => do
        let body ← go x a tgt p acc acc.size fun acc' => go y b tgt q acc' acc.size k
        return mkApp5 (.const ``And.casesOn [Level.zero]) a b (.lam `x ty tgt .default) e (← mkLambdaFVars #[x, y] body)
    | Exists α f =>
      let .const _ us := ty.getAppFn | leaf true
      withLocalDeclD (← nm p `w) α fun x => do
        let b := (mkApp f x).headBeta
        withLocalDeclD (← nm q `h) b fun y => do
          let body ← go x α tgt p acc acc.size fun acc' => go y b tgt q acc' acc.size k
          return mkApp5 (.const ``Exists.casesOn us) α f (.lam `x ty tgt .default) e (← mkLambdaFVars #[x, y] body)
    | _ => leaf true

def fast (g : MVarId) (e ty : Expr) (pat : RCasesPatt) : TermElabM (List MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let leaves ← IO.mkRef (#[] : Array Leaf)
  let pf ← go e ty tgt pat #[] 0 fun ls => do
    leaves.set ls
    let xs := ls.map (·.var)
    let t ← mkForallFVars xs tgt
    let ng ← g.withContext do mkFreshExprSyntheticOpaqueMVar t (← g.getTag)
    leaves.set (ls.push ⟨ng, default, false, 0⟩)
    return mkAppN ng xs
  let ls ← leaves.get
  let ng := ls.back!.var.mvarId!
  let ls := ls.pop
  g.assign pf
  let (vs, g) ← ng.introNP ls.size
  -- `rcases` treats the patterns that are left one by one. It opens the pairs behind such a pattern only after it, so their hypotheses come behind those
  -- that a substitution moves: here they go to the end again after each one. Until then they have names that no substitution changes.
  let mut g := g
  let mut todo := #[]
  let mut names : Array (Name × Name × Nat) := #[]
  let mut clears : Array FVarId := if e.isFVar then #[e.fvarId!] else #[]
  for v in vs, l in ls, i in [0:ls.size] do
    if l.later then
      let n ← mkFreshUserName `later
      g ← g.rename v n
      names := names.push (n, n, l.start)
      todo := todo.push (n, l.pat, i)
    else match l.pat with
      | .clear _ => clears := clears.push v
      | .one ref n =>
        if n != `_ then g.withContext <| Term.addLocalVarInfo ref (mkFVar v)
        unless todo.isEmpty do
          let x ← mkFreshUserName `leaf
          names := names.push (x, ← g.withContext v.getUserName, l.start)
          g ← g.rename v x
      | _ => pure ()
  let mut gs := [← tryClearMany' g clears]
  for (n, p, i) in todo do
    gs := (← gs.mapM fun g => g.withContext do
      -- as an identifier: then `rcases` clears it, as in the original
      (← rcases #[(none, (mkIdent n).raw)] p g).mapM (toEnd · (names.filterMap fun (x, _, start) => if start > i then some x else none))).flatten
  gs ← gs.mapM fun g => names.foldlM (init := g) fun g (x, n, _) => do
    match (← g.getDecl).lctx.findFromUserName? x with
    | some d => if x == n then return g else g.rename d.fvarId n
    | none => return g
  return gs
where
  tryClearMany' (goal : MVarId) (fvarIds : Array FVarId) : MetaM MVarId := goal.tryClearMany fvarIds
  /-- The hypotheses of these names (those that are still there) become the last ones, in this order. -/
  toEnd (g : MVarId) (names : Array Name) : MetaM MVarId := g.withContext do
    let lctx ← getLCtx
    let fs := names.filterMap fun n => (lctx.findFromUserName? n).map (·.fvarId)
    let all := lctx.getFVarIds
    if fs.isEmpty || all.extract (all.size - fs.size) all.size == fs then return g
    let (rs, g) ← g.revert fs (preserveOrder := true)
    return (← g.introNP rs.size).2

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
      -- the stated type is elaborated once: the proof can fill in its holes
      let (e, ty) ← Term.withSynthesize do
        let ty ← ty?.mapM fun t => Term.elabType t
        let e ← Term.ensureHasType ty (← Term.elabTerm val ty)
        return (e, ty)
      let e ← instantiateMVars e
      let ty ← instantiateMVars (← match ty with | some ty => pure ty | none => inferType e)
      let w ← whnfD ty
      unless w.isAppOf ``And || w.isAppOf ``Exists do Lean.Elab.throwUnsupportedSyntax
      -- a hypothesis that the goal or another hypothesis mentions is replaced there as well: `rcases`
      if e.isFVar then
        if (← collectForwardDeps #[e] false).size > 1 || (← instantiateMVars (← g.getType)).containsFVar e.fvarId! then
          Lean.Elab.throwUnsupportedSyntax
      replaceMainGoal (← fast g e (← instantiateMVars ty) p)
  | _ => Lean.Elab.throwUnsupportedSyntax
end MiniRust.FastObtain
