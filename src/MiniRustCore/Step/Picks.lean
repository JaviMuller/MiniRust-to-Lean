import MiniRustCore.Step.Profile
import MiniRustLean.Interp

/-!
# Oracle answers as variables

`minirust_gen_picks` replaces every oracle answer `o.pick k d hint pred` in the goal and the hypotheses by a fresh variable `a_k : Int`. The
validity condition of the answer (a hypothesis produced by `minirust_exec`) is generalised with it, so nothing is lost: the oracle is arbitrary
anyway. This keeps the machine state small. Without it, every answer mentions the memory, which mentions the earlier answers, which mention the
earlier memories, and the terms grow exponentially (as trees; `simp` does not preserve sharing).

The abstraction is done with `Expr.replace` (cached by pointer) rather than `generalize` (`kabstract` traverses terms as trees).
-/

namespace MiniRust.Tactic
open Lean Meta Elab Tactic

/-- An oracle answer `Oracle.pick o k d hint pred` without loose bound variables. -/
def isPick (e : Expr) : Bool :=
  e.isAppOfArity ``MiniRust.Oracle.pick 5 && !e.hasLooseBVars

/-- An oracle answer in `e` whose arguments contain no other oracle answer. (`Expr.find?` is
native code with a cache of visited subterms: a search per level of nesting is cheaper than one
traversal written in Lean, which runs interpreted in a proof file.) -/
partial def innermostPick (e : Expr) : Option Expr := do
  let p ← e.find? isPick
  for a in p.getAppArgs do
    if let some q := innermostPick a then return q
  return p

/-- A choice index `base + n₁ + n₂ + …` (numerals `nᵢ`): its base and the sum of the numerals. -/
partial def splitOffset (k : Expr) : Expr × Nat :=
  match k.nat? <|> k.rawNatLit? with
  | some n => (mkNatLit 0, n)
  | none =>
    if k.isAppOfArity ``HAdd.hAdd 6 then
      match k.appArg!.nat? <|> k.appArg!.rawNatLit? with
      | some n => let (b, m) := splitOffset k.appFn!.appArg!; (b, m + n)
      | none => (k, 0)
    else (k, 0)

/-- The name `a_k` for the answer to the `k`-th pick; `a_c_n` for the pick at `c + n` when the
choice counter is a variable `c` (in a summary or a loop invariant). -/
def pickName (p : Expr) : MetaM Name := do
  let k ← instantiateMVars p.getAppArgs[1]!
  let (base, n) := splitOffset k
  if base.nat? == some 0 || base.rawNatLit? == some 0 then return Name.mkSimple s!"a_{n}"
  if base.isFVar then
    let b := (← base.fvarId!.getDecl).userName.eraseMacroScopes
    return Name.mkSimple s!"a_{b}_{n}"
  return `a

/-- Generalise one innermost oracle answer; `none` if there is none. -/
def genOnePick (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let hyps ← (← getLCtx).getFVarIds.filterM fun h => return !(← h.getDecl).isImplementationDetail
  let mut found := innermostPick tgt
  if found.isNone then
    for h in hyps do
      if let some p := innermostPick (← instantiateMVars (← h.getType)) then
        found := some p
        break
  let some p := found | return none
  let deps ← hyps.filterM fun h => return ((← instantiateMVars (← h.getType)).find? (· == p)).isSome
  let name ← pickName p
  let depDecls ← deps.mapM (·.getDecl)
  if ← depDecls.allM fun d => return !d.isLet && (← isProp d.type) then
    -- Fast path: the hypotheses that mention `p` are propositions, so nothing in the context
    -- depends on them. The new goal `∀ x, T₁[x] → … → Tₙ[x] → tgt[x]` lives in the context
    -- without them, and is applied to `p` and their proofs. (`revert` would check every later
    -- hypothesis for dependencies, a traversal of each one per answer: with the memory terms of
    -- `noOverlap` facts, most of the time of `Machine.init` in a program with many functions.)
    let lctx := deps.foldl (fun l h => l.erase h) (← getLCtx)
    let newType ← withLocalDeclD name (mkConst ``Int) fun x => do
      let r (e : Expr) : Expr := e.replace fun e => if e == p then some x else none
      let t' := r tgt
      let types ← depDecls.mapM fun d => return r (← instantiateMVars d.type)
      if (t'.find? (· == p)).isSome || types.any (fun ty => (ty.find? (· == p)).isSome) ||
          !(t'.containsFVar x.fvarId! || types.any (·.containsFVar x.fvarId!)) then
        throwError "minirust_gen_picks: could not abstract the oracle answer{indentExpr p}"
      withLocalDeclsDND (depDecls.zipWith (fun d ty => (d.userName, ty)) types) fun hs =>
        mkForallFVars (#[x] ++ hs) t'
    let ng ← mkFreshExprMVarAt lctx (← getLocalInstances) newType .syntheticOpaque (← g.getTag)
    g.assign (mkAppN ng (#[p] ++ deps.map mkFVar))
    let (_, g') ← ng.mvarId!.introNP (deps.size + 1)
    return some g'
  let (_, g) ← g.revert deps (preserveOrder := true)
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let newType ← withLocalDeclD name (mkConst ``Int) fun x => do
      let t' := t.replace fun e => if e == p then some x else none
      if (t'.find? (· == p)).isSome || !(t'.containsFVar x.fvarId!) then
        throwError "minirust_gen_picks: could not abstract the oracle answer{indentExpr p}"
      mkForallFVars #[x] t'
    let ng ← mkFreshExprSyntheticOpaqueMVar newType (← g.getTag)
    g.assign (mkApp ng p)
    let (_, g') ← ng.mvarId!.introNP (deps.size + 1)
    return some g'

/-- Generalise every oracle answer, innermost first. With `minirust.profileSteps`, the time of
each one goes to `MINIRUST_PROFILE_FILE` (`MiniRust.Simprocs.profileAppend`). -/
def genPicks (g : MVarId) (fuel : Nat := 10000) : MetaM MVarId := do
  match fuel with
  | 0 => throwError "minirust_gen_picks: too many oracle answers"
  | fuel + 1 =>
    let t0 ← IO.monoNanosNow
    let r ← genOnePick g
    if (← getOptions).getBool `weak.minirust.profileSteps || (← getOptions).getBool `minirust.profileSteps then
      if let some g' := r then
        let n ← g'.withContext do return (← getLCtx).getFVarIds.size
        MiniRust.Simprocs.profileAppend
          s!"MINIRUST_GENPICK {((← IO.monoNanosNow) - t0) / 1000000} ms, {n} locals"
    match r with
    | some g' => genPicks g' fuel
    | none => return g

/-- Replace every oracle answer `o.pick k …` by a fresh variable `a_k`. -/
elab "minirust_gen_picks" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← genPicks g]

/-- Clear every hypothesis `x = e` in which `e` contains `x`: as a `simp` lemma (the symbolic
executor passes the hypotheses with `*`) it would rewrite forever. -/
elab "minirust_clear_loops" : tactic => withMainContext do
  let mut g ← getMainGoal
  for h in (← getLCtx).getFVarIds do
    let decl ← h.getDecl
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq? | continue
    if (rhs.find? (· == lhs)).isSome then
      try g ← g.clear h catch _ => pure ()
  replaceMainGoal [g]

/-- `intro` only when the goal is syntactically a `∀`/`→` (plain `intro` unfolds definitions
such as `Exec`, whose body is a `∀`). Fails otherwise. Metadata around the binder is ignored:
`simp` can return the goal as `mdata (∀ …)`, which `Expr.isForall` alone does not recognise (the
symptom: a step that allocates two locals at once leaves `a = 0 → 1 ≤ a' → …` un-introduced,
and the next `minirust_step` fails). -/
elab "minirust_intro1" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.consumeMData.isForall do throwError "minirust_intro1: not a ∀"
  let (_, g) ← (← getMainGoal).intro1
  replaceMainGoal [g]

end MiniRust.Tactic
