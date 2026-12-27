import MiniRustCore.Step.Omega

/-!
# `assumption` without unfolding the memory (optimisation)

Lean's `assumption` compares the goal with every hypothesis up to all definitions: to see that `l[i]? = some a` is not `l[j]? = some b` it unfolds the
lists of allocations, tens of seconds per call with hundreds of hypotheses. For a goal without metavariables, a hypothesis that is the goal up to
reducible definitions is taken first. If there is none, an equation of anything but numbers and propositions is only compared up to instances; every
other goal goes to Lean's `assumption`. A goal with metavariables is left alone, because there the choice of the hypothesis matters.

If that finds nothing, Lean's `assumption` still gets a fixed number of heartbeats (`budget`), so a hypothesis that needs a definition unfolded
is found as before if it is found quickly. The budget is counted, not timed: the result does not depend on the machine.
-/
open Lean Elab Tactic Meta
namespace MiniRust.NearAssumption
/-- Heartbeats for Lean's `assumption` on an equation of lists or allocations: about one second. -/
def budget : Nat := 10000 * 1000

@[no_fallback, tactic Lean.Parser.Tactic.assumption] def assumptionNear : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if !tgt.hasExprMVar then
    -- the same term, then the same up to reducible definitions
    for d in (← getLCtx).decls.toArray.reverse.filterMap id do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type) == tgt then
        g.assign d.toExpr; replaceMainGoal []; return
    let hit ← withReducible do
      (← getLCtx).findDeclRevM? fun d => do
        if d.isImplementationDetail then return none
        if d.type.getAppFn.constName? != tgt.getAppFn.constName? then return none
        if ← isDefEq d.type tgt then return some d.toExpr else return none
    if let some h := hit then
      g.assign h; replaceMainGoal []; return
  let es := (tacticElabAttribute.getEntries (← getEnv) stx.getKind).filter (·.declName != `MiniRust.NearAssumption.assumptionNear)
  let e :: _ := es | throwError "no original for {stx.getKind}"
  -- a lookup in a memory or an equation of lists: hypotheses about other places fail only after the lists are unfolded
  let deep := !tgt.hasExprMVar && match tgt.eq? with
    | some (ty, _, _) => !(MiniRust.Simprocs.isNumType ty) && !ty.isProp
    | none => false
  unless deep do e.value stx; return
  let hit ← withReducibleAndInstances do
    (← getLCtx).findDeclRevM? fun d => do
      if d.isImplementationDetail || !d.type.isAppOfArity ``Eq 3 then return none
      if ← isDefEq d.type tgt then return some d.toExpr else return none
  if let some h := hit then g.assign h; replaceMainGoal []; return
  let s ← saveState
  let limited : TacticM Unit := withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := budget }) (e.value stx)
  let found ← tryCatchRuntimeEx (do limited; pure true) fun _ => do s.restore; pure false
  if (← getOptions).getBool `weak.minirust.profileSteps || minirust.profileSteps.get (← getOptions) then
    MiniRust.Simprocs.profileAppend s!"ASSUMPTION {if found then "found" else "not found"} by the original in its budget"
  unless found do throwError "assumption failed"
end MiniRust.NearAssumption
