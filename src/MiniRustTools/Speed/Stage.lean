import MiniRustCore.Step.Run

/-!
# Long executions in less memory (optimisation)

Lean keeps the goals and the proof term of a declaration in memory until its end. These tactics cut a long execution into parts that are released
earlier. They change no statement.

* **Stages.** `noncomputable def A : Stage G := by intro …; stage => tacs` runs `tacs` and stops: the goal that is left, with all its
  hypotheses, becomes the statement `A.1`, and `A.2 : A.1 → G`; the context starts empty there. The next declaration goes on, in the same module
  or in the next one: `theorem B : A.1 := by stage_intro A; tacs` (or `def B : Stage A.1`), and `A.2 B : G`.
* **`minirust_split => tacs`**: the main goal as a theorem of its own, inside one proof.
* **`minirust_prune`**: clear the facts about allocations that are dead.
* **`quiet => tacs`**: without the data that Lean keeps for the editor. **`check_ok`**: stop at the first logged error.
-/

namespace MiniRust

/-- A statement that `G` follows from. -/
def Stage (G : Prop) : Type := { S : Prop // S → G }

open Lean Elab Tactic Meta

/-- `quiet => tacs`: `tacs` without info trees and without a saved state for every tactic. Lean keeps both until the end of the
declaration, with the whole goal at every step. -/
elab "quiet" " => " t:tacticSeq : tactic =>
  Term.withoutTacticIncrementality true <| withEnableInfoTree false <| evalTactic t

/-- Stops the proof when an earlier step logged an error (a call with a side condition left goes on with unknowns). -/
elab "check_ok" : tactic => do
  if (← Lean.Core.getMessageLog).hasErrors then throwError "stopped after the first error"

/-- Proves `Stage G` by `tacs`, which leave one goal: the statement. -/
elab "stage" " => " t:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← whnf (← g.getType)
    let .app (.app (.const ``Subtype _) _) p := tgt | throwError "stage: not a Stage"
    let .lam _ _ (.forallE _ _ G _) _ := p | throwError "stage: not a Stage"
    let top ← mkFreshExprSyntheticOpaqueMVar G
    setGoals [top.mvarId!]
    Term.withoutTacticIncrementality true <| withEnableInfoTree false <| evalTactic t
    let gs ← getUnsolvedGoals
    let [g'] := gs | throwError "stage: {gs.length} goals are left, not one"
    -- the goal left, closed over its whole context
    let (T, xs) ← g'.withContext do
      let mut xs := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail then
          if d.isLet then throwError "stage: a local definition {d.userName}"
          xs := xs.push d.toExpr
      return (← instantiateMVars (← mkForallFVars xs (← instantiateMVars (← g'.getType))), xs)
    if T.hasMVar then throwError "stage: the goal has unknowns"
    if T.hasFVar then throwError "stage: the goal depends on a variable outside its context"
    let pf ← withLocalDeclD `h T fun h => do
      g'.assign (mkAppN h xs)
      mkLambdaFVars #[h] (← instantiateMVars top)
    g.assign (mkApp4 (.const ``Subtype.mk [1]) (mkSort 0) p T pf)
  setGoals []

/-- Starts the next stage: the statement `A.1`, its hypotheses under their names. -/
elab "stage_intro " a:ident : tactic => do
  let c ← realizeGlobalConstNoOverloadWithInfo a
  let g ← getMainGoal
  let T ← instantiateMVars (← g.getType)
  let e ← match T with
    | .proj _ 0 e => pure e
    | _ => if T.isAppOfArity ``Subtype.val 3 then pure T.appArg! else throwError "stage_intro: not the statement of a stage"
  unless e.getAppFn.isConstOf c do throwError "stage_intro: not the statement of {c}"
  let e ← whnfD e
  unless e.isAppOfArity ``Subtype.mk 4 do throwError "stage_intro: {c} has no statement"
  let g ← (← g.change (e.getArg! 2)).cleanup
  let mut n := 0
  let mut t := e.getArg! 2
  repeat
    match t with
    | .forallE _ _ b _ => n := n + 1; t := b
    | .mdata _ b => t := b
    | _ => break
  let (_, g) ← g.introNP n
  replaceMainGoal [g]


/-- Clear what a long execution no longer needs: the hypotheses an earlier one already states, the freshness facts of
the allocations made so far (`noOverlap`), and the facts about the addresses of allocations that are dead or that only
a callee's frame had (integer variables the goal mentions as a dead allocation's address, or not at all). -/
elab "minirust_prune" : tactic => liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  let dead ← IO.mkRef (∅ : FVarIdSet)
  let live ← IO.mkRef (∅ : FVarIdSet)
  Meta.forEachExpr' t fun e => do
    if e.isAppOfArity ``Allocation.mk 8 then
      let a := e.getAppArgs
      if a[3]!.isFVar then
        if a[6]!.isConstOf ``Bool.false then dead.modify (·.insert a[3]!.fvarId!) else live.modify (·.insert a[3]!.fvarId!)
    return true
  let dead ← dead.get
  let live ← live.get
  let used := (collectFVars {} t).fvarSet
  let mut gone : FVarIdSet := ∅
  for d in ← getLCtx do
    if (← whnfR d.type).isConstOf ``Int && !live.contains d.fvarId && (dead.contains d.fvarId || !used.contains d.fvarId) then
      gone := gone.insert d.fvarId
  let mut seen : Std.HashSet Expr := {}
  let mut drop := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if gone.contains d.fvarId then drop := drop.push d.fvarId; continue
    if !(← isProp ty) then continue
    let fs := (collectFVars {} ty).fvarIds
    if (!ty.isForall && seen.contains ty) || (ty.find? fun e => e.isConst && e.constName!.getString! == "noOverlap").isSome || (!fs.isEmpty && fs.all gone.contains) then
      drop := drop.push d.fvarId
    else seen := seen.insert ty
  return [← g.tryClearMany drop]

/-- `minirust_split => tacs`: prove the main goal by `tacs` as an auxiliary theorem over the local context, so that its
proof term is instantiated and checked by the kernel apart from the rest of the proof (the memory of a long symbolic
execution peaks when its whole term is instantiated at the end); the metavariables of `tacs` are dropped afterwards. -/
elab "minirust_split" " => " tacs:tacticSeq : tactic => do
  let g ← getMainGoal
  let mctx ← getMCtx
  let saved ← getGoals
  let c ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasExprMVar then throwError "minirust_split: the goal has metavariables"
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    setGoals [m.mvarId!]
    evalTactic tacs
    let left ← getUnsolvedGoals
    unless left.isEmpty do throwError "minirust_split: {left.length} goals left"
    let pf ← instantiateMVars m
    mkAuxTheorem ty pf
  setMCtx mctx
  setGoals saved
  g.assign c
  replaceMainGoal []

end MiniRust
