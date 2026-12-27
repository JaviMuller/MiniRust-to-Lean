import MiniRustTools.Speed.Segment

/-!
# Long executions in less memory (optimisation)

Lean keeps the goals and the proof term of a declaration in memory until its end. These tactics cut a long execution into parts that are released
earlier. They change no statement.

* **Stages: one execution over several declarations or files.** `noncomputable def A : Stage G := by stage => tacs` runs `tacs` and stops: the goal
  that is left, with all its hypotheses, becomes the statement `A.1`, and `A.2 : A.1 → G`; the context starts empty there. The next declaration goes
  on, in the same module or in one that imports it: `theorem B : A.1 := by stage_intro A; tacs` (or `def B : Stage A.1`), and `A.2 B : G`.
  Example: `src/Examples/Stages/`.
* **`minirust_forget_dead`**, before a cut: the bytes of dead allocations become variables.
* **`minirust_hide h`**: the execution no longer sees the hypothesis `h`; `minirust_unhide h` brings it back.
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
elab (name := quietTactic) "quiet" " => " t:tacticSeq : tactic =>
  quietly <| evalTactic t

/-- Stops the proof when an earlier step logged an error (a call with a side condition left goes on with unknowns). -/
elab "check_ok" : tactic => do
  if (← Lean.Core.getMessageLog).hasErrors then throwError "stopped after the first error"

/-- Proves `Stage G` by `tacs`, which leave one goal: the statement. -/
elab (name := stageTactic) "stage" " => " t:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← whnf (← g.getType)
    let .app (.app (.const ``Subtype _) _) p := tgt | throwError "stage: not a Stage"
    let .lam _ _ (.forallE _ _ G _) _ := p | throwError "stage: not a Stage"
    let top ← mkFreshExprSyntheticOpaqueMVar G
    setGoals [top.mvarId!]
    quietly <| evalTactic t
    let gs ← getUnsolvedGoals
    let [g'] := gs | throwError "stage: {gs.length} goals are left, not one: close the others, or begin a stage for each branch"
    -- the goal left, closed over what the rest can need of its context
    let g' ← tidyVars g' (auto := true)
    let { hyps := xs, closed := T, lets } ← closeGoal g'
    if lets then throwError "stage: the context has a local definition"
    if T.hasMVar then throwError "stage: the goal has unknowns"
    if T.hasFVar then throwError "stage: the goal depends on a variable outside its context"
    let pf ← withLocalDeclD `h T fun h => do
      g'.assign (mkAppN h xs)
      mkLambdaFVars #[h] (← instantiateMVars top)
    g.assign (mkApp4 (.const ``Subtype.mk [1]) (mkSort 0) p T pf)
  setGoals []

initialize do skipInLinters ``quietTactic; skipInLinters ``stageTactic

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

/-- The bytes of the dead allocations in the goal become variables: no step reads them, and written out they make the goal of the next stage longer
with every call. Only the goal changes; a live allocation with the same bytes keeps them. -/
elab "minirust_forget_dead" : tactic => liftMetaTactic1 fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let isDead (e : Expr) : Bool := e.isAppOfArity ``Allocation.mk 8 && (e.getArg! 6).isConstOf ``Bool.false &&
    !(e.getArg! 2).isFVar && !(e.getArg! 2).hasLooseBVars
  let found ← IO.mkRef (#[] : Array Expr)
  Meta.forEachExpr' ty fun e => do
    if isDead e then
      unless (← found.get).contains (e.getArg! 2) do found.modify (·.push (e.getArg! 2))
    return true
  let datas ← found.get
  if datas.isEmpty then return g
  let decls ← datas.mapM fun d => return (`dead, fun (_ : Array Expr) => inferType d)
  let ty' ← withLocalDeclsD decls fun xs => do
    let new := ty.replace fun e =>
      if isDead e then (datas.idxOf? (e.getArg! 2)).map fun i => mkAppN e.getAppFn (e.getAppArgs.set! 2 xs[i]!) else none
    mkForallFVars xs new
  let g' ← mkFreshExprSyntheticOpaqueMVar ty' (← g.getTag)
  g.assign (mkAppN g' datas)
  return (← g'.mvarId!.introNP datas.size).2

/-- A fact that the execution does not see (`minirust_hide`). -/
@[irreducible] def Hidden (p : Prop) : Prop := p

theorem Hidden.intro {p : Prop} (h : p) : Hidden p := by unfold Hidden; exact h

theorem Hidden.out {p : Prop} (h : Hidden p) : p := by unfold Hidden at h; exact h

/-- A variable for the term `a`; the execution does not see that they are equal. -/
theorem Hidden.name {α : Sort _} (a : α) : ∃ x, Hidden (a = x) := ⟨a, .intro rfl⟩

/-- `minirust_hide h₁ h₂ …`: the execution no longer sees these hypotheses, for example an induction hypothesis, or an equation that it would use to
rewrite the machine. A term becomes a variable by `obtain ⟨x, hx⟩ := Hidden.name a`. -/
macro "minirust_hide" hs:(ppSpace colGt ident)+ : tactic => do
  let ts ← hs.mapM fun h => `(tactic| replace $h:ident := MiniRust.Hidden.intro $h)
  `(tactic| ($[$ts]*))

/-- `minirust_unhide h₁ h₂ …`: the hypotheses that `minirust_hide` took away. -/
macro "minirust_unhide" hs:(ppSpace colGt ident)+ : tactic => do
  let ts ← hs.mapM fun h => `(tactic| replace $h:ident := MiniRust.Hidden.out $h)
  `(tactic| ($[$ts]*))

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
