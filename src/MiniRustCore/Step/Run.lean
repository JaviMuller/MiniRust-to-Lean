import MiniRustCore.Step.Step

/-!
# Many steps

`minirust_run` repeats `minirust_step` until it fails or the run ends. Every `k` steps it proves the goals left as theorems of their own
(checkpoints), so that the kernel checks many small proofs instead of one proof nested under the binders of every step.
-/

namespace MiniRust.Tactic
open Lean Meta Elab Tactic

/-- `minirust_step` from `g` depth-first, like `repeat' minirust_step` (one branch to its end
before the next, which keeps the per-goal caches of the `omega` simprocs warm), but at most `k`
steps along each path: the goals reached after `k` steps (to continue from a checkpoint), and
the goals on which the step failed (`repeat'` would leave those as they are). -/
def stepDepthFirst (k : Nat) (g : MVarId) : TacticM (Array MVarId × Array MVarId) := do
  let mut todo : List (MVarId × Nat) := [(g, 0)]
  let mut frontier := #[]
  let mut stuck := #[]
  repeat
    let (g, d) :: rest := todo | break
    todo := rest
    if ← g.isAssigned then continue
    if d ≥ k then
      frontier := frontier.push g
      continue
    let s ← saveState
    setGoals [g]
    try
      evalTactic (← `(tactic| minirust_step))
      todo := (← getGoals).map (·, d + 1) ++ todo
    catch _ =>
      s.restore
      stuck := stuck.push g
  return (frontier, stuck)

/-- The theorem `type := value` for a checkpoint of `runSegments`, as a constant. `type` and
`value` are closed and free of metavariables, so the theorem is added as it is: `mkAuxTheorem`
would first walk the whole proof value (`mkValueTypeClosure`, and `hasUnsafe`, which does not
share work between repeated subterms), which on a long symbolic execution cost more than the
kernel's check. With universe parameters, `mkAuxTheorem` is used. -/
def addSegmentTheorem (type value : Expr) : MetaM Expr := do
  if type.hasLevelParam || value.hasLevelParam then return ← mkAuxTheorem type value
  let name ← mkAuxDeclName (kind := `_minirust_segment)
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

/-- Symbolic execution to the end (`repeat' minirust_step`), in segments of `k` steps.
After a segment, every goal left is proved as an auxiliary theorem whose statement is the goal
closed over its local context (a checkpoint), by the same procedure. A long execution then gives
many small proof terms instead of one term nested under the binders of every step (the
hypotheses and oracle answers each step introduces), which the kernel checks in time growing
with the depth of that nesting. Goals on which a step fails get the tactic `fin`, if given, in
their segment (e.g. `minirust_return` at the end of a function summary, so that the last segment
closes too); otherwise, or where `fin` leaves goals, they are left open, as with `repeat'`, and
the segments on their path are not checkpointed. A goal whose statement cannot be closed
(metavariables, `let` hypotheses) is continued in place. -/
partial def runSegments (k : Nat) (g : MVarId) (fin : Option Syntax := none) :
    TacticM (Array MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  let decls := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
  let fvars := decls.map (·.toExpr)
  let closed ← instantiateMVars (← mkForallFVars fvars ty)
  let canClose := !closed.hasMVar && decls.all (!·.isLet)
  -- the goal to run the segment on: `g` itself, or the closed statement with the context
  -- introduced again
  let (g', top?) ← if canClose then do
      let top ← mkFreshExprMVarAt {} {} closed (kind := .syntheticOpaque)
      let (_, g') ← top.mvarId!.introNP fvars.size
      pure (g', some top)
    else pure (g, none)
  let (goals, stuck0) ← stepDepthFirst k g'
  let mut stuck := #[]
  for gs in stuck0 do
    match fin with
    | none => stuck := stuck.push gs
    | some tac =>
      let s ← saveState
      try
        setGoals [gs]
        evalTactic tac
        stuck := stuck ++ (← getGoals).toArray
      catch e =>
        s.restore
        if minirust.showFinErrors.get (← getOptions)
            || (← getOptions).getBool `weak.minirust.showFinErrors then
          logInfo m!"minirust_run: the closing tactic failed here: {e.toMessageData}"
        stuck := stuck.push gs
  -- the goals reached after `k` steps: each is a checkpoint
  for g'' in goals do
    stuck := stuck ++ (← runSegments k g'' fin)
  let some top := top? | return stuck
  if !stuck.isEmpty then
    -- unsolved goals: no theorem; the closed goal's proof stays in place
    g.assign (mkAppN top fvars)
    return stuck
  let value ← instantiateMVars top
  if value.hasMVar then
    g.assign (mkAppN top fvars)
    return stuck
  g.assign (mkAppN (← addSegmentTheorem closed value) fvars)
  return stuck

/-- `minirust_run k`: `repeat' minirust_step` with a checkpoint every `k` steps
(`runSegments`); `minirust_run` uses `k = 24`. `minirust_run k then tac`: `tac` on every goal
where the steps stop, inside its segment (`runSegments`' `fin`). -/
def runSegmentsAll (k : Nat) (fin : Option Syntax) : TacticM Unit := do
  let gs ← getGoals
  let mut rest := #[]
  for g in gs do
    rest := rest ++ (← runSegments k g fin)
  setGoals rest.toList

elab "minirust_run" k:(num)? : tactic => runSegmentsAll (k.map (·.getNat) |>.getD 24) none

@[inherit_doc runSegmentsAll]
elab "minirust_run" k:num " then " fin:tacticSeq : tactic => runSegmentsAll k.getNat (some fin)

end MiniRust.Tactic
