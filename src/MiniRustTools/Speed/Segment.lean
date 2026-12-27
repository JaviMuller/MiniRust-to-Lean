import MiniRustTools.Speed.Tidy

/-!
# Every execution in segments (optimisation)

`minirust_run k then tac` proves each `k` steps as a theorem of its own. An execution that leaves goals did not (`minirust_run k`, `minirust_steps_to …`):
its steps stayed in the proof of the whole theorem, one inside the other, and that term is instantiated, shared and checked at the end. This is
where a long proof takes most of its memory. `segment` cuts any part of an execution out; the goals that it leaves are hypotheses of the theorem.
`Calls/Steps.lean` and `Calls/Walk.lean` use it, and `minirust_run k` through the rule below.
-/

namespace MiniRust
open Lean Elab Tactic Meta MiniRust.Tactic

/-- Report in the profile (`minirust.profileSteps`) why a part is run in place. -/
private def note (s : String) : MetaM Unit := do
  if minirust.profileSteps.get (← getOptions) then MiniRust.Simprocs.profileAppend s!"SEGMENT in place: {s}"

/-- The part of a proof that `run` does from the goal `g`, as an auxiliary theorem over the local context whose further
hypotheses are the goals that `run` leaves, each closed over its own context. The rest of the proof starts from these closed
statements: the proof term of a long execution is then a row of theorems, each instantiated and checked by the kernel on
its own, instead of one term under the binders of all steps (whose instantiation at the end needed several GB), and the
metavariables of the part are dropped. The Boolean of a goal is passed on. A goal that cannot be closed (metavariables,
`let` hypotheses) is run in place. -/
def segment (g : MVarId) (run : MVarId → TacticM (List (MVarId × Bool))) : TacticM (List (MVarId × Bool)) := do
  let decls := fun (lctx : LocalContext) =>
    lctx.foldl (init := #[]) fun (acc : Array LocalDecl) d => if d.isImplementationDetail then acc else acc.push d
  let mctx0 ← getMCtx
  let (ty, ds) ← g.withContext do return (← instantiateMVars (← g.getType), decls (← getLCtx))
  let fvars := ds.map (·.toExpr)
  let closed ← g.withContext do instantiateMVars (← mkForallFVars fvars ty)
  if closed.hasMVar || ds.any (·.isLet) then
    note s!"not closed: metavariables {closed.hasMVar}, `let` {ds.any (·.isLet)}"
    return ← run g
  let top ← g.withContext do mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
  let gs ← (← run top.mvarId!).filterM fun (g', _) => return !(← g'.isAssigned)
  if gs.any (·.1 == top.mvarId!) then
    setMCtx mctx0
    return [(g, true)]
  -- the goals left, closed
  let left ← gs.mapM fun (g', b) => g'.withContext do
    let ds' := decls (← getLCtx)
    let c ← instantiateMVars (← mkForallFVars (ds'.map (·.toExpr)) (← instantiateMVars (← g'.getType)))
    return (g', b, c, ds'.map (·.toExpr), ds'.any (·.isLet), ← g'.getTag)
  if left.any fun (_, _, c, _, l, _) => c.hasMVar || l then
    note "a goal left is not closed"
    g.assign top
    return gs
  let s ← saveState
  let aux? ← g.withContext do
    withLocalDeclsD (left.toArray.map fun (_, _, c, _, _, _) => (`left, fun _ => pure c)) fun hs => do
      for (g', _, _, xs, _, _) in left, h in hs do g'.assign (mkAppN h xs)
      let value ← instantiateMVars top
      if value.hasMVar then return none
      -- the types of the hypotheses can hold metavariables that are assigned: instantiate again
      let value ← instantiateMVars (← mkLambdaFVars (fvars ++ hs) value)
      let type ← instantiateMVars (← mkForallFVars (fvars ++ hs) ty)
      if value.hasFVar || type.hasMVar then return none
      return some (← addSegmentTheorem type value)
  let some aux := aux? | do
    note "the proof is not closed"
    s.restore
    g.assign top
    return gs
  setMCtx mctx0
  let ms ← left.mapM fun (_, b, c, xs, _, tag) => do
    return (← mkFreshExprMVarAt {} {} c (kind := .syntheticOpaque) (userName := tag), xs.size, b)
  g.assign (mkAppN aux (fvars ++ (ms.map (·.1)).toArray))
  ms.mapM fun (m, n, b) => return ((← m.mvarId!.introNP n).2, b)

/-- Steps in one segment at most. -/
def segmentLength : Nat := 24

/-- `minirust_step` from `g`, each step followed by `minirust_tidy`, until `stop` holds of the goal or a step fails, at most `k` steps on a path. `true` for a goal where the execution
stops, `false` for one after `k` steps. -/
partial def stepsAtMost (stop : Expr → MetaM Bool) (k : Nat) (g : MVarId) : TacticM (List (MVarId × Bool)) := do
  if ← g.isAssigned then return []
  if ← g.withContext do stop (← instantiateMVars (← g.getType)) then return [(g, true)]
  if k = 0 then return [(g, false)]
  let s ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| minirust_step))
  catch _ =>
    s.restore
    return [(g, true)]
  let mut out := []
  for g' in ← getGoals do
    if ← g'.isAssigned then continue
    out := out ++ (← stepsAtMost stop (k - 1) (← tidyVars g' (auto := true)))
  return out

/-- `stepsAtMost` for `k` steps (without `k`: to the end), in segments. -/
partial def stepsInSegments (stop : Expr → MetaM Bool) (k : Option Nat) (g : MVarId) : TacticM (List (MVarId × Bool)) := do
  let n := min segmentLength (k.getD segmentLength)
  let mut out := []
  for (g', stopped) in ← segment g (stepsAtMost stop n) do
    let k' := k.map (· - n)
    out := out ++ (← if stopped || k' == some 0 then pure [(g', stopped)] else stepsInSegments stop k' g')
  return out

/-- Without info trees for the steps, which keep the goals of every step in memory until the end of the proof. -/
def quietly {α : Type} (x : TacticM α) : TacticM α :=
  Term.withoutTacticIncrementality true <| withEnableInfoTree false x

/-- `minirust_run k` in segments. The goals left come in the order of `runSegments`: those of the first `k` steps, then those of the next. -/
partial def runInSegments (k : Nat) (g : MVarId) : TacticM (List MVarId) := do
  let gs ← stepsInSegments (fun _ => pure false) (some k) g
  let mut out := (gs.filter (·.2)).map (·.1)
  for (g', stopped) in gs do
    unless stopped do out := out ++ (← runInSegments k g')
  return out

/-- `minirust_run k then fin` in segments: `fin` on every goal where the steps stop, inside its segment. -/
partial def runThen (fin : Syntax) (g : MVarId) : TacticM (List MVarId) := do
  let finish (g : MVarId) : TacticM (List MVarId) := do
    let s ← saveState
    try
      setGoals [g]
      evalTactic fin
      getGoals
    catch e =>
      s.restore
      if minirust.showFinErrors.get (← getOptions) || (← getOptions).getBool `weak.minirust.showFinErrors then
        logInfo m!"minirust_run: the closing tactic failed here: {e.toMessageData}"
      return [g]
  let part (g : MVarId) : TacticM (List (MVarId × Bool)) := do
    let mut out := []
    for (g', stopped) in ← stepsAtMost (fun _ => pure false) segmentLength g do
      if stopped then out := out ++ (← finish g').map (·, true) else out := out ++ [(g', false)]
    return out
  let mut out := []
  for (g', stopped) in ← segment g part do
    out := out ++ (← if stopped then pure [g'] else runThen fin g')
  return out

elab_rules : tactic
  | `(tactic| minirust_run $[$k]?) => quietly do
    let k := max 1 (k.map (·.getNat) |>.getD segmentLength)
    let mut out := []
    for g in ← getGoals do out := out ++ (← runInSegments k g)
    setGoals out
  | `(tactic| minirust_run $_ then $fin) => quietly do
    let mut out := []
    for g in ← getGoals do out := out ++ (← runThen fin g)
    setGoals out

end MiniRust
