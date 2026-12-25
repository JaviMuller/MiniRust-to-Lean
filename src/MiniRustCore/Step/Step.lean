import MiniRustCore.Step.Exec

/-!
# One step of the machine

* `minirust_init`, `minirust_init_exec`, `minirust_init_total`: execute `Machine.init` symbolically (for a small program; `Start/Init.lean`
  does it once for all programs).
* `minirust_step`: one `Machine.step` of a `Leads` or `Reaches` goal.
* `minirust_xstep`: one `Machine.step` of an `Exec` goal.
-/

namespace MiniRust

/-- Symbolically execute `Machine.init` in a `partialCorrect_of_init` goal and move to the
`Leads` goal of the initial machine (straight-line form, `Exec.of_leads_false`). Branches like a
step (`minirust_branches`): storing a global with alignment > 1 tests that its address is
aligned, and the impossible branch is closed by the address's validity facts. -/
macro "minirust_init" : tactic =>
  `(tactic| (minirust_exec; minirust_branches;
             refine Exec.of_leads_false ?_; intro m hm; subst hm))

/-- `Machine.init` without committing to straight-line code: leaves `Exec o (· = m) Q` for the
initial machine (continue with `minirust_xstep`, then a loop invariant). -/
macro "minirust_init_exec" : tactic =>
  `(tactic| (minirust_exec; minirust_branches))

/-- Symbolically execute `Machine.init` in a `totalCorrect_of_init` / `TotallyCorrect.of_init`
goal: leaves `Ends o Q m` (`Reaches` without a target) for the initial machine, which
`minirust_step` / `minirust_run` then execute (`Reaches.step`) to the end of the run. -/
macro "minirust_init_total" : tactic =>
  `(tactic| (minirust_exec; minirust_branches))

/-- One `Machine.step` of an `Exec o (· = m) Q` goal (`Exec.step`). -/
macro "minirust_xstep" : tactic =>
  `(tactic| (refine Exec.step ?_; minirust_exec_split; minirust_branches))

end MiniRust

namespace MiniRust.Tactic
open Lean Meta Elab Tactic

/-- Heartbeats (thousands, as `maxHeartbeats`) for `closeNew`'s `omega`: closing a goal there
is optional, so a problem that is not decided within this budget counts as not closed. Without a
budget, a case split of `omega` over the facts connected to a step's new hypotheses (in Kadane's
loop, the bytes of the loaded `i64`, by `%` and `/`) ran until the memory limit. -/
def closeNewOmegaBudget : Nat := 200000

/-- `x` with a budget of `n` thousand heartbeats of its own; `none` if it runs out. -/
def withHeartbeatBudget {α : Type} (n : Nat) (x : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx
    (some <$> withCurrHeartbeats
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) x))
    fun e => if e.isRuntime then pure none else throw e

/-- Try to close a `Leads` goal `g` whose hypotheses `new` were added by the last step, the
others having been tried when they were added (`minirust_step`). A contradiction then involves a
new hypothesis: `omega` gets the new hypotheses and the hypotheses connected to them through
shared atoms (`omegaAtoms`; closure as in `omegaFactsFor`: a set of linear facts with no
solution has a subset without solution whose facts are connected through shared atoms, and a
subset of the old hypotheses alone has a solution, or it would have been found), restated over
`Int`/`Nat` (`unfoldNumAbbrevs`); `minirust_contra` simplifies the new hypotheses only (on the
old ones `simp` gives what it gave before). Whether `g` was closed. -/
def closeNew (g : MVarId) (new : Array FVarId) : TacticM Bool := g.withContext do
  let mut cands : Array (FVarId × Std.HashSet Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    cands := cands.push (d.fvarId, MiniRust.Simprocs.omegaAtoms ty)
  let newSet := new.foldl (init := ({} : Std.HashSet FVarId)) (·.insert ·)
  let mut taken := newSet
  let mut seen : Std.HashSet Expr := {}
  for (h, as) in cands do
    if newSet.contains h then
      for a in as.toList do seen := seen.insert a
  let mut changed := true
  while changed do
    changed := false
    for (h, as) in cands do
      if taken.contains h then continue
      if as.toList.any seen.contains then
        taken := taken.insert h
        for a in as.toList do seen := seen.insert a
        changed := true
  let facts ← cands.filterMapM fun (h, _) => do
    unless taken.contains h do return none
    let ty ← instantiateMVars (← inferType (mkFVar h))
    let ty' := MiniRust.Simprocs.unfoldNumAbbrevs ty
    if ty' == ty then return some (mkFVar h) else return some (← mkExpectedTypeHint (mkFVar h) ty')
  let s ← saveState
  try
    let f ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    let some () ← withHeartbeatBudget closeNewOmegaBudget
        (Lean.Elab.Tactic.Omega.omega facts.toList f.mvarId!)
      | throwError "closeNew: omega out of budget"
    -- as the `omega` tactic does: hide the proof in a theorem (with `let`s of `omega` unfolded)
    let pf ← mkAuxTheorem (mkConst ``False) (← instantiateMVars f) (zetaDelta := true)
    g.assign (← mkFalseElim (← g.getType) pf)
    return true
  catch _ => s.restore
  try
    setGoals [g]
    contra (only := some newSet)
    return true
  catch _ =>
    s.restore
    return false

/-- A prediction of the oracle, `Oracle.predict o k count` with a numeral `count` and no loose
bound variables (libspecr `predict`, `int2ptr`). -/
def findPrediction? (e : Expr) : Option Expr :=
  e.find? fun s => s.isAppOfArity ``MiniRust.Oracle.predict 3 && !s.hasLooseBVars &&
    (s.getArg! 2).nat?.isSome

/-- Split a goal stuck on a prediction `o.predict k count` (the step reads the candidate at the
predicted index): one case per candidate, `hpred : o.predict k count = j` for `j < count`, and one
for an index out of range (`hpred : o.predict k count = i + count`, where the step ends with
`noBehavior`); then finish the step in each case (`minirust_exec`, `minirust_branches_open`). -/
def predictSplit (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some pred := findPrediction? tgt | return [g]
  let some count := (pred.getArg! 2).nat? | return [g]
  let (fvars, g) ← g.generalize #[{ expr := pred, xName? := `i, hName? := `hpred }]
  -- `count` times `cases` on the index: `0`, `1`, …, `count - 1`, and `i + count`
  let mut todo := [g]
  let mut done := #[]
  let mut idx := fvars[0]!
  for _ in [0:count] do
    let gcur :: _ := todo | break
    let subs ← gcur.cases idx
    let some zero := subs[0]? | throwError "predictSplit: no zero case"
    let some succ := subs[1]? | throwError "predictSplit: no successor case"
    done := done.push zero.mvarId
    todo := [succ.mvarId]
    let some f := succ.fields[0]? | throwError "predictSplit: no predecessor"
    idx := f.fvarId!
  done := done ++ todo.toArray
  let mut out := []
  for g' in done do
    setGoals [g']
    try evalTactic (← `(tactic| simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, Nat.add_one]))
    catch _ => pure ()
    evalTactic (← `(tactic| (minirust_exec; minirust_branches_open)))
    out := out ++ (← getGoals)
  return out

/-- One `Machine.step` of a `Leads` goal (`Leads.step`, `minirust_exec_split`,
`minirust_branches`). Closes the goal when the step ends the run. An impossible branch left by
the step is closed from the hypotheses (`minirust_close`); for a goal that is still a `Leads`
goal, only around the hypotheses the step added (`closeNew`), and not at all if it added none:
its target gives `omega` and `minirust_contra` nothing, and the older hypotheses were tried when
they were added. On long runs the attempts over all hypotheses (the allocations' address facts)
cost more than the step's `simp`. Fails, leaving the goal as it was, when symbolic execution
cannot finish the step (the step's code is left in the goal), e.g. a return into a caller whose
frame is a variable at the end of a function summary (`MiniRustCore/Logic/Call.lean`), so that
`repeat' minirust_step` stops there. -/
elab "minirust_step" : tactic => do
  let g :: rest ← getGoals | throwError "minirust_step: no goals"
  if topFrameAbstract (← instantiateMVars (← g.getType)) then
    throwError "minirust_step: the running frame is a variable (a summary's caller)"
  let before ← g.withContext do
    return (← getLCtx).foldl (init := ({} : Std.HashSet FVarId)) fun s d => s.insert d.fvarId
  setGoals [g]
  let s ← saveState
  -- `Leads` (partial correctness) or `Reaches` (total, `MiniRustCore/Logic/Total.lean`): the same step.
  let tgt0 := (← instantiateMVars (← g.getType)).consumeMData
  if tgt0.isAppOf ``Reaches || tgt0.isAppOf ``Ends then
    evalTactic (← `(tactic| minirust_floor))
  if tgt0.isAppOf ``Reaches || tgt0.isAppOf ``Ends || tgt0.isAppOf ``ReachesF
      || tgt0.isAppOf ``EndsF then
    evalTactic (← `(tactic| refine Reaches.step ?_ ?_))
    evalTactic (← `(tactic| minirust_depth_le))
    evalTactic (← `(tactic| (minirust_exec_split; minirust_branches_open)))
  else
    evalTactic (← `(tactic| (refine Leads.step ?_; minirust_exec_split; minirust_branches_open)))
  -- A step stuck on a prediction of `int2ptr`: one case per candidate (and one out of range).
  let mut afterPredict := #[]
  for g' in ← getGoals do
    if ← g'.isAssigned then continue
    let tgt ← instantiateMVars (← g'.getType)
    if isStuck tgt && (findPrediction? tgt).isSome then
      afterPredict := afterPredict ++ (← predictSplit g')
    else afterPredict := afterPredict.push g'
  setGoals afterPredict.toList
  -- A step that symbolic execution cannot finish (e.g. into a caller whose frame is a variable,
  -- after a summarised callee returned) fails, so that `repeat minirust_step` stops before it.
  for g' in ← getGoals do
    unless ← g'.isAssigned do
      if isStuck (← instantiateMVars (← g'.getType)) then
        s.restore
        throwError "minirust_step: symbolic execution of the step is stuck"
  let mut out := #[]
  for g' in ← getGoals do
    if ← g'.isAssigned then continue
    let tgt ← instantiateMVars (← g'.getType)
    if tgt.consumeMData.isAppOf ``Leads || tgt.consumeMData.isAppOf ``Reaches
        || tgt.consumeMData.isAppOf ``Ends || tgt.consumeMData.isAppOf ``ReachesF
        || tgt.consumeMData.isAppOf ``EndsF then
      let new ← g'.withContext do
        (← getLCtx).foldlM (init := #[]) fun acc d => do
          if d.isImplementationDetail || before.contains d.fvarId then return acc
          if ← isProp d.type then return acc.push d.fvarId else return acc
      if new.isEmpty || !(← closeNew g' new) then out := out.push g'
    else
      setGoals [g']
      evalTactic (← `(tactic| minirust_close))
      -- What is left is a branch where the step ends in UB (or another error) that the
      -- hypotheses could not exclude, typically `¬ a_c_n = 0` for the scheduler's pick when the
      -- step is UB for the only thread: a fact the step needs (e.g. an allocation's bytes) is
      -- missing. The tag names it in an "unsolved goals" message.
      for g'' in ← getGoals do
        g''.setTag `step_ub
      out := out ++ (← getGoals).toArray
  setGoals (out.toList ++ rest)

end MiniRust.Tactic
