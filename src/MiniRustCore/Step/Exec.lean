import MiniRustCore.Step.Omega
import MiniRustCore.Step.Picks
import MiniRustCore.Step.Simp

/-!
# Symbolic execution of the code in a goal

* `minirust_exec`: simplify the goal with the interpreter's equations (`Step/Simp.lean`), the hypotheses available to `omega`.
* `minirust_exec_split`: the same, with a case split when the code waits for the value of a symbolic condition.
* `minirust_branches`: one goal per branch of the result, oracle answers as variables, impossible branches closed (`minirust_close`,
  `minirust_contra`).
* `minirust_floor`, `minirust_depth_le`, `minirust_inv_depth`: the stack depth that a `Reaches` goal must not go below.
-/

namespace MiniRust.Tactic
open Lean Meta Elab Tactic
open MiniRust.Simprocs (dagSize residentMB)

/-- The condition of an `if` (`ite`/`dite`) in `e` that is closed (no bound variables, no
metavariables) and not decided by a hypothesis (`c`, `¬c` among `known`), first in pre-order. -/
def dataIteCond? (e : Expr) (known : Array Expr) : Option Expr :=
  let isCand (s : Expr) : Bool :=
    (s.isAppOfArity ``ite 5 || s.isAppOfArity ``dite 5) &&
      let c := s.getArg! 1
      !c.hasLooseBVars && !c.hasMVar && !known.contains c && !known.contains (mkNot c)
  (e.find? isCand).map (·.getArg! 1)

/-- Symbolic execution of the goal (`minirust_simp`), with the goal's hypotheses available to
the `omega`-backed simprocs (`MiniRust.Simprocs.omegaFacts`). -/
elab "minirust_exec" : tactic => withMainContext do
  let hyps ← getLocalHyps
  let opts ← getOptions
  let profile := minirust.profileSteps.get opts
  let size ← if profile then pure (dagSize (← instantiateMVars (← getMainTarget))) else pure 0
  let t0 ← IO.monoNanosNow
  let hooks ← MiniRust.Simprocs.hooks.get
  let desc ← hooks.stepHead
  if profile then
    MiniRust.Simprocs.profileAppend s!"MINIRUST_EXEC_START goal {size} nodes, rss {← residentMB} MB, \
      step {desc}, {hyps.size} hypotheses, {((← IO.monoNanosNow) - t0) / 1000000} ms before simp"
  -- the facts for `omega` in this step (per thread: `ThreadRef`)
  do
    let t0 ← IO.monoNanosNow
    MiniRust.Simprocs.omegaFacts.set (hyps.map (·.fvarId!))
    hooks.omega.newStep
    MiniRust.Simprocs.omegaStats.set (0, 0, 0, 0)
    try
      if minirust.collectSimp.get opts then evalTactic (← `(tactic| minirust_simp?))
      else if minirust.fullSimp.get opts then evalTactic (← `(tactic| minirust_simp_full))
      else
        -- the hypotheses as rewrite rules, except the comparisons the `omega` simprocs decide
        let kept ← hyps.filterM fun h => do
          let ty ← instantiateMVars (← inferType h)
          return (← isProp ty) && !MiniRust.Simprocs.isArithComparison ty
        let hs ← kept.mapM fun h => Term.exprToSyntax h
        evalTactic (← `(tactic| minirust_simp_hyps [$hs,*]))
    finally
      MiniRust.Simprocs.omegaFacts.set #[]
      hooks.omega.newStep
    if profile then
      let (c, ok, h, t) ← MiniRust.Simprocs.omegaStats.get
      let rss ← residentMB
      let line := s!"MINIRUST_EXEC {((← IO.monoNanosNow) - t0) / 1000000} ms, goal {size} nodes, rss {rss} MB, step {desc}, omega {c} calls ({ok} proved, {h} cached) {t / 1000000} ms"
      logInfo line
      MiniRust.Simprocs.profileAppend line

/-- Whether symbolic execution of a step is stuck: the goal still contains interpreter code
(`MachineM.run'`/`MachineM.bindK`). -/
def isStuck (tgt : Expr) : Bool :=
  (tgt.find? fun e => e.isConstOf ``MachineM.run' || e.isConstOf ``MachineM.bindK).isSome

/-- Whether the machine of a `Leads`/`Reaches` goal runs a frame whose function is not known: the
goal contains `cf.func` for a variable `cf`, which happens only when the top frame is
`{ cf with … }` (a summary's caller `cf`, after the callee returned; a caller frame that is not
running appears whole, `… :: cf :: callers`). No step of it can be executed symbolically, so
`minirust_step` fails at once instead of simplifying the goal. -/
def topFrameAbstract (tgt : Expr) : Bool :=
  (tgt.find? fun e => e.isAppOfArity ``StackFrame.func 3 && (e.getArg! 2).isFVar).isSome

/-- `minirust_exec` on `g`, and when that leaves the step stuck on control flow that depends on
symbolic data: go back to the goal before the step, split cases on the condition of an `if` in
the stuck goal (`dataIteCond?`, e.g. a stored comparison `Init (if b ≤ a then 1 else 0)` that a
`Switch` reads back), and execute the step again in both cases, where `simp` resolves the `if`
with the hypothesis `c` or `¬c`. Going back is cheaper than simplifying the stuck goal again: it
contains the code of every alternative the step could not choose between. -/
partial def execSplitCore (g : MVarId) (depth : Nat) : TacticM (List MVarId) := do
  setGoals [g]
  let s ← saveState
  let splitOn (c : Expr) : TacticM (List MVarId) := do
    let (pos, neg) ← g.byCases c `hdata
    let mut out := []
    for b in [pos.mvarId, neg.mvarId] do
      setGoals [b]
      -- resolve the `if`s in the machine state first, so that the step lemmas apply (`rfl`)
      try evalTactic (← `(tactic| simp (config := { decide := true }) only [$(mkIdent `hdata):ident,
          minirust_simps, ↓reduceIte, ↓reduceDIte, UInt8.reduceToNat, UInt8.reduceOfNat,
          Nat.cast_ofNat, Int.reduceToNat, Int.reduceEq, Int.reduceNe, Nat.reduceEqDiff]))
      catch _ => pure ()
      for b' in ← getGoals do
        out := out ++ (← execSplitCore b' (depth - 1))
    return out
  if depth > 0 then
    -- Stuck before starting: the head of the step cannot be computed because the threads' control
    -- state (e.g. the next block after a `Switch` on a symbolic
    -- condition) contains an `if`. Split on it right away instead of running the generic step.
    let fast ← (← MiniRust.Simprocs.hooks.get).stepReady
    s.restore
    unless fast do
      let tgt ← instantiateMVars (← g.getType)
      let known ← g.withContext do
        (← getLocalHyps).mapM fun h => do instantiateMVars (← inferType h)
      -- `@Machine.mk M inst prog mem intptrcast threads …`
      let threads := (tgt.find? (·.isAppOf ``Machine.mk)).map (·.getArg! 5)
      if let some c := threads.bind (dataIteCond? · known) then
        return ← splitOn c
  evalTactic (← `(tactic| minirust_exec))
  let after ← getGoals
  if depth == 0 then return after
  let mut cond : Option Expr := none
  for g' in after do
    if cond.isSome then break
    let tgt ← instantiateMVars (← g'.getType)
    if isStuck tgt then
      let known ← g'.withContext do
        (← getLocalHyps).mapM fun h => do instantiateMVars (← inferType h)
      cond := dataIteCond? tgt known
  let some c := cond | return after
  -- the condition must make sense before the step (it is built from the step's inputs)
  unless (← g.withContext do try Meta.check c; pure true catch _ => pure false) do return after
  s.restore
  splitOn c

/-- `minirust_exec`, and when that leaves the step stuck on control flow that depends on
symbolic data: split cases on the condition and execute the step in both cases
(`execSplitCore`). Works on the main goal; the other goals are kept. -/
def execSplit (depth : Nat) : TacticM Unit := do
  let g :: rest ← getGoals | throwError "minirust_exec_split: no goals"
  let gs ← execSplitCore g depth
  setGoals (gs ++ rest)

/-- `minirust_exec`, except on a machine whose running frame is a variable (`topFrameAbstract`: a
summary's caller after the callee returned), where it does nothing: there is no step to simplify,
and simplifying the goal again only costs time (with thousands of hypotheses, a lot of it).
`minirust_return` simplifies the exit itself. -/
elab "minirust_exec_running" : tactic => withMainContext do
  unless topFrameAbstract (← instantiateMVars (← getMainTarget)) do
    evalTactic (← `(tactic| minirust_exec))

/-- `minirust_exec` with case splits on symbolic data when a step is stuck (`execSplit`). -/
elab "minirust_exec_split" : tactic => execSplit 8

/-- Close the goal when a small hypothesis that is not an arithmetic comparison simplifies to
`False` with `minirust_simps` and the default simp set (e.g. `(some v).isNone = true`: a case split made while a value
was symbolic, before the step computed it). `omega` covers the arithmetic ones; hypotheses larger
than `maxSize` subterms (the address facts over whole allocation lists) are skipped. Fails if
there is none. With `only`, only those hypotheses are tried. -/
def contra (maxSize : Nat := 64) (only : Option (Std.HashSet FVarId) := none) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some ext ← getSimpExtension? `minirust_simps | throwError "minirust_contra: no simp set"
  -- the hypotheses are small, so the whole default simp set is affordable here
  let ctx ← Simp.mkContext (config := { decide := true })
    (simpTheorems := #[← ext.getTheorems, ← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let simprocs ← Simp.getSimprocs
  for h in ← getLocalHyps do
    let ty ← instantiateMVars (← inferType h)
    unless ← isProp ty do continue
    if let some hs := only then
      unless hs.contains h.fvarId! do continue
    if MiniRust.Simprocs.isArithComparison ty || dagSize ty > maxSize then continue
    let (r, _) ← Meta.simp ty ctx (simprocs := #[simprocs])
    if r.expr.isFalse then
      let pf ← mkEqMP (← r.getProof) h
      g.assign (← mkFalseElim (← g.getType) pf)
      replaceMainGoal []
      return
  throwError "minirust_contra: no hypothesis simplifies to False"

/-- `contra` as a tactic. -/
elab "minirust_contra" : tactic => contra

end MiniRust.Tactic

namespace MiniRust

/-- Tidy the hypotheses about oracle answers: clear the self-referential equations
(`minirust_clear_loops`). Bounds facts `x = x % m` never get here: `eq_emod_self_iff` turns them
into linear bounds during symbolic execution. -/
macro "minirust_clean" : tactic => `(tactic| minirust_clear_loops)

/-- `minirust_branches` without trying to close the goals (`minirust_close`). -/
macro "minirust_branches_open" : tactic =>
  `(tactic| (all_goals (repeat (first | minirust_intro1 | refine ⟨?_, ?_⟩));
             all_goals (minirust_gen_picks; minirust_clean; try minirust_exec_running)))

/-- Close an impossible goal: by `omega` or `minirust_contra` from the hypotheses (also after
introducing the target's binders, if it has any: without, `exfalso; omega` is what the first
`omega` already tried); otherwise leave it as it is. -/
macro "minirust_close" : tactic =>
  `(tactic| try (first | omega | minirust_contra |
    (minirust_intro1; (repeat minirust_intro1); exfalso; omega)))

/-- After `minirust_exec`: split the `if` tree of a step into one goal per branch, with the
branch conditions as hypotheses; generalise oracle answers; then simplify every branch again
with its hypotheses, which closes the impossible ones (e.g. a misaligned freshly allocated
local, when the allocation's validity condition says it is aligned), with `omega` or
`minirust_contra`. -/
macro "minirust_branches" : tactic =>
  `(tactic| (minirust_branches_open; all_goals minirust_close))

/-- Fix the floor of a `Reaches` (or `Ends`) goal to its machine's depth, computed by
`minirust_depth` (`Reaches.of_depth`): the goal becomes `ReachesF o d I Q m` with `d` a small
term such as `callers.length + 1 + 1`, not the whole machine. -/
macro "minirust_floor" : tactic => `(tactic| (
    refine Reaches.of_depth (d := ?d) ?hd ?_
    case hd => first | ((simp only [minirust_depth]) <;> exact rfl) | exact rfl))

/-- The floor side goal `d ≤ Entry.depth m` of a step (`Reaches.step`) or a call
(`Reaches.call`): the machine's depth from its thread list, then `omega`. -/
macro "minirust_depth_le" : tactic => `(tactic| (
    first | exact Nat.le_refl _ | (simp only [minirust_depth]; omega)))

/-- `minirust_inv_depth Inv`: the floor hypothesis `∀ x m, Inv … x m → d ≤ Entry.depth m` of a
loop rule (`Reaches.cycleEx`), for an invariant `Inv` that fixes the machine
(`… ∧ m = soloMachine … stack …`, under existentials): unfold it, take it apart, substitute the
machine and compute its depth. -/
macro "minirust_inv_depth " inv:ident : tactic => `(tactic| (
    intro _ _ hm
    unfold $inv:ident at hm
    repeat (obtain ⟨_, hm⟩ := hm)
    subst_vars
    simp only [minirust_depth]
    omega))

end MiniRust
