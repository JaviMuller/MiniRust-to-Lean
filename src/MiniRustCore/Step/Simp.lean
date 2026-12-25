import MiniRustCore.Equations.SignedDecode
import MiniRustCore.Equations.SimpSet
import MiniRustCore.Step.Arith
import MiniRustCore.Step.Focus

/-!
# The `simp` call of symbolic execution

It unfolds the interpreter (`minirust_unfold`), decides concrete facts, and turns the validity conditions of oracle answers into hypotheses.
Unfolding and the `run'` equations are applied top-down (`↓`), so that code is unfolded in the order in which it runs.

* `minirust_simp_hyps [h, …]`: with the curated simp set `minirust_simps` and the given hypotheses as rewrite rules. `minirust_exec` uses it.
* `minirust_simp`: the same with all hypotheses (`*`).
* `minirust_simp_full`: with the whole default simp set instead of the curated one (`set_option minirust.fullSimp true`), when the curated set
  misses a lemma; then add that lemma to `MiniRustCore/Equations/SimpSet.lean`.
* `minirust_simp?`: `minirust_simp_full` that reports the lemmas used (`set_option minirust.collectSimp true`).

`hooks` (`Step/Hooks.lean`) can add simplification procedures to all four.
-/

namespace MiniRust.Tactic
open Lean Elab Tactic

/-- An argument of `simp`. -/
abbrev SimpArg := TSyntax [``Parser.Tactic.simpStar, ``Parser.Tactic.simpErase, ``Parser.Tactic.simpLemma]

/-- The arguments of a `simp only [...]` call written as syntax. -/
private def argsOf (t : TSyntax `tactic) : TacticM (Array SimpArg) :=
  match t with
  | `(tactic| simp only [$ls,*]) => return ls.getElems
  | _ => throwError "argsOf: not a `simp only` call"

/-- The equations of `run'`, top-down. -/
private def runRules : TacticM (Array SimpArg) := do
  argsOf (← `(tactic| simp only
      [↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       ↓MachineM.run'_forIn_nil, ↓MachineM.run'_forIn_cons, ↓MachineM.run'_mapM_nil,
       ↓MachineM.run'_mapM_cons]))

/-- The default simplification procedures: `simp only` does not use them unless they are named. -/
private def reduceRules : TacticM (Array SimpArg) := do
  argsOf (← `(tactic| simp only
      [↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
       Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceGT,
       Nat.reduceBEq, Nat.reduceBNe, Nat.reduceEqDiff, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
       Int.reduceDiv, Int.reduceMod, Int.reducePow, Int.reduceLT, Int.reduceLE, Int.reduceGT,
       Int.reduceNeg, Int.reduceToNat, Int.reduceBEq, Int.reduceBNe, UInt8.reduceOfNat,
       UInt8.reduceToNat, List.reduceReplicate]))

/-- The simplification procedures of `hooks`. -/
private def hookRules : TacticM (Array SimpArg) := do
  (← MiniRust.Simprocs.hooks.get).simprocs.mapM fun n => do
    let l ← `(Parser.Tactic.simpLemma| ↓ $(mkCIdent n):ident)
    return (l : SimpArg)

/-- `simp` with the curated simp set and the arguments `hyps`. -/
def simpCurated (hyps : Array SimpArg) : TacticM Unit := do
  let ls := (← argsOf (← `(tactic| simp only [minirust_simps]))) ++ (← runRules) ++ (← reduceRules) ++
    (← argsOf (← `(tactic| simp only [minirust_unfold]))) ++ (← hookRules) ++ hyps
  evalTactic (← `(tactic| simp (config := { maxSteps := 50000000, decide := true }) only [$ls,*]))

/-- `simp` with the whole default simp set; `report` as `simp?`. -/
def simpFull (report : Bool) : TacticM Unit := do
  let ls := (← runRules) ++ (← argsOf (← `(tactic| simp only [minirust_unfold, decodeBool_ite, decodeBool_singleton, decodeBool_nil,
      decodeBool_cons_cons]))) ++ (← hookRules) ++ (← argsOf (← `(tactic| simp only [-Array.any_eq_true, *])))
  if report then evalTactic (← `(tactic| simp? (config := { maxSteps := 50000000, decide := true }) [$ls,*]))
  else evalTactic (← `(tactic| simp (config := { maxSteps := 50000000, decide := true }) [$ls,*]))

/-- The `simp` call of symbolic execution with every hypothesis as a rewrite rule. -/
elab "minirust_simp" : tactic => do simpCurated (← argsOf (← `(tactic| simp only [*])))

/-- `minirust_simp` with the given hypotheses as rewrite rules instead of all of them (`*`): `minirust_exec` leaves out the comparisons over
numbers, which the `omega` simprocs decide from the same hypotheses (`MiniRust.Simprocs.isArithComparison`). As rewrite rules they would be
tried, and fail, at every comparison `simp` visits. -/
elab "minirust_simp_hyps " "[" hs:term,* "]" : tactic => do
  simpCurated (← hs.getElems.mapM fun h => do
    let l ← `(Parser.Tactic.simpLemma| $h:term)
    return (l : SimpArg))

/-- `minirust_simp` with the whole default simp set instead of the curated one. -/
elab "minirust_simp_full" : tactic => simpFull false

/-- `minirust_simp_full` that reports the lemmas used, to collect the curated simp set. -/
elab "minirust_simp?" : tactic => simpFull true

end MiniRust.Tactic
