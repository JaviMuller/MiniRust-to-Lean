import MiniRustLean.Proof.Unfold

/-!
# Partial-correctness triples about `interp`

The brief's theorem shape is
`∀ n σ σ' o, P σ → interp n s σ = (σ', o) → o ≠ outOfFuel → Q σ' o`.
Here the initial state is fixed by the program (`Machine::new`), non-determinism is an explicit
oracle, and the interpreter has two interpreter-only "no result" outcomes: `outOfFuel` and
`noBehavior` (the oracle described no execution of the spec). `PartialCorrect Q r` says that
the run `r` either has no result or satisfies `Q`:

```lean
theorem spec : ∀ fuel oracle, PartialCorrect Q (interp fuel s oracle)
```
-/

namespace MiniRust

/-- `Q` holds of the outcome and the final machine, unless the run has no result
(`outOfFuel`, or `noBehavior`: the oracle answered a `pick` outside of what the spec allows). -/
def PartialCorrect (Q : Outcome → Machine → Prop) (r : Outcome × Machine) : Prop :=
  r.1 = .outOfFuel ∨ (∃ msg, r.1 = .noBehavior msg) ∨ Q r.1 r.2

/-- `PartialCorrect` of a raw run result (before `toOutcome`). -/
def RunPC (Q : Outcome → Machine → Prop) (r : Except Outcome Unit × Machine) : Prop :=
  PartialCorrect Q (toOutcome r.1, r.2)

theorem partialCorrect_interp (Q : Outcome → Machine → Prop) (fuel : Nat) (prog : Program)
    (o : Oracle) :
    PartialCorrect Q (interp fuel prog o) ↔
      RunPC Q ((runProgram fuel).run' o (Machine.empty prog)) := Iff.rfl

@[simp] theorem runPC_ite (Q : Outcome → Machine → Prop) (c : Prop) [Decidable c]
    (a b : Except Outcome Unit × Machine) :
    RunPC Q (if c then a else b) ↔ (c → RunPC Q a) ∧ (¬ c → RunPC Q b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem runPC_error (Q : Outcome → Machine → Prop) (e : Outcome) (m : Machine) :
    RunPC Q (.error e, m) ↔ (e = .outOfFuel ∨ (∃ msg, e = .noBehavior msg) ∨ Q e m) := Iff.rfl

@[simp] theorem runPC_ok (Q : Outcome → Machine → Prop) (m : Machine) :
    RunPC Q (.ok (), m) ↔ Q (.specPanic "the machine returned without stopping") m := by
  simp [RunPC, PartialCorrect, toOutcome]

/-- With one thread, every valid thread choice is `0`. -/
@[simp] theorem contains_single (x : Int) :
    ({ start := 0, «end» := 1, divisor := 1 } : IntDistribution).contains x = decide (x = 0) := by
  by_cases h : x = 0 <;> simp [IntDistribution.contains, h] <;> omega

/-- The `simp` call behind `minirust_exec` (`MiniRustLean.Proof.Tactic`). Symbolic execution of
a concrete program: unfold the interpreter with `minirust_unfold`,
decide concrete facts, and turn `pick` validity conditions into hypotheses.

Unfolding and the `run'` equations are applied top-down (`↓`), and `bindK_congr` stops `simp`
from entering continuations, so only the code that actually runs is unfolded. Hypotheses (`*`)
supply the facts about oracle answers, e.g. the alignment of an allocation's address. -/
macro "minirust_simp" : tactic =>
  `(tactic| simp (config := { maxSteps := 50000000, decide := true }) only
      [minirust_simps, ↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       -- the default simprocs (attached to the default simp set, so not active under `simp only`)
       ↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
       Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceGT,
       Nat.reduceBEq, Nat.reduceBNe, Nat.reduceEqDiff, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
       Int.reduceDiv, Int.reduceMod, Int.reducePow, Int.reduceLT, Int.reduceLE, Int.reduceGT,
       Int.reduceNeg, Int.reduceToNat, Int.reduceBEq, Int.reduceBNe, UInt8.reduceOfNat,
       UInt8.reduceToNat, List.reduceReplicate,
       minirust_unfold, *])

/-- The previous `minirust_simp`: the same unfolding with the whole default simp set. Selected by
`set_option minirust.fullSimp true` when the curated set `minirust_simps` misses a lemma (then
add that lemma to `MiniRustLean.Proof.SimpSet`). -/
macro "minirust_simp_full" : tactic =>
  `(tactic| simp (config := { maxSteps := 50000000, decide := true })
      [↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       minirust_unfold, -Array.any_eq_true, *])

/-- `minirust_simp` with `simp?`: reports the lemmas used (step 4.1, collecting the curated simp
set; enabled by `set_option minirust.collectSimp true`). -/
macro "minirust_simp?" : tactic =>
  `(tactic| simp? (config := { maxSteps := 50000000, decide := true })
      [↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       minirust_unfold, -Array.any_eq_true, *])

end MiniRust
