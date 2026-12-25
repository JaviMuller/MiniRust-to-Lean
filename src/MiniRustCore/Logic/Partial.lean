import MiniRustCore.Equations.Unfold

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
variable {M : Type} [Memory M]

/-- `Q` holds of the outcome and the final machine, unless the run has no result
(`outOfFuel`, or `noBehavior`: the oracle answered a `pick` outside of what the spec allows). -/
def PartialCorrect (Q : Outcome → Machine M → Prop) (r : Outcome × Machine M) : Prop :=
  r.1 = .outOfFuel ∨ (∃ msg, r.1 = .noBehavior msg) ∨ Q r.1 r.2

/-- `PartialCorrect` of a raw run result (before `toOutcome`). -/
def RunPC (Q : Outcome → Machine M → Prop) (r : Except Outcome Unit × Machine M) : Prop :=
  PartialCorrect Q (toOutcome r.1, r.2)

theorem partialCorrect_interp (Q : Outcome → Machine M → Prop) (params : Memory.Params M)
    (fuel : Nat) (prog : Program) (o : Oracle) :
    PartialCorrect Q (interp M params fuel prog o) ↔
      RunPC Q ((runProgram fuel).run' o (Machine.empty prog params)) := Iff.rfl

@[simp] theorem runPC_ite (Q : Outcome → Machine M → Prop) (c : Prop) [Decidable c]
    (a b : Except Outcome Unit × (Machine M)) :
    RunPC Q (if c then a else b) ↔ (c → RunPC Q a) ∧ (¬ c → RunPC Q b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem runPC_error (Q : Outcome → Machine M → Prop) (e : Outcome) (m : Machine M) :
    RunPC Q (.error e, m) ↔ (e = .outOfFuel ∨ (∃ msg, e = .noBehavior msg) ∨ Q e m) := Iff.rfl

@[simp] theorem runPC_ok (Q : Outcome → Machine M → Prop) (m : Machine M) :
    RunPC Q (.ok (), m) ↔ Q (.specPanic "the machine returned without stopping") m := by
  simp [RunPC, PartialCorrect, toOutcome]

/-- With one thread, every valid thread choice is `0`. -/
@[simp] theorem contains_single (x : Int) :
    ({ start := 0, «end» := 1, divisor := 1 } : IntDistribution).contains x = decide (x = 0) := by
  by_cases h : x = 0 <;> simp [IntDistribution.contains, h]; omega

end MiniRust
