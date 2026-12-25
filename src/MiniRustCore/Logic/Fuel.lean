import MiniRustCore.Logic.Partial

/-!
# Fuel monotonicity

A result reached with fuel `n` (other than `outOfFuel`) is reached, with the same final machine,
with any larger fuel (the brief's "prove fuel monotonicity once"). Consequently a triple only
needs to be proved for all sufficiently large fuel (`PartialCorrect.of_add`).
-/

namespace MiniRust
variable {M : Type} [Memory M]
open MachineM

/-- Fuel monotonicity of the step loop. -/
theorem runSteps_mono (o : Oracle) :
    ∀ (n k : Nat) (m : Machine M) (r : Except Outcome Unit) (m' : Machine M),
      (runSteps n).run' o m = (r, m') → r ≠ .error .outOfFuel →
      (runSteps (n + k)).run' o m = (r, m')
  | 0, k, m, r, m', h, hr => by
    simp only [runSteps, run'_throw] at h
    cases h
    exact absurd rfl hr
  | n + 1, k, m, r, m', h, hr => by
    rw [Nat.add_right_comm]
    simp only [runSteps, run'_bind] at h ⊢
    rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m₁⟩
    · rw [hs] at h; exact h
    · rw [hs] at h; exact runSteps_mono o n k m₁ r m' h hr

/-- Fuel monotonicity of the whole run (initialisation does not use fuel). -/
theorem runProgram_mono (o : Oracle) (n k : Nat) (m : Machine M) (r : Except Outcome Unit)
    (m' : Machine M) (h : (runProgram n).run' o m = (r, m')) (hr : r ≠ .error .outOfFuel) :
    (runProgram (n + k)).run' o m = (r, m') := by
  simp only [runProgram, run'_bind] at h ⊢
  rcases hi : Machine.init.run' o m with ⟨⟨⟩ | ⟨⟩, m₁⟩
  · rw [hi] at h; exact h
  · rw [hi] at h; exact runSteps_mono o n k m₁ r m' h hr

/-- Fuel monotonicity of `interp`: a result other than `outOfFuel` stays the same with more fuel. -/
theorem interp_mono (params : Memory.Params M) (n k : Nat) (prog : Program) (o : Oracle)
    (h : (interp M params n prog o).1 ≠ .outOfFuel) :
    interp M params (n + k) prog o = interp M params n prog o := by
  simp only [interp_eq] at h ⊢
  generalize hr : (runProgram n).run' o (Machine.empty prog params) = r at h ⊢
  obtain ⟨r, m'⟩ := r
  have hr' : r ≠ .error .outOfFuel := by
    intro hc; subst hc; exact h rfl
  rw [runProgram_mono o n k _ r m' hr hr']

/-- A partial-correctness triple holds for all fuel if it holds for all fuel `≥ N`. -/
theorem PartialCorrect.of_add {Q : Outcome → Machine M → Prop} {params : Memory.Params M}
    {prog : Program} {o : Oracle}
    (N : Nat) (h : ∀ fuel, PartialCorrect Q (interp M params (fuel + N) prog o)) :
    ∀ fuel, PartialCorrect Q (interp M params fuel prog o) := by
  intro fuel
  by_cases hf : (interp M params fuel prog o).1 = .outOfFuel
  · exact Or.inl hf
  · have := interp_mono params fuel N prog o hf
    rw [← this]
    exact h fuel

end MiniRust
