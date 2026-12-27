import MiniRustTools.Speed.Obtain

/-!
# `obtain` leaves the same hypotheses as Lean's own

`MiniRustTools/Speed/Obtain.lean` replaces `obtain` for long patterns. Each example needs the names, the order or the shadowing that Lean's `rcases`
gives, above all which of two hypotheses with the same name is the visible one after a substitution has moved the old one.
-/
namespace MiniRust.ObtainExamples
variable {P : Nat → Prop}

/-- The new `own` hides the old one, though `rfl` moves the old one behind the substituted variable. -/
example (pr : Nat) (own : P pr) (h : ∃ a b, pr = a + b ∧ P a ∧ (∃ c, c = b ∧ P c) ∧ P a ∧ P 7) : P 7 := by
  obtain ⟨a, b, rfl, x, ⟨c, rfl, y⟩, own, own⟩ := h
  exact own

/-- A last component is opened together with the `rfl` before it, so it stays in front of what the substitution moves: `own` is the old one. -/
example (pr : Nat) (own : P pr) (h : ∃ a, a = 3 ∧ pr = a ∧ P 5) : P 3 := by
  obtain ⟨a, rfl, rfl, own⟩ := h
  exact own

/-- A stated type with a hole that the proof fills. -/
example (h : ∃ a, P a ∧ a = 3) : P 3 := by
  obtain ⟨w, hw, hw'⟩ : ∃ w, P w ∧ _ := h
  exact hw' ▸ hw

/-- Alternatives and components that are not wanted. -/
example (pr k : Nat) (own : P pr) (h : ∃ a b, (P a ∧ ∃ c, c = pr ∧ P c) ∧ (P b ∧ P 9 ∨ P k ∧ k = 9)) : P 9 := by
  obtain ⟨a, b, ⟨-, c, rfl, x⟩, ⟨-, own⟩ | ⟨own, rfl⟩⟩ := h
  · exact own
  · exact own

end MiniRust.ObtainExamples
