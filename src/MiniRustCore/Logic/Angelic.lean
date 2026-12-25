import MiniRustCore.Logic.Partial

/-!
# The angelic `predict` of `int2ptr`

`upstream/minirust/spec/mem/intptrcast.md`: an integer-to-pointer cast guesses the provenance of
the new pointer with libspecr's `predict`, which is *angelic*: "if there exists a choice for the
guess that makes program behavior well-defined, then that is the choice that will be made."
`interp` takes the guesses from the oracle's `predict` stream (`Oracle`), so this file states the
angelic meaning on top of the one `interp`:

* `Predictions.Valid p`: every prediction of `p` is one of the candidates.
* `AngelicRun … o r`: with the daemonic choices of `o` (its `pick`s), `r` is the run with some
  valid predictions `p`, and it is UB only if the run is UB with every valid prediction. The
  predictions `p` are a function of the choice index, so they may depend on everything `o`
  answers, also later in the run: a prophecy, as `predict` is.
* `AngelicPartialCorrect Q …`: every angelic run satisfies `Q` (or runs out of fuel, or has no
  behavior because `o` gave an invalid answer). The theorems about programs that cast integers
  to pointers are stated with it, for every fuel and every oracle `o`.

Fuel: a run that is out of fuel counts as free of UB. At a fuel where some prediction has not
reached its UB yet, the UB of another prediction is not (yet) an angelic run; a prediction whose
run never ends without UB excludes the UB of the others at every fuel, as in the spec.

Proof rules:
* `AngelicPartialCorrect.of_forall`: a statement for every prediction (as for `pick`) implies
  the angelic one. Every theorem `∀ o, PartialCorrect Q (interp … o)` gives it, since
  `o.withPredict p` is an oracle: programs without `int2ptr` need nothing new.
* `AngelicPartialCorrect.of_witness`: for every prediction, UB or `Q`; and one prediction without
  UB.
-/

namespace MiniRust
variable {M : Type} [Memory M]

/-- The outcome is UB. -/
def Outcome.isUb : Outcome → Bool
  | .term (.Ub _) => true
  | _ => false

/-- Every prediction of `p` is one of the candidates (there is at least one: `int2ptr` always
has `none`). With valid predictions, a run never ends in `noBehavior` because of them. -/
def Predictions.Valid (p : Nat → Nat → Nat) : Prop :=
  ∀ n count, 0 < count → p n count < count

/-- Predicting the first candidate is valid (`int2ptr`: `none`). -/
theorem Predictions.valid_zero : Predictions.Valid (fun _ _ => 0) := fun _ _ h => h

/-- **A run of `prog` with the spec's angelic `predict`**, for the daemonic choices of `o` and at
most `fuel` steps: the run with valid predictions `p`, UB only if every valid prediction gives
UB. -/
def AngelicRun (M : Type) [Memory M] (params : Memory.Params M) (fuel : Nat) (prog : Program)
    (o : Oracle) (r : Outcome × Machine M) : Prop :=
  ∃ p, Predictions.Valid p ∧ r = interp M params fuel prog (o.withPredict p) ∧
    (r.1.isUb = true →
      ∀ p', Predictions.Valid p' → (interp M params fuel prog (o.withPredict p')).1.isUb = true)

/-- **Partial correctness with the angelic `predict`**: every angelic run of `prog` satisfies
`Q`, unless it is out of fuel or has no behavior. -/
def AngelicPartialCorrect (M : Type) [Memory M] (Q : Outcome → Machine M → Prop)
    (params : Memory.Params M) (fuel : Nat) (prog : Program) (o : Oracle) : Prop :=
  ∀ r, AngelicRun M params fuel prog o r → PartialCorrect Q r

/-- A statement for every (valid) prediction implies the angelic one. -/
theorem AngelicPartialCorrect.of_forall {Q : Outcome → Machine M → Prop}
    {params : Memory.Params M} {fuel : Nat} {prog : Program} {o : Oracle}
    (h : ∀ p, Predictions.Valid p → PartialCorrect Q (interp M params fuel prog (o.withPredict p))) :
    AngelicPartialCorrect M Q params fuel prog o := by
  rintro r ⟨p, hp, rfl, -⟩
  exact h p hp

/-- **The angelic rule**: if every prediction gives UB or satisfies `Q`, and some prediction does
not give UB, every angelic run satisfies `Q`: the UB runs are not angelic runs. -/
theorem AngelicPartialCorrect.of_witness {Q : Outcome → Machine M → Prop}
    {params : Memory.Params M} {fuel : Nat} {prog : Program} {o : Oracle}
    (h : ∀ p, Predictions.Valid p →
      PartialCorrect (fun r m => r.isUb = true ∨ Q r m) (interp M params fuel prog (o.withPredict p)))
    (good : ∃ p, Predictions.Valid p ∧
      (interp M params fuel prog (o.withPredict p)).1.isUb = false) :
    AngelicPartialCorrect M Q params fuel prog o := by
  rintro r ⟨p, hp, rfl, hub⟩
  rcases h p hp with h1 | h2 | h3 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · obtain ⟨p', hp', hgood⟩ := good
    have := hub h3 p' hp'
    rw [hgood] at this
    exact absurd this Bool.false_ne_true
  · exact Or.inr (Or.inr h3)

/-- A run that is partially correct for "not UB" is not UB (out of fuel and no behavior are not
UB either): how the witness of `of_witness` is usually shown. -/
theorem Outcome.isUb_false_of_partialCorrect {r : Outcome × Machine M}
    (h : PartialCorrect (fun r _ => r.isUb = false) r) : r.1.isUb = false := by
  rcases h with h | ⟨msg, h⟩ | h
  · rw [h]; rfl
  · rw [h]; rfl
  · exact h

end MiniRust
