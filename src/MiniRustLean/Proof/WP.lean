import MiniRustLean.Proof.Exec

/-!
# `Std.Do` weakest preconditions for `MachineM`

`MachineM = ReaderT Oracle (ExceptT Outcome (StateM Machine))` gets its `WP` instance from the
`Std.Do` instances of the transformers; nothing is axiomatised. Its post-condition shape is
`MachinePS`: a success post-condition sees the result, the oracle and the final machine; an
exception post-condition sees the outcome and the final machine.

* `MachineM.wp_apply`: **adequacy**, `wp⟦x⟧ Q o m` is exactly `Q` of the result of
  `x.run' o m`. So every `Std.Do` triple (proved by hand or with `vcgen`) is a statement about
  the interpreter's actual runs.
* `MachineM.triple_iff`: a triple as a statement about `run'`.
* `Leads.of_triple`: the step rule of `MiniRustLean.Proof.Exec` with its premise stated as a
  `Std.Do` triple about `Machine.step`.
-/

namespace MiniRust
open Std.Do

/-- The `Std.Do` post-condition shape of `MachineM`. -/
abbrev MachinePS : PostShape := .arg Oracle (.except Outcome (.arg Machine .pure))

namespace MachineM

/-- Adequacy of the `Std.Do` weakest precondition of `MachineM`. -/
theorem wp_apply {α : Type} (x : MachineM α) (Q : PostCond α MachinePS) (o : Oracle)
    (m : Machine) :
    wp⟦x⟧ Q o m = (match x.run' o m with
      | (.ok a, m') => Q.1 a o m'
      | (.error e, m') => Q.2.1 e m') := by
  simp only [MachineM.run', ReaderT.run, ExceptT.run, Id.run]
  rcases h : x o m with ⟨⟨⟩ | ⟨⟩, _⟩ <;>
    simp [h, WP.wp, PredTrans.pushArg, PredTrans.pushExcept, PredTrans.apply, PredTrans.bind,
      PredTrans.pure, Functor.map, ExceptT.run, ReaderT.run, StateT.run, Id.run] <;> rfl

/-- A `Std.Do` triple about `MachineM` is a statement about its runs. -/
theorem triple_iff {α : Type} (x : MachineM α) (P : Assertion MachinePS)
    (Q : PostCond α MachinePS) :
    Triple x P Q ↔ ∀ o m, (P o m).down → (match x.run' o m with
      | (.ok a, m') => Q.1 a o m'
      | (.error e, m') => Q.2.1 e m').down := by
  constructor
  · intro h o m hp
    have := h o m hp
    rwa [wp_apply] at this
  · intro h o m hp
    show (wp⟦x⟧ Q o m).down
    rw [wp_apply]
    exact h o m hp

end MachineM

/-- The step rule with a `Std.Do` premise: if, from `m`, `Machine.step` either succeeds into a
machine from which the execution `Leads` on, or ends with an accepted outcome, then `Leads`
from `m`. -/
theorem Leads.of_triple {o : Oracle} {I : Machine → Prop} {Q : Outcome → Machine → Prop}
    {m : Machine}
    (h : ⦃fun o' m' => ⌜o' = o ∧ m' = m⌝⦄ Machine.step
          ⦃post⟨fun _ _ m' => ⌜Leads o I Q m'⌝, fun e m' => ⌜OutcomeOk Q e m'⌝⟩⦄) :
    Leads o I Q m := by
  have h' := (MachineM.triple_iff _ _ _).mp h o m ⟨rfl, rfl⟩
  refine Leads.step ?_
  rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;> rw [hs] at h' <;> exact h'

end MiniRust
