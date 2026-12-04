import MiniRustLean.Proof.Exec
import Std.WP

/-!
# `Std.WP` weakest preconditions for `MachineM`

`MachineM = ReaderT Oracle (ExceptT Outcome (StateM Machine))` gets its `WPMonad` instance from
the `Std.WP` instances of the transformers; nothing is axiomatised:
`WPMonad MachineM (Oracle → Machine → Prop) EStack⟨Outcome → Machine → Prop⟩`. A normal
postcondition sees the result, the oracle and the final machine; the exception postcondition
sees the outcome and the final machine. (`Std.WP` and `vcgen` replace `Std.Do` and `mvcgen`,
which Lean deprecated in 2026-08/09; `docs/DECISIONS.md`.)

* `MachineM.wp_eq`: **adequacy**, `wp x post epost o m` is exactly `post`/`epost` of the result
  of `x.run' o m`. So every `Std.WP` triple (proved by hand or with `vcgen`) is a statement about
  the interpreter's actual runs.
* `MachineM.triple_iff`: a triple as a statement about `run'`.
* `Leads.of_triple`: the step rule of `MiniRustLean.Proof.Exec` with its premise stated as a
  `Std.WP` triple about `Machine.step`.

Programs are proved with the step logic of `MiniRustLean.Proof.Exec` (`Exec`, `Leads`, the loop
rule), which is proved sound against `interp`; `vcgen` is not used (Javier, 2026-12-04): it does
the monadic glue of a step but not the execution of a concrete program (`docs/DECISIONS.md`).
-/

namespace MiniRust
variable {M : Type} [Memory M]
open Std.WP Lean.Order

namespace MachineM

/-- Adequacy of the `Std.WP` weakest precondition of `MachineM`. -/
theorem wp_eq {α : Type} (x : MachineM M α) (post : α → Oracle → Machine M → Prop)
    (epost : EStack⟨Outcome → Machine M → Prop⟩) (o : Oracle) (m : Machine M) :
    WP.wp x post epost o m = (match x.run' o m with
      | (.ok a, m') => post a o m'
      | (.error e, m') => epost.1 e m') := by
  simp only [MachineM.run', ReaderT.run, ExceptT.run, Id.run]
  rcases h : x o m with ⟨⟨⟩ | ⟨⟩, _⟩ <;>
    simp [h, WP.wp, WP.trans, PredTrans.pushArg, PredTrans.pushExceptT, ExceptT.run,
      ReaderT.run, StateT.run, Id.run]

/-- A `Std.WP` triple about `MachineM` is a statement about its runs. -/
theorem triple_iff {α : Type} (x : MachineM M α) (P : Oracle → Machine M → Prop)
    (post : α → Oracle → Machine M → Prop) (epost : EStack⟨Outcome → Machine M → Prop⟩) :
    ⦃P⦄ x ⦃post; epost⦄ ↔ ∀ o m, P o m → (match x.run' o m with
      | (.ok a, m') => post a o m'
      | (.error e, m') => epost.1 e m') := by
  constructor
  · intro h o m hp
    have := h.le_wp o m hp
    rwa [wp_eq] at this
  · intro h
    constructor
    intro o m hp
    rw [wp_eq]
    exact h o m hp

end MachineM

/-- The step rule with a `Std.WP` premise: if, from `m`, `Machine.step` either succeeds into a
machine from which the execution `Leads` on, or ends with an accepted outcome, then `Leads`
from `m`. -/
theorem Leads.of_triple {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {m : Machine M}
    (h : ⦃fun o' m' => o' = o ∧ m' = m⦄ Machine.step
          ⦃fun _ _ m' => Leads o I Q m'; estack⟨fun e m' => OutcomeOk Q e m'⟩⦄) :
    Leads o I Q m := by
  have h' := (MachineM.triple_iff _ _ _ _).mp h o m ⟨rfl, rfl⟩
  refine Leads.step ?_
  rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;> rw [hs] at h' <;> exact h'

end MiniRust
