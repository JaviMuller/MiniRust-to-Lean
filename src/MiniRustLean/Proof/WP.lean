import MiniRustLean.Proof.Exec
import Std.WP
import Std.Tactic.Do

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
* `Leads.of_triple`, `Leads.of_wp`: the step rule of `MiniRustLean.Proof.Exec` with its premise
  stated as a `Std.WP` triple about `Machine.step`, or as its weakest precondition at the concrete
  state (the form in which `vcgen` computes on the machine).
* `@[spec]` lemmas for the primitives `vcgen` cannot unfold usefully: the oracle's `pick` (its
  answer generalised to a variable, as `minirust_gen_picks` does) and `liftResult`.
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

/-- Auto-framing spec of the oracle's `pick`, with the answer generalised: for the answer `x`
(whatever the oracle says), a valid `x` continues with `Q x`, an invalid one ends the run with
`noBehavior`; the choice counter advances. -/
@[spec] theorem pick_spec (d : IntDistribution) (hint : Int) (pred : Int → Bool)
    {Q : Int → Oracle → Machine M → Prop} {E : EStack⟨Outcome → Machine M → Prop⟩} :
    ⦃fun o m => ∀ x, x = o.pick m.choices d hint pred →
        ((d.contains x && pred x) = true → Q x o { m with choices := m.choices + 1 }) ∧
        ((d.contains x && pred x) = false →
          E.1 (.noBehavior s!"oracle answer {x} is not a valid choice")
            { m with choices := m.choices + 1 })⦄
      (MonadPick.pick d hint pred : MachineM M Int) ⦃Q; E⦄ := by
  constructor
  intro o m h
  obtain ⟨h1, h2⟩ := h _ rfl
  rw [wp_eq, run'_pick]
  dsimp only
  by_cases hc : (d.contains (o.pick m.choices d hint pred) && pred (o.pick m.choices d hint pred)) = true
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 (by simpa using hc)

/-- Spec of `liftResult`: a pure `Result` lifted into `MachineM`. -/
@[spec] theorem liftResult_spec {α : Type} (r : Result α)
    {Q : α → Oracle → Machine M → Prop} {E : EStack⟨Outcome → Machine M → Prop⟩} :
    ⦃fun o m => match r with | .ok a => Q a o m | .error e => E.1 e m⦄
      (liftResult r : MachineM M α) ⦃Q; E⦄ := by
  constructor
  intro o m h
  rw [wp_eq, run'_liftResult]
  cases r <;> exact h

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

/-- The step rule with its premise as the weakest precondition of `Machine.step` at the concrete
state (the reference's pattern for state monads): `vcgen` then computes on the machine itself. -/
theorem Leads.of_wp {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop} {m : Machine M}
    (h : WP.wp Machine.step (fun _ _ m' => Leads o I Q m') estack⟨fun e m' => OutcomeOk Q e m'⟩ o m) :
    Leads o I Q m := by
  rw [MachineM.wp_eq] at h
  refine Leads.step ?_
  rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;> rw [hs] at h <;> exact h

end MiniRust
