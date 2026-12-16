import MiniRustLean.Proof.Exec
import MiniRustLean.Proof.Attr
import MiniRustLean.Entry

/-!
# Total correctness

`Leads` (`MiniRustLean.Proof.Exec`) is partial correctness: it is defined as `∀ n` over the
first `n` steps, so a run that never reaches its target satisfies it. This module adds the
total twin (`docs/PLAN-VG-SUPPORT.md`, part B; Javier, 2026-12-05):

* `TotalCorrect Q r`: the run ended (`r.1 ≠ outOfFuel`) and either the oracle answered a `pick`
  outside what the spec allows (`noBehavior`: such an oracle is not an execution, so it is
  vacuous, as in partial correctness) or `Q` holds of the outcome and the final machine.
  The statement about a program: `∀ o, ∃ fuel, TotalCorrect Q (interp M params fuel prog o)`,
  and then for every larger fuel too (`TotalCorrect.mono`, from `interp_mono`).
* `AfterStepT`, `OutcomeOkT`: `AfterStep` and `OutcomeOk` without the `outOfFuel` escape: an
  outcome that ends the run must not be `outOfFuel` (only `runSteps` throws it, never a step,
  so for the concrete outcomes symbolic execution produces the condition is closed by `simp`).
* `ReachesF o d I Q m`: **inductive**, so every run from `m` reaches a state satisfying `I` or
  ends with an outcome accepted by `Q`, in finitely many steps, and takes no step from a
  machine with fewer than `d` frames (`Entry.depth`) before. `Reaches o I Q m` is the floor
  `m`'s own depth: a summary never leaves its callee before its target. Built one step at a
  time (`Reaches.step`, the same shape as `Leads.step`, so symbolic execution proves both, its
  side goal `d ≤ Entry.depth m` closed by the tactic), composed with `ReachesF.bind` (calls, the
  callee's summary lowered to the caller's floor by `ReachesF.floor`), and the loop rules
  `Reaches.cycle`/`cycleEx` (a loop inside a function, its rounds at its own depth) and
  `Ends.cycleEx` (a whole program's loop, its rounds at the program's floor) take a variant.
* `totalCorrect_of_init`: the entry point from `interp`.
-/

namespace MiniRust
variable {M : Type} [Memory M]
open MachineM

/-- The outcome `e` (with machine `m'`) ends the run acceptably for total correctness: it is
not `outOfFuel`, and either this oracle has no behaviour or `Q` holds. -/
def OutcomeOkT (Q : Outcome → Machine M → Prop) (e : Outcome) (m' : Machine M) : Prop :=
  e ≠ .outOfFuel ∧ ((∃ msg, e = .noBehavior msg) ∨ Q e m')

/-- `AfterStep` for total correctness: the step succeeds and `R` holds of the new machine, or it
ends the run with an outcome accepted by `OutcomeOkT Q`. -/
def AfterStepT (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) :
    Except Outcome Unit × (Machine M) → Prop
  | (.ok (), m') => R m'
  | (.error e, m') => OutcomeOkT Q e m'

@[simp] theorem afterStepT_ok (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) (m' : Machine M) :
    AfterStepT R Q (.ok (), m') ↔ R m' := Iff.rfl

@[simp] theorem afterStepT_error (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop)
    (e : Outcome) (m' : Machine M) : AfterStepT R Q (.error e, m') ↔ OutcomeOkT Q e m' := Iff.rfl

@[simp] theorem afterStepT_ite (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) (c : Prop)
    [Decidable c] (a b : Except Outcome Unit × (Machine M)) :
    AfterStepT R Q (if c then a else b) ↔ (c → AfterStepT R Q a) ∧ (¬ c → AfterStepT R Q b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem outcomeOkT_noBehavior (Q : Outcome → Machine M → Prop) (msg : String) (m' : Machine M) :
    OutcomeOkT Q (.noBehavior msg) m' := ⟨Outcome.noConfusion, Or.inl ⟨msg, rfl⟩⟩

@[simp] theorem outcomeOkT_term (Q : Outcome → Machine M → Prop) (t : TerminationInfo) (m' : Machine M) :
    OutcomeOkT Q (.term t) m' ↔ Q (.term t) m' := by
  simp [OutcomeOkT]

attribute [minirust_simps] afterStepT_ok afterStepT_error afterStepT_ite outcomeOkT_noBehavior
  outcomeOkT_term

/-- `simp` only rewrites the step result of an `AfterStepT` goal. -/
@[congr] theorem AfterStepT.congr_result {R : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {r r' : Except Outcome Unit × (Machine M)} (h : r = r') :
    AfterStepT R Q r = AfterStepT R Q r' := h ▸ rfl

theorem OutcomeOkT.toOutcomeOk {Q : Outcome → Machine M → Prop} {e : Outcome} {m' : Machine M}
    (h : OutcomeOkT Q e m') : OutcomeOk Q e m' :=
  h.2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))

theorem OutcomeOkT.mono {Q Q' : Outcome → Machine M → Prop} {e : Outcome} {m' : Machine M}
    (hQ : ∀ e m, Q e m → Q' e m) (h : OutcomeOkT Q e m') : OutcomeOkT Q' e m' :=
  ⟨h.1, h.2.elim Or.inl (fun h => Or.inr (hQ _ _ h))⟩

/-- `AfterStepT` is monotone in the target and the postcondition. -/
theorem AfterStepT.mono {R R' : (Machine M) → Prop} {Q Q' : Outcome → Machine M → Prop}
    {r : Except Outcome Unit × (Machine M)} (hR : ∀ m, R m → R' m)
    (hQ : ∀ e m, Q e m → Q' e m) (h : AfterStepT R Q r) : AfterStepT R' Q' r := by
  rcases r with ⟨⟨⟩ | ⟨⟩, m'⟩
  · exact OutcomeOkT.mono hQ h
  · exact hR _ h

theorem AfterStepT.toAfterStep {R R' : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {r : Except Outcome Unit × (Machine M)} (hR : ∀ m, R m → R' m) (h : AfterStepT R Q r) :
    AfterStep R' Q r := by
  rcases r with ⟨⟨⟩ | ⟨⟩, m'⟩
  · exact OutcomeOkT.toOutcomeOk h
  · exact hR _ h

/-- **Total correctness up to `I`, above `d` frames**: every run from `m` reaches a state
satisfying `I`, or ends with an outcome accepted by `OutcomeOkT Q`, after finitely many steps
(inductive). A step is taken only from a machine whose start thread has at least `d` frames
(`Entry.depth`): a function summary (`d` the callee's depth) reaches its target `I` before the
callee's frame is popped, so the first machine without that frame is in `I` (`Entry.call` stops
there and reads the result). The step is split into its two results, `next` and `stop`, so that
the type is strictly positive; `Reaches.step` is the rule in `AfterStepT` form. -/
inductive ReachesF (o : Oracle) (d : Nat) (I : (Machine M) → Prop)
    (Q : Outcome → Machine M → Prop) : Machine M → Prop where
  /-- `m` satisfies the target. -/
  | here {m : Machine M} : I m → ReachesF o d I Q m
  /-- One step from `m` succeeds with machine `m'`, from which the execution continues. -/
  | next {m m' : Machine M} : d ≤ Entry.depth m → Machine.step.run' o m = (.ok (), m') →
      ReachesF o d I Q m' → ReachesF o d I Q m
  /-- One step from `m` ends the run with outcome `e`, accepted by `Q`. -/
  | stop {m m' : Machine M} {e : Outcome} : d ≤ Entry.depth m → Machine.step.run' o m = (.error e, m') →
      OutcomeOkT Q e m' → ReachesF o d I Q m

/-- **Every run from `m` reaches `I`** (or ends with an outcome `Q` accepts), never with fewer
frames than `m` has before it does. -/
abbrev Reaches (o : Oracle) (I : (Machine M) → Prop) (Q : Outcome → Machine M → Prop)
    (m : Machine M) : Prop :=
  ReachesF o (Entry.depth m) I Q m

theorem Reaches.here {o : Oracle} {d : Nat} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (h : I m) : ReachesF o d I Q m :=
  ReachesF.here h

/-- `Entry.depth` in the form `simp` computes from a machine's literal thread list. -/
@[minirust_depth] theorem Entry.depth_eq (m : Machine M) :
    Entry.depth m = (m.threads[0]?.map (·.stack.length)).getD 0 := by
  unfold Entry.depth; cases m.threads[0]? <;> rfl

attribute [minirust_depth] List.getElem?_cons_zero Option.map_some Option.getD_some
  List.length_cons List.length_nil Nat.zero_add

/-- Fix the floor of a `Reaches` goal to the depth of its machine, computed once (`hd`, by
`minirust_depth`), so that the floor is a small term and not the whole machine. -/
theorem Reaches.of_depth {o : Oracle} {d : Nat} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (hd : Entry.depth m = d)
    (h : ReachesF o d I Q m) : Reaches o I Q m := by subst hd; exact h

/-- `simp` only rewrites the machine of a `Reaches` goal. -/
@[congr] theorem ReachesF.congr_machine {o : Oracle} {d : Nat} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m m' : Machine M} (h : m = m') :
    ReachesF o d I Q m = ReachesF o d I Q m' := by rw [h]

/-- `simp` only rewrites the machine of a `Reaches` goal (its floor is the machine's depth). -/
@[congr] theorem Reaches.congr_machine {o : Oracle} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m m' : Machine M} (h : m = m') :
    Reaches o I Q m = Reaches o I Q m' := by rw [h]

/-- A lower floor is weaker. -/
theorem ReachesF.floor {o : Oracle} {d d' : Nat} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (h : ReachesF o d' I Q m) (hd : d ≤ d') :
    ReachesF o d I Q m := by
  induction h with
  | here h => exact .here h
  | next hm hs _ ih => exact .next (Nat.le_trans hd hm) hs ih
  | stop hm hs he => exact .stop (Nat.le_trans hd hm) hs he

/-- Take one step from a machine with at least `d` frames: `Reaches` from `m` follows from the
step's result (the same shape as `Leads.step`, so symbolic execution proves either). -/
theorem Reaches.step {o : Oracle} {d : Nat} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (hd : d ≤ Entry.depth m)
    (h : AfterStepT (ReachesF o d I Q) Q (Machine.step.run' o m)) : ReachesF o d I Q m := by
  rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;> rw [hs] at h
  · exact .stop hd hs h
  · exact .next hd hs h

/-- **Composition** (the call rule): every run from `m` reaches `R`, and from every `R`-state
every run reaches `I`, all above `d` frames; then every run from `m` reaches `I`. -/
theorem ReachesF.bind {o : Oracle} {d : Nat} {R I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (h : ReachesF o d R Q m)
    (k : ∀ m', R m' → ReachesF o d I Q m') : ReachesF o d I Q m := by
  induction h with
  | here hR => exact k _ hR
  | next hm hs _ ih => exact .next hm hs ih
  | stop hm hs he => exact .stop hm hs he

/-- `Reaches` is monotone in the target and the postcondition. -/
theorem ReachesF.mono {o : Oracle} {d : Nat} {I I' : (Machine M) → Prop}
    {Q Q' : Outcome → Machine M → Prop} {m : Machine M} (h : ReachesF o d I Q m)
    (hI : ∀ m, I m → I' m) (hQ : ∀ e m, Q e m → Q' e m) : ReachesF o d I' Q' m := by
  induction h with
  | here h => exact .here (hI _ h)
  | next hm hs _ ih => exact .next hm hs ih
  | stop hm hs he => exact .stop hm hs (OutcomeOkT.mono hQ he)

/-- Total correctness implies partial correctness. -/
theorem ReachesF.toLeads {o : Oracle} {d : Nat} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (h : ReachesF o d I Q m) : Leads o I Q m := by
  induction h with
  | here h => exact Leads.here h
  | next _ hs _ ih => exact Leads.next hs ih
  | stop _ hs he => exact Leads.stop hs (OutcomeOkT.toOutcomeOk he)

/-- `ReachesF.mono` for a `Reaches` (its floor the machine's depth), so that `h.mono` works. -/
theorem Reaches.mono {o : Oracle} {I I' : (Machine M) → Prop}
    {Q Q' : Outcome → Machine M → Prop} {m : Machine M} (h : Reaches o I Q m)
    (hI : ∀ m, I m → I' m) (hQ : ∀ e m, Q e m → Q' e m) : Reaches o I' Q' m :=
  ReachesF.mono h hI hQ

/-- `ReachesF.bind` for a `Reaches`: the continuation stays above `m`'s depth. -/
theorem Reaches.bind {o : Oracle} {R I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (h : Reaches o R Q m)
    (k : ∀ m', R m' → ReachesF o (Entry.depth m) I Q m') : Reaches o I Q m :=
  ReachesF.bind h k

/-- `ReachesF.toLeads` for a `Reaches`. -/
theorem Reaches.toLeads {o : Oracle} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m : Machine M} (h : Reaches o I Q m) : Leads o I Q m :=
  ReachesF.toLeads h

/-- **Loop rule with a variant.** If from every state satisfying the invariant `J`, with variant
`μ m = k`, every run reaches either a `J`-state with a smaller variant or `R` (or ends
correctly), and no `J`-state has fewer than `d` frames (`hd`: the loop runs in a frame above the
floor), then every run from `J` reaches `R` above `d`. -/
theorem Reaches.cycle {o : Oracle} {d : Nat} {J R : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} (μ : Machine M → Nat)
    (h : ∀ m, J m → Reaches o (fun m' => (J m' ∧ μ m' < μ m) ∨ R m') Q m)
    (hd : ∀ m, J m → d ≤ Entry.depth m) :
    ∀ m, J m → ReachesF o d R Q m := by
  intro m
  induction hk : μ m using Nat.strongRecOn generalizing m with
  | ind k ih =>
    intro hJ
    refine ReachesF.bind (ReachesF.floor (h m hJ) (hd m hJ)) ?_
    rintro m' (⟨hJ', hlt⟩ | hR)
    · exact ih (μ m') (hk ▸ hlt) m' rfl hJ'
    · exact .here hR

/-- **Loop rule with a variant on the invariant's witness.** The invariant is `∃ x, P x m` (e.g.
`x` the number of iterations done); every run from a `P x`-state reaches a `P y`-state with
`f y < f x`, or `R` (or ends correctly), and no `P x`-state has fewer than `d` frames (`hd`,
`minirust_inv_depth`). Then every run from the invariant reaches `R` above `d`. -/
theorem Reaches.cycleEx {α : Type} {o : Oracle} {d : Nat} {R : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} (P : α → Machine M → Prop) (f : α → Nat)
    (h : ∀ x m, P x m → Reaches o (fun m' => (∃ y, P y m' ∧ f y < f x) ∨ R m') Q m)
    (hd : ∀ x m, P x m → d ≤ Entry.depth m) :
    ∀ x m, P x m → ReachesF o d R Q m := by
  intro x
  induction hk : f x using Nat.strongRecOn generalizing x with
  | ind k ih =>
    intro m hP
    refine ReachesF.bind (ReachesF.floor (h x m hP) (hd x m hP)) ?_
    rintro m' (⟨y, hy, hlt⟩ | hR)
    · exact ih (f y) (hk ▸ hlt) y rfl m' hy
    · exact .here hR

/-- Straight-line form: a `Reaches` without a target state (the run ends). -/
abbrev Ends (o : Oracle) (Q : Outcome → Machine M → Prop) (m : Machine M) : Prop :=
  Reaches o (fun _ => False) Q m

/-- `Ends` above the floor `d`. -/
abbrev EndsF (o : Oracle) (d : Nat) (Q : Outcome → Machine M → Prop) (m : Machine M) : Prop :=
  ReachesF o d (fun _ => False) Q m

/-- `Reaches.cycleEx` for a loop that only ends by ending the run (no exit target): every round
from `P x` reaches some `P y` with `f y < f x`, or ends the run correctly. The rounds keep the
floor `d` of the run (a whole program's: they may return below the loop's frame to end it). -/
theorem Ends.cycleEx {α : Type} {o : Oracle} {d : Nat} {Q : Outcome → Machine M → Prop}
    (P : α → Machine M → Prop) (f : α → Nat)
    (h : ∀ x m, P x m → ReachesF o d (fun m' => ∃ y, P y m' ∧ f y < f x) Q m) :
    ∀ x m, P x m → EndsF o d Q m := by
  intro x
  induction hk : f x using Nat.strongRecOn generalizing x with
  | ind k ih =>
    intro m hP
    refine ReachesF.bind (h x m hP) ?_
    rintro m' ⟨y, hy, hlt⟩
    exact ih (f y) (hk ▸ hlt) y rfl m' hy

/-! ## Adequacy -/

/-- `Q` holds of a finished run, or this oracle answered outside the spec; not out of fuel. -/
def TotalCorrect (Q : Outcome → Machine M → Prop) (r : Outcome × Machine M) : Prop :=
  r.1 ≠ .outOfFuel ∧ ((∃ msg, r.1 = .noBehavior msg) ∨ Q r.1 r.2)

theorem TotalCorrect.toPartialCorrect {Q : Outcome → Machine M → Prop} {r : Outcome × Machine M}
    (h : TotalCorrect Q r) : PartialCorrect Q r :=
  h.2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))

/-- `TotalCorrect` of a raw run result. -/
def RunTC (Q : Outcome → Machine M → Prop) (r : Except Outcome Unit × Machine M) : Prop :=
  TotalCorrect Q (toOutcome r.1, r.2)

@[simp] theorem runTC_error (Q : Outcome → Machine M → Prop) (e : Outcome) (m : Machine M) :
    RunTC Q (.error e, m) ↔ OutcomeOkT Q e m := Iff.rfl

/-- A run that `Ends` finishes within some fuel. -/
theorem Ends.run {o : Oracle} {d : Nat} {Q : Outcome → Machine M → Prop} {m : Machine M}
    (h : EndsF o d Q m) : ∃ n, RunTC Q ((runSteps n).run' o m) := by
  induction h with
  | here h => exact h.elim
  | next _ hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    simp only [runSteps, run'_bind, hs, bindK_ok]
    exact hn
  | stop _ hs he =>
    refine ⟨1, ?_⟩
    simp only [runSteps, run'_bind, hs, bindK_error]
    exact he

/-- **Entry point**: a total-correctness statement about `interp` follows from symbolic execution
of `Machine.init` and an `Ends` for the machine it produces. Some fuel suffices, and then every
larger fuel (`TotalCorrect.mono`). -/
theorem totalCorrect_of_init {Q : Outcome → Machine M → Prop} {params : Memory.Params M}
    {prog : Program} {o : Oracle}
    (h : AfterStepT (Ends o Q) Q (Machine.init.run' o (Machine.empty prog params))) :
    ∃ fuel, TotalCorrect Q (interp M params fuel prog o) := by
  rw [show (∃ fuel, TotalCorrect Q (interp M params fuel prog o)) ↔
      ∃ fuel, RunTC Q ((runProgram fuel).run' o (Machine.empty prog params)) from Iff.rfl]
  simp only [runProgram, run'_bind]
  rcases hi : Machine.init.run' o (Machine.empty prog params) with ⟨⟨⟩ | ⟨⟩, m⟩ <;> rw [hi] at h
  · exact ⟨0, h⟩
  · obtain ⟨n, hn⟩ := Ends.run h
    exact ⟨n, hn⟩

/-- Total correctness with some fuel gives it with every larger fuel (fuel monotonicity). -/
theorem TotalCorrect.mono {Q : Outcome → Machine M → Prop} {params : Memory.Params M}
    {prog : Program} {o : Oracle} {n : Nat} (h : TotalCorrect Q (interp M params n prog o)) :
    ∀ k, TotalCorrect Q (interp M params (n + k) prog o) := by
  intro k
  rw [interp_mono params n k prog o h.1]
  exact h

/-- The statement of total correctness about a program: for every oracle, the run ends within
some fuel (and with every larger fuel) with an outcome accepted by `Q`. -/
def TotallyCorrect (M : Type) [Memory M] (params : Memory.Params M) (prog : Program)
    (Q : Outcome → Machine M → Prop) : Prop :=
  ∀ o, ∃ N, ∀ fuel, N ≤ fuel → TotalCorrect Q (interp M params fuel prog o)

theorem TotallyCorrect.of_init {Q : Outcome → Machine M → Prop} {params : Memory.Params M}
    {prog : Program}
    (h : ∀ o, AfterStepT (Ends o Q) Q (Machine.init.run' o (Machine.empty prog params))) :
    TotallyCorrect M params prog Q := by
  intro o
  obtain ⟨n, hn⟩ := totalCorrect_of_init (h o)
  refine ⟨n, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hf
  exact hn.mono k

/-- A weaker postcondition: `Q` implies `Q'` on every outcome. -/
theorem TotallyCorrect.weaken {Q Q' : Outcome → Machine M → Prop} {params : Memory.Params M}
    {prog : Program} (h : TotallyCorrect M params prog Q) (hq : ∀ r m, Q r m → Q' r m) :
    TotallyCorrect M params prog Q' := by
  intro o
  obtain ⟨N, hN⟩ := h o
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨h1, h2⟩ := hN fuel hf
  exact ⟨h1, h2.imp_right (hq _ _)⟩

/-- Total correctness implies partial correctness with every fuel: a run that does not run out
of fuel gives the same result with more fuel (`interp_mono`), where `TotallyCorrect` applies. -/
theorem TotallyCorrect.partialCorrect {Q : Outcome → Machine M → Prop} {params : Memory.Params M}
    {prog : Program} (h : TotallyCorrect M params prog Q) (o : Oracle) (fuel : Nat) :
    PartialCorrect Q (interp M params fuel prog o) := by
  obtain ⟨N, hN⟩ := h o
  by_cases hf : (interp M params fuel prog o).1 = .outOfFuel
  · exact Or.inl hf
  · have h2 := hN (fuel + N) (Nat.le_add_left N fuel)
    rw [interp_mono params fuel N prog o hf] at h2
    exact h2.toPartialCorrect

/-- `lazyLeads` (`Proof/Exec.lean`) for `Reaches`: `simp` simplifies only the machine. -/
simproc ↓ [minirust_unfold] lazyReaches (Reaches _ _ _ _) := fun e => do
  unless e.isAppOf ``Reaches do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

/-- `lazyLeads` (`Proof/Exec.lean`) for `AfterStepT`: `simp` simplifies only the step's result. -/
simproc ↓ [minirust_unfold] lazyAfterStepT (AfterStepT _ _ _) := fun e => do
  unless e.isAppOf ``AfterStepT do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

end MiniRust
