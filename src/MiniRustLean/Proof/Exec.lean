import MiniRustLean.Proof.Fuel

/-!
# A program logic over machine steps

`interp` is a fuel loop over `Machine.step` (`runSteps`). This module gives the rules to reason
about that loop one step at a time, independently of the fuel:

* `Exec o P Q`: from every machine satisfying `P`, the step loop, with any fuel, either has no
  result (`outOfFuel`, `noBehavior`) or ends with an outcome and a machine satisfying `Q`.
* `Leads o I Q m`: every run from `m`, up to the first state satisfying `I`, is partially
  correct for `Q`. Proved one `Machine.step` at a time (`Leads.step`, `Leads.here`), so a finite
  symbolic execution that ends in `I` or with an outcome proves it; `Leads.bind` composes two
  (the call rule: a callee's summary up to its return, then the caller), `Leads.cycle` is the
  loop rule inside it.
* `Exec.of_cycle` (**the back-edge / loop rule**, proved once): if from every `I`-state at
  least one step leads (`Leads`) back to `I` or to an outcome satisfying `Q`, then `Exec o I Q`.
  `I` is the loop invariant, typically "the current frame is at the loop header block and the
  locals satisfy ...". Straight-line code uses `I := fun _ => False`.
* `Exec.of_leads`: compose a finite prefix with an `Exec` for the states it reaches.
* `partialCorrect_of_init`: the entry point from `interp`.

The fuel never appears in these rules; it is handled once, in the proofs below.
-/

namespace MiniRust
variable {M : Type} [Memory M]
open MachineM

/-- The final outcome `e` (with machine `m'`) of a run is acceptable for `Q`: it is either an
interpreter-only "no result" or satisfies `Q`. -/
def OutcomeOk (Q : Outcome → Machine M → Prop) (e : Outcome) (m' : Machine M) : Prop :=
  e = .outOfFuel ∨ (∃ msg, e = .noBehavior msg) ∨ Q e m'

/-- `Exec o P Q`: from every machine satisfying `P`, every run of the step loop is partially
correct for `Q`. -/
def Exec (o : Oracle) (P : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) : Prop :=
  ∀ n m, P m → RunPC Q ((runSteps n).run' o m)

/-- `Exec` with a fixed fuel (used in the proofs of the rules). -/
def ExecN (o : Oracle) (n : Nat) (P : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) : Prop :=
  ∀ m, P m → RunPC Q ((runSteps n).run' o m)

/-- What one step from a state must achieve: given the step's result `r`, either it succeeds
and `R` holds of the new machine, or it ends with an outcome accepted by `Q`. -/
def AfterStep (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) :
    Except Outcome Unit × (Machine M) → Prop
  | (.ok (), m') => R m'
  | (.error e, m') => OutcomeOk Q e m'

@[simp] theorem afterStep_ok (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) (m' : Machine M) :
    AfterStep R Q (.ok (), m') ↔ R m' := Iff.rfl

@[simp] theorem afterStep_error (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) (e : Outcome)
    (m' : Machine M) : AfterStep R Q (.error e, m') ↔ OutcomeOk Q e m' := Iff.rfl

@[simp] theorem afterStep_ite (R : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) (c : Prop)
    [Decidable c] (a b : Except Outcome Unit × (Machine M)) :
    AfterStep R Q (if c then a else b) ↔ (c → AfterStep R Q a) ∧ (¬ c → AfterStep R Q b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem outcomeOk_noBehavior (Q : Outcome → Machine M → Prop) (msg : String) (m' : Machine M) :
    OutcomeOk Q (.noBehavior msg) m' := Or.inr (Or.inl ⟨msg, rfl⟩)

@[simp] theorem outcomeOk_term (Q : Outcome → Machine M → Prop) (t : TerminationInfo) (m' : Machine M) :
    OutcomeOk Q (.term t) m' ↔ Q (.term t) m' := by
  simp [OutcomeOk]

/-- `AfterStep` is monotone in the target and the postcondition. -/
theorem AfterStep.mono {R R' : (Machine M) → Prop} {Q Q' : Outcome → Machine M → Prop}
    {r : Except Outcome Unit × (Machine M)} (hR : ∀ m, R m → R' m)
    (hQ : ∀ e m, Q e m → Q' e m) (h : AfterStep R Q r) : AfterStep R' Q' r := by
  rcases r with ⟨⟨⟩ | ⟨⟩, m'⟩
  · rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hQ _ _ h))
  · exact hR _ h

/-- `LeadsN o I Q n m`: the first `n` steps from `m`, up to the first state satisfying `I`,
either succeed or end the run with an outcome accepted by `Q`. -/
def LeadsN (o : Oracle) (I : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) :
    Nat → (Machine M) → Prop
  | 0, _ => True
  | n + 1, m => I m ∨ AfterStep (LeadsN o I Q n) Q (Machine.step.run' o m)

/-- **Partial correctness up to `I`**: every run from `m`, until it first reaches a state
satisfying `I`, either goes on forever (or has no result) or ends with an outcome accepted by
`Q`. Built one `Machine.step` at a time (`Leads.step`, `Leads.here`); composed with `Leads.bind`
(the call rule: run a callee up to its return, then the caller), and loops inside it are handled
by `Leads.cycle`. A finite symbolic execution that ends in `I` or with an outcome proves it, and
so does an `Exec` (`Leads.of_exec`). -/
def Leads (o : Oracle) (I : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) (m : Machine M) :
    Prop :=
  ∀ n, LeadsN o I Q n m

/-- `m` satisfies the target predicate. -/
theorem Leads.here {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {m : Machine M} (h : I m) : Leads o I Q m
  | 0 => trivial
  | _ + 1 => Or.inl h

/-- Take one step: `Leads` from `m` follows from the step's result. -/
theorem Leads.step {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop} {m : Machine M}
    (h : AfterStep (Leads o I Q) Q (Machine.step.run' o m)) : Leads o I Q m
  | 0 => trivial
  | n + 1 => Or.inr (h.mono (fun _ h' => h' n) (fun _ _ h => h))

/-- One step from `m` succeeds with machine `m'`, from which the execution continues. -/
theorem Leads.next {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {m m' : Machine M} (hs : Machine.step.run' o m = (.ok (), m')) (h : Leads o I Q m') :
    Leads o I Q m :=
  Leads.step (by rw [hs]; exact h)

/-- One step from `m` ends the run with outcome `e`, accepted by `Q`. -/
theorem Leads.stop {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {m m' : Machine M} {e : Outcome} (hs : Machine.step.run' o m = (.error e, m'))
    (h : OutcomeOk Q e m') : Leads o I Q m :=
  Leads.step (by rw [hs]; exact h)

/-- `simp` only rewrites the machine of a `Leads` goal, never the target predicate or the
postcondition (which do not change during symbolic execution). -/
@[congr] theorem Leads.congr_machine {o : Oracle} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m m' : Machine M} (h : m = m') :
    Leads o I Q m = Leads o I Q m' := h ▸ rfl

/-- `simp` only rewrites the step result of an `AfterStep` goal. -/
@[congr] theorem AfterStep.congr_result {R : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {r r' : Except Outcome Unit × (Machine M)} (h : r = r') :
    AfterStep R Q r = AfterStep R Q r' := h ▸ rfl

/-- **Composition** (the call rule): if every run from `m` up to `R` is correct, and from every
`R`-state every run up to `I` is, then every run from `m` up to `I` is. A callee's summary is a
`Leads` up to its return states; the caller continues from each of them. -/
theorem Leads.bind {o : Oracle} {R I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {m : Machine M} (h : Leads o R Q m) (k : ∀ m', R m' → Leads o I Q m') : Leads o I Q m := by
  have key : ∀ n m, LeadsN o R Q n m → LeadsN o I Q n m := by
    intro n
    induction n with
    | zero => intro _ _; trivial
    | succ n ih =>
      intro m h
      rcases h with h | h
      · exact k m h (n + 1)
      · exact Or.inr (h.mono (ih ·) (fun _ _ h => h))
  exact fun n => key n m (h n)

/-- `Leads` is monotone in the target and the postcondition. -/
theorem Leads.mono {o : Oracle} {I I' : (Machine M) → Prop} {Q Q' : Outcome → Machine M → Prop}
    {m : Machine M} (h : Leads o I Q m) (hI : ∀ m, I m → I' m) (hQ : ∀ e m, Q e m → Q' e m) :
    Leads o I' Q' m := by
  have key : ∀ n m, LeadsN o I Q n m → LeadsN o I' Q' n m := by
    intro n
    induction n with
    | zero => intro _ _; trivial
    | succ n ih =>
      intro m h
      rcases h with h | h
      · exact Or.inl (hI m h)
      · exact Or.inr (h.mono (ih ·) hQ)
  exact fun n => key n m (h n)

/-- **Loop rule inside `Leads`**: if from every state satisfying the invariant `J`, at least one
step leads back to `J` or on to `R` (correctly), then every run from `J` up to `R` is correct.
Proved by induction on the fuel: each round of the loop takes at least one step. -/
theorem Leads.cycle {o : Oracle} {J R : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    (h : ∀ m, J m → AfterStep (Leads o (fun m => J m ∨ R m) Q) Q (Machine.step.run' o m)) :
    ∀ m, J m → Leads o R Q m := by
  -- From `J ∨ R` up to `R`, given the loop for all smaller fuel.
  have lift : ∀ n, (∀ k ≤ n, ∀ m, J m → LeadsN o R Q k m) →
      ∀ m, LeadsN o (fun m => J m ∨ R m) Q n m → LeadsN o R Q n m := by
    intro n
    induction n with
    | zero => intro _ _ _; trivial
    | succ n ih =>
      intro hJ m h
      rcases h with (h | h) | h
      · exact hJ (n + 1) (Nat.le_refl _) m h
      · exact Or.inl h
      · exact Or.inr (h.mono (ih (fun k hk => hJ k (Nat.le_succ_of_le hk))) (fun _ _ h => h))
  have key : ∀ n, ∀ k ≤ n, ∀ m, J m → LeadsN o R Q k m := by
    intro n
    induction n with
    | zero => intro k hk _ _; rw [Nat.le_zero.mp hk]; trivial
    | succ n ih =>
      intro k hk m hm
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact ih k (Nat.le_of_lt_succ hk) m hm
      · exact Or.inr ((h m hm).mono (fun m' h' => lift n ih m' (h' n)) (fun _ _ h => h))
  exact fun m hm n => key n n (Nat.le_refl n) m hm

/-- The step loop from a `Leads` state, assuming the invariant is correct for all fuel `≤ n`. -/
theorem Leads.run {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop} {m : Machine M}
    (h : Leads o I Q m) : ∀ n, (∀ k ≤ n, ExecN o k I Q) → RunPC Q ((runSteps n).run' o m) := by
  have key : ∀ n m, LeadsN o I Q n m → (∀ k ≤ n, ExecN o k I Q) →
      RunPC Q ((runSteps n).run' o m) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact Or.inl rfl
    | succ n ih =>
      intro m h hinv
      rcases h with h | h
      · exact hinv (n + 1) (Nat.le_refl _) m h
      · simp only [runSteps, run'_bind]
        rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;> rw [hs] at h
        · rcases h with h | h | h
          · exact Or.inl (by simp [toOutcome, h])
          · exact Or.inr (Or.inl (by simpa [toOutcome] using h))
          · exact Or.inr (Or.inr (by simpa [toOutcome] using h))
        · exact ih m' h (fun k hk => hinv k (Nat.le_succ_of_le hk))
  exact fun n hinv => key n m (h n) hinv

/-- **Loop rule.** If from every state satisfying the invariant `I`, at least one step leads back
to `I` or to an outcome accepted by `Q`, then every run from `I` is partially correct for `Q`. -/
theorem Exec.of_cycle {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    (h : ∀ m, I m → AfterStep (Leads o I Q) Q (Machine.step.run' o m)) : Exec o I Q := by
  have key : ∀ n, ∀ k ≤ n, ExecN o k I Q := by
    intro n
    induction n with
    | zero =>
      intro k hk m _
      rw [Nat.le_zero.mp hk]
      exact Or.inl rfl
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hk | hk
      · exact ih k (Nat.le_of_lt_succ hk)
      · subst hk
        intro m hI
        have h1 := h m hI
        simp only [runSteps, run'_bind]
        rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;> rw [hs] at h1
        · rcases h1 with h1 | h1 | h1
          · exact Or.inl (by simp [toOutcome, h1])
          · exact Or.inr (Or.inl (by simpa [toOutcome] using h1))
          · exact Or.inr (Or.inr (by simpa [toOutcome] using h1))
        · exact h1.run n ih
  exact fun n m hI => key n n (Nat.le_refl n) m hI

/-- Compose a finite prefix (`Leads` into `I`) with an `Exec` from `I`. -/
theorem Exec.of_leads {o : Oracle} {P I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    (hI : Exec o I Q) (h : ∀ m, P m → Leads o I Q m) : Exec o P Q :=
  fun n m hP => (h m hP).run n (fun k _ m' hm' => hI k m' hm')

/-- Straight-line programs: a `Leads` without a target state. -/
theorem Exec.of_leads_false {o : Oracle} {P : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    (h : ∀ m, P m → Leads o (fun _ => False) Q m) : Exec o P Q :=
  Exec.of_leads (fun _ _ h => h.elim) h

/-- One step at the level of `Exec` (used to run a prefix of the program before choosing a loop
invariant that mentions the addresses allocated in that prefix). -/
theorem Exec.step {o : Oracle} {Q : Outcome → Machine M → Prop} {m : Machine M}
    (h : AfterStep (fun m' => Exec o (· = m') Q) Q (Machine.step.run' o m)) :
    Exec o (· = m) Q := by
  intro n m' hm
  subst hm
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    simp only [runSteps, run'_bind]
    rcases hs : Machine.step.run' o m' with ⟨⟨⟩ | ⟨⟩, m''⟩ <;> rw [hs] at h
    · rcases h with h | h | h
      · exact Or.inl (by simp [toOutcome, h])
      · exact Or.inr (Or.inl (by simpa [toOutcome] using h))
      · exact Or.inr (Or.inr (by simpa [toOutcome] using h))
    · exact h n m'' rfl

/-- An `Exec` from `m` gives `Leads` from `m` up to any target: the run is correct to its end. -/
theorem Leads.of_exec {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {m : Machine M} (h : Exec o (· = m) Q) : Leads o I Q m := by
  have key : ∀ n m, Exec o (· = m) Q → LeadsN o I Q n m := by
    intro n
    induction n with
    | zero => intro _ _; trivial
    | succ n ih =>
      intro m h
      refine Or.inr ?_
      rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩
      · have h1 := h 1 m rfl
        simp only [runSteps, run'_bind, hs, bindK_error] at h1
        rcases h1 with h1 | h1 | h1
        · exact Or.inl (by simpa [toOutcome] using h1)
        · exact Or.inr (Or.inl (by simpa [toOutcome] using h1))
        · exact Or.inr (Or.inr (by simpa [toOutcome] using h1))
      · refine ih m' (fun k m'' hm => ?_)
        subst hm
        have h1 := h (k + 1) m rfl
        simp only [runSteps, run'_bind, hs, bindK_ok] at h1
        exact h1
  exact fun n => key n m h

/-- Entry point: a triple about `interp` follows from the result of `Machine.init` and an `Exec`
for the initial state. -/
theorem partialCorrect_of_init {Q : Outcome → Machine M → Prop} {params : Memory.Params M}
    {prog : Program} {o : Oracle}
    (h : AfterStep (fun m => Exec o (· = m) Q) Q (Machine.init.run' o (Machine.empty prog params))) :
    ∀ fuel, PartialCorrect Q (interp M params fuel prog o) := by
  intro fuel
  rw [partialCorrect_interp]
  simp only [runProgram, run'_bind]
  rcases hi : Machine.init.run' o (Machine.empty prog params) with ⟨⟨⟩ | ⟨⟩, m⟩ <;> rw [hi] at h
  · rcases h with h | h | h
    · exact Or.inl (by simp [toOutcome, h])
    · exact Or.inr (Or.inl (by simpa [toOutcome] using h))
    · exact Or.inr (Or.inr (by simpa [toOutcome] using h))
  · exact h fuel m rfl

/-- `simp` on a `Leads` goal simplifies only the last argument (the machine, or the step's result of
`AfterStep`) and the rules for the head (`afterStep_ok`, `afterStep_ite`, …), never the target `I` or the outcome
condition `Q` (`MiniRust.Simprocs.lazyK`). `@[congr]` alone does not ensure this: when the machine
does not change (the `try minirust_exec` after a step), `simp` drops the congruence lemma and
simplifies every argument; in a loop proof the target holds the variant
(`xs.length - y < xs.length - i` under `∃ y`), and the `omega` simprocs' case splits on it, with
the loop's address facts, did not finish (Kadane's loop step). -/
simproc ↓ [minirust_unfold] lazyLeads (Leads _ _ _ _) := fun e => do
  unless e.isAppOf ``Leads do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

/-- `lazyLeads` (`Proof/Exec.lean`) for `AfterStep`: `simp` simplifies only the step's result. -/
simproc ↓ [minirust_unfold] lazyAfterStep (AfterStep _ _ _) := fun e => do
  unless e.isAppOf ``AfterStep do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

end MiniRust
