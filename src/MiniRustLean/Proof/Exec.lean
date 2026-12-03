import MiniRustLean.Proof.Fuel

/-!
# A program logic over machine steps

`interp` is a fuel loop over `Machine.step` (`runSteps`). This module gives the rules to reason
about that loop one step at a time, independently of the fuel:

* `Exec o P Q`: from every machine satisfying `P`, the step loop, with any fuel, either has no
  result (`outOfFuel`, `noBehavior`) or ends with an outcome and a machine satisfying `Q`.
* `Leads o I Q m`: a finite symbolic execution from `m`, one `Machine.step` per constructor,
  that ends either in a state satisfying `I` or with an outcome satisfying `Q`.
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

/-- A finite symbolic execution from `m`: one constructor per `Machine.step`, ending in a state
satisfying `I` (`here`) or with an outcome accepted by `Q` (`stop`). -/
inductive Leads (o : Oracle) (I : (Machine M) → Prop) (Q : Outcome → Machine M → Prop) : (Machine M) → Prop
  /-- `m` satisfies the target predicate. -/
  | here {m} : I m → Leads o I Q m
  /-- One step from `m` succeeds with machine `m'`, from which the execution continues. -/
  | next {m m'} : Machine.step.run' o m = (.ok (), m') → Leads o I Q m' → Leads o I Q m
  /-- One step from `m` ends the run with outcome `e`, accepted by `Q`. -/
  | stop {m e m'} : Machine.step.run' o m = (.error e, m') → OutcomeOk Q e m' → Leads o I Q m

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

/-- `simp` only rewrites the machine of a `Leads` goal, never the target predicate or the
postcondition (which do not change during symbolic execution). -/
@[congr] theorem Leads.congr_machine {o : Oracle} {I : (Machine M) → Prop}
    {Q : Outcome → Machine M → Prop} {m m' : Machine M} (h : m = m') :
    Leads o I Q m = Leads o I Q m' := h ▸ rfl

/-- `simp` only rewrites the step result of an `AfterStep` goal. -/
@[congr] theorem AfterStep.congr_result {R : (Machine M) → Prop} {Q : Outcome → Machine M → Prop}
    {r r' : Except Outcome Unit × (Machine M)} (h : r = r') :
    AfterStep R Q r = AfterStep R Q r' := h ▸ rfl

/-- Take one step: `Leads` from `m` follows from the step's result. -/
theorem Leads.step {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop} {m : Machine M}
    (h : AfterStep (Leads o I Q) Q (Machine.step.run' o m)) : Leads o I Q m := by
  rcases hs : Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;> rw [hs] at h
  · exact .stop hs h
  · exact .next hs h

/-- The step loop from a `Leads` state, assuming the invariant is correct for all fuel `≤ n`. -/
theorem Leads.run {o : Oracle} {I : (Machine M) → Prop} {Q : Outcome → Machine M → Prop} {m : Machine M}
    (h : Leads o I Q m) : ∀ n, (∀ k ≤ n, ExecN o k I Q) → RunPC Q ((runSteps n).run' o m) := by
  induction h with
  | here hI => exact fun n hinv => hinv n (Nat.le_refl n) _ hI
  | @next m m' hs _ ih =>
    intro n hinv
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      simp only [runSteps, run'_bind, hs, bindK_ok]
      exact ih n (fun k hk => hinv k (Nat.le_succ_of_le hk))
  | @stop m e m' hs hq =>
    intro n _
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      simp only [runSteps, run'_bind, hs, bindK_error]
      rcases hq with h | h | h
      · exact Or.inl (by simp [toOutcome, h])
      · exact Or.inr (Or.inl (by simpa [toOutcome] using h))
      · exact Or.inr (Or.inr (by simpa [toOutcome] using h))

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

end MiniRust
