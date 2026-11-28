import MiniRustLean.Interp

/-!
# Running `MachineM` as a state transformer

`MachineM.run'` runs a computation with an oracle on a machine and returns the result and the
final machine. The `@[simp]` equations below let `simp` execute `MachineM` code symbolically;
they are the base of the per-construct step lemmas.
-/

namespace MiniRust

/-- Run a `MachineM` computation with oracle `o` on machine `m`. -/
def MachineM.run' {α : Type} (x : MachineM α) (o : Oracle) (m : Machine) :
    Except Outcome α × Machine :=
  ((x.run o).run m).run

namespace MachineM
variable {α β : Type} {o : Oracle} {m : Machine}

@[simp] theorem run'_pure (a : α) : (pure a : MachineM α).run' o m = (.ok a, m) := rfl

/-- Continue a run result: `k` on success, propagate the error otherwise. Keeping this as a
named function (instead of a `match`) lets `simp` push it through `if`s (`bindK_ite`), so the
validity conditions of `pick`s end up in one `if` tree at the top of the goal. -/
def bindK {β : Type} (r : Except Outcome α × Machine) (k : α → Machine → Except Outcome β × Machine) :
    Except Outcome β × Machine :=
  match r with
  | (.ok a, m') => k a m'
  | (.error e, m') => (.error e, m')

@[simp] theorem bindK_ok (a : α) (m' : Machine) (k : α → Machine → Except Outcome β × Machine) :
    bindK (.ok a, m') k = k a m' := rfl

@[simp] theorem bindK_error (e : Outcome) (m' : Machine) (k : α → Machine → Except Outcome β × Machine) :
    bindK (.error e, m') k = (.error e, m') := rfl

@[simp] theorem bindK_ite (c : Prop) [Decidable c] (r₁ r₂ : Except Outcome α × Machine)
    (k : α → Machine → Except Outcome β × Machine) :
    bindK (if c then r₁ else r₂) k = if c then bindK r₁ k else bindK r₂ k := by
  split <;> rfl

@[simp] theorem run'_bind (x : MachineM α) (f : α → MachineM β) :
    (x >>= f).run' o m = bindK (x.run' o m) (fun a m' => (f a).run' o m') := by
  simp only [run', bind, ReaderT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    ExceptT.run, ReaderT.run, Id.run, bindK]
  rcases (x o m) with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl

@[simp] theorem run'_map (x : MachineM α) (f : α → β) :
    (f <$> x).run' o m = bindK (x.run' o m) (fun a m' => (.ok (f a), m')) := by
  rw [← bind_pure_comp, run'_bind]
  rfl

@[simp] theorem run'_seqRight (x : MachineM α) (y : MachineM β) :
    (x *> y).run' o m = bindK (x.run' o m) (fun _ m' => y.run' o m') := by
  rw [seqRight_eq_bind, run'_bind]

/-- Projections of an `if` of pairs. -/
@[simp] theorem fst_ite {γ δ : Type} (c : Prop) [Decidable c] (a b : γ × δ) :
    (if c then a else b).1 = if c then a.1 else b.1 := by split <;> rfl

@[simp] theorem snd_ite {γ δ : Type} (c : Prop) [Decidable c] (a b : γ × δ) :
    (if c then a else b).2 = if c then a.2 else b.2 := by split <;> rfl

@[simp] theorem run'_throw (e : Outcome) : (throwThe Outcome e : MachineM α).run' o m = (.error e, m) :=
  rfl

@[simp] theorem run'_throw' (e : Outcome) : (throw e : MachineM α).run' o m = (.error e, m) := rfl

@[simp] theorem run'_get : (get : MachineM Machine).run' o m = (.ok m, m) := rfl

@[simp] theorem run'_set (m' : Machine) : (set m' : MachineM PUnit).run' o m = (.ok ⟨⟩, m') := rfl

@[simp] theorem run'_modify (f : Machine → Machine) :
    (modify f : MachineM PUnit).run' o m = (.ok ⟨⟩, f m) := rfl

@[simp] theorem run'_modifyGet (f : Machine → β × Machine) :
    (modifyGet f : MachineM β).run' o m = (.ok (f m).1, (f m).2) := rfl

@[simp] theorem run'_read : (read : MachineM Oracle).run' o m = (.ok o, m) := rfl

@[simp] theorem run'_liftResult (r : Result α) :
    (liftResult r : MachineM α).run' o m =
      match r with
      | .ok a => (.ok a, m)
      | .error e => (.error e, m) := by
  cases r <;> rfl

@[simp] theorem run'_tryCatch (x : MachineM α) (h : Outcome → MachineM α) :
    (tryCatch x h : MachineM α).run' o m =
      match x.run' o m with
      | (.ok a, m') => (.ok a, m')
      | (.error e, m') => (h e).run' o m' := by
  simp only [run', tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind, ReaderT.run, ExceptT.run]
  rcases (x o m) with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl

/-- The oracle's `pick`: either the answer is valid and the run continues with it, or the run
stops with `noBehavior`. -/
theorem run'_pick (d : IntDistribution) (hint : Int) (pred : Int → Bool) :
    (MonadPick.pick d hint pred : MachineM Int).run' o m =
      let x := o.pick m.choices d hint pred
      if d.contains x && pred x then (.ok x, { m with choices := m.choices + 1 })
      else (.error (.noBehavior s!"oracle answer {x} is not a valid choice"),
            { m with choices := m.choices + 1 }) := by
  simp only [MonadPick.pick, MachineM.pick, run'_bind, run'_read, run'_get, run'_set, bindK_ok]
  split <;> rfl

/-- A `pick` from `{0}` (e.g. the thread pick with one thread): the only valid answer is `0`,
so the success branch continues with the literal `0`. -/
theorem run'_pick_zero (hint : Int) (pred : Int → Bool) :
    (MonadPick.pick { start := 0, «end» := 1, divisor := 1 } hint pred : MachineM Int).run' o m =
      let x := o.pick m.choices { start := 0, «end» := 1, divisor := 1 } hint pred
      if x = 0 ∧ pred 0 = true then (.ok 0, { m with choices := m.choices + 1 })
      else (.error (.noBehavior s!"oracle answer {x} is not a valid choice"),
            { m with choices := m.choices + 1 }) := by
  rw [run'_pick]
  simp only
  generalize o.pick m.choices { start := 0, «end» := 1, divisor := 1 } hint pred = x
  by_cases hx : x = 0
  · subst hx
    simp [IntDistribution.contains]
  · have h1 : ¬ ((decide (0 ≤ x) && decide (x < 1) && x % 1 == 0 && pred x) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h0 h1
      omega
    simp only [IntDistribution.contains, hx, false_and, ite_false, h1, Bool.false_eq_true]

/-- `run'_pick` for distributions starting at 1 (allocation addresses). Symbolic execution
uses this form and `run'_pick_zero`, so that a thread `pick` is only rewritten once the number
of threads is concrete. -/
theorem run'_pick_start1 (e a : Int) (hint : Int) (pred : Int → Bool) :
    (MonadPick.pick { start := 1, «end» := e, divisor := a } hint pred : MachineM Int).run' o m =
      let x := o.pick m.choices { start := 1, «end» := e, divisor := a } hint pred
      if ({ start := 1, «end» := e, divisor := a } : IntDistribution).contains x && pred x then
        (.ok x, { m with choices := m.choices + 1 })
      else (.error (.noBehavior s!"oracle answer {x} is not a valid choice"),
            { m with choices := m.choices + 1 }) :=
  run'_pick _ hint pred

end MachineM

/-- `interp` in terms of `run'`. -/
theorem interp_eq (fuel : Nat) (prog : Program) (o : Oracle) :
    interp fuel prog o =
      let r := (runProgram fuel).run' o (Machine.empty prog)
      (toOutcome r.1, r.2) := rfl

end MiniRust
