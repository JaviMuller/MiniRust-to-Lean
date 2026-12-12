import MiniRustLean.Interp

/-!
# Running `MachineM` as a state transformer

`MachineM.run'` runs a computation with an oracle on a machine and returns the result and the
final machine. The `@[simp]` equations below let `simp` execute `MachineM` code symbolically;
they are the base of the per-construct step lemmas.
-/

namespace MiniRust
variable {M : Type} [Memory M]

/-- Run a `MachineM` computation with oracle `o` on machine `m`. -/
def MachineM.run' {α : Type} (x : MachineM M α) (o : Oracle) (m : Machine M) :
    Except Outcome α × (Machine M) :=
  ((x.run o).run m).run

namespace MachineM
variable {α β : Type} {o : Oracle} {m : Machine M}

@[simp] theorem run'_pure (a : α) : (pure a : MachineM M α).run' o m = (.ok a, m) := rfl

/-- Continue a run result: `k` on success, propagate the error otherwise. Keeping this as a
named function (instead of a `match`) lets `simp` push it through `if`s (`bindK_ite`), so the
validity conditions of `pick`s end up in one `if` tree at the top of the goal. Generic in the
state `σ`: the machine for `MachineM`, a memory for `MemM`. -/
def bindK {σ β : Type} (r : Except Outcome α × σ) (k : α → σ → Except Outcome β × σ) :
    Except Outcome β × σ :=
  match r with
  | (.ok a, m') => k a m'
  | (.error e, m') => (.error e, m')

/-- `bindK` of a result. Proved by its equation lemma, not by `rfl`: `simp` uses an `rfl` lemma
as a definitional step that leaves nothing in the proof term, and the kernel then has to check
`bindK (r) k ≡ <k's body>` on its own, for an `r` that only reduces to `(.ok a, m')` (a `match`, a
`pure`). The kernel unfolds the side of greater definitional height first (`MachineM.run'` in
the continuation, not `bindK`), i.e. it evaluates the rest of the step symbolically, and runs
out of stack ("deep recursion detected", seen after a `Layout` is read back from a summary's
result). As a rewrite, `simp` first rewrites `r` to `(.ok a, m')` (the kernel checks that
against a constructor, which is cheap) and then applies this lemma. -/
@[simp] theorem bindK_ok {σ : Type} (a : α) (m' : σ) (k : α → σ → Except Outcome β × σ) :
    bindK (.ok a, m') k = k a m' := (bindK.eq_1 (k := k) (a := a) (m' := m')).trans rfl

/-- `bindK` of an error; not `rfl`, for the reason given at `bindK_ok`. -/
@[simp] theorem bindK_error {σ : Type} (e : Outcome) (m' : σ) (k : α → σ → Except Outcome β × σ) :
    bindK (.error e, m') k = (.error e, m') := (bindK.eq_2 (k := k) (e := e) (m' := m')).trans rfl

@[simp] theorem bindK_ite {σ : Type} (c : Prop) [Decidable c] (r₁ r₂ : Except Outcome α × σ)
    (k : α → σ → Except Outcome β × σ) :
    bindK (if c then r₁ else r₂) k = if c then bindK r₁ k else bindK r₂ k := by
  split <;> rfl

@[simp] theorem run'_bind (x : MachineM M α) (f : α → MachineM M β) :
    (x >>= f).run' o m = bindK (x.run' o m) (fun a m' => (f a).run' o m') := by
  simp only [run', bind, ReaderT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    ExceptT.run, ReaderT.run, Id.run, bindK]
  rcases (x o m) with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl

@[simp] theorem run'_map (x : MachineM M α) (f : α → β) :
    (f <$> x).run' o m = bindK (x.run' o m) (fun a m' => (.ok (f a), m')) := by
  rw [← bind_pure_comp, run'_bind]
  rfl

@[simp] theorem run'_seqRight (x : MachineM M α) (y : MachineM M β) :
    (x *> y).run' o m = bindK (x.run' o m) (fun _ m' => y.run' o m') := by
  rw [seqRight_eq_bind, run'_bind]

/-- Projections of an `if` of pairs. -/
@[simp] theorem fst_ite {γ δ : Type} (c : Prop) [Decidable c] (a b : γ × δ) :
    (if c then a else b).1 = if c then a.1 else b.1 := by split <;> rfl

@[simp] theorem snd_ite {γ δ : Type} (c : Prop) [Decidable c] (a b : γ × δ) :
    (if c then a else b).2 = if c then a.2 else b.2 := by split <;> rfl

@[simp] theorem run'_throw (e : Outcome) : (throwThe Outcome e : MachineM M α).run' o m = (.error e, m) :=
  rfl

@[simp] theorem run'_throw' (e : Outcome) : (throw e : MachineM M α).run' o m = (.error e, m) := rfl

@[simp] theorem run'_get : (get : MachineM M (Machine M)).run' o m = (.ok m, m) := rfl

@[simp] theorem run'_set (m' : Machine M) : (set m' : MachineM M PUnit).run' o m = (.ok ⟨⟩, m') := rfl

@[simp] theorem run'_modify (f : (Machine M) → (Machine M)) :
    (modify f : MachineM M PUnit).run' o m = (.ok ⟨⟩, f m) := rfl

@[simp] theorem run'_modifyGet (f : (Machine M) → β × (Machine M)) :
    (modifyGet f : MachineM M β).run' o m = (.ok (f m).1, (f m).2) := rfl

@[simp] theorem run'_read : (read : MachineM M Oracle).run' o m = (.ok o, m) := rfl

@[simp] theorem run'_liftResult (r : Result α) :
    (liftResult r : MachineM M α).run' o m = (r, m) := by
  cases r <;> rfl

/-- A pair whose first component is an `if`: push the `if` out (so `bindK_ite` applies). -/
@[simp] theorem pair_ite {γ δ : Type} (c : Prop) [Decidable c] (a b : γ) (d : δ) :
    ((if c then a else b), d) = if c then (a, d) else (b, d) := by split <;> rfl

/-- Continue a run result with an exception handler (`tryCatch`), as a named function so that
`simp` can push it through `if`s and leave the handler alone until it is needed. -/
def catchK {σ : Type} (r : Except Outcome α × σ) (h : Outcome → σ → Except Outcome α × σ) :
    Except Outcome α × σ :=
  match r with
  | (.ok a, m') => (.ok a, m')
  | (.error e, m') => h e m'

@[simp] theorem catchK_ok {σ : Type} (a : α) (m' : σ) (h : Outcome → σ → Except Outcome α × σ) :
    catchK (.ok a, m') h = (.ok a, m') := rfl

@[simp] theorem catchK_error {σ : Type} (e : Outcome) (m' : σ)
    (h : Outcome → σ → Except Outcome α × σ) : catchK (.error e, m') h = h e m' := rfl

@[simp] theorem catchK_ite {σ : Type} (c : Prop) [Decidable c] (r₁ r₂ : Except Outcome α × σ)
    (h : Outcome → σ → Except Outcome α × σ) :
    catchK (if c then r₁ else r₂) h = if c then catchK r₁ h else catchK r₂ h := by
  split <;> rfl

/-- `simp` rewrites only the computation that runs first, never the continuation: the
continuation is simplified once the first computation has produced a result (`bindK_ok`).
This makes symbolic execution lazy, like the interpreter. -/
@[congr] theorem bindK_congr {σ : Type} {r r' : Except Outcome α × σ} (h : r = r')
    (k : α → σ → Except Outcome β × σ) : bindK r k = bindK r' k := h ▸ rfl

/-- Like `bindK_congr`, for exception handlers. -/
@[congr] theorem catchK_congr {σ : Type} {r r' : Except Outcome α × σ} (h : r = r')
    (k : Outcome → σ → Except Outcome α × σ) : catchK r k = catchK r' k := h ▸ rfl

/-- Replace the state of a run result, whether it succeeded or failed: the result of an
operation on a part of the state (the memory of a machine, `withMem`), put back. -/
def mapK {σ τ : Type} (r : Except Outcome α × σ) (f : σ → τ) : Except Outcome α × τ :=
  (r.1, f r.2)

@[simp] theorem mapK_mk {σ τ : Type} (a : Except Outcome α) (s : σ) (f : σ → τ) :
    mapK (a, s) f = (a, f s) := rfl

@[simp] theorem mapK_ite {σ τ : Type} (c : Prop) [Decidable c] (r₁ r₂ : Except Outcome α × σ)
    (f : σ → τ) : mapK (if c then r₁ else r₂) f = if c then mapK r₁ f else mapK r₂ f := by
  split <;> rfl

@[simp] theorem run'_ite (c : Prop) [Decidable c] (a b : MachineM M α) :
    (if c then a else b).run' o m = if c then a.run' o m else b.run' o m := by
  split <;> rfl

@[simp] theorem run'_tryCatch (x : MachineM M α) (h : Outcome → MachineM M α) :
    (tryCatch x h : MachineM M α).run' o m = catchK (x.run' o m) (fun e m' => (h e).run' o m') := by
  simp only [run', tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind, ReaderT.run, ExceptT.run, catchK]
  rcases (x o m) with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl

/-- The oracle's `pick`: either the answer is valid and the run continues with it, or the run
stops with `noBehavior`. -/
theorem run'_pick (d : IntDistribution) (hint : Int) (pred : Int → Bool) :
    (MonadPick.pick d hint pred : MachineM M Int).run' o m =
      let x := o.pick m.choices d hint pred
      if d.contains x && pred x then (.ok x, { m with choices := m.choices + 1 })
      else (.error (.noBehavior s!"oracle answer {x} is not a valid choice"),
            { m with choices := m.choices + 1 }) := by
  simp only [MonadPick.pick, MachineM.pick, run'_bind, run'_read, run'_get, run'_set, bindK_ok]
  split <;> rfl

/-- The oracle's `predict` (libspecr `predict`, `int2ptr`): the candidate at the predicted index,
or `noBehavior` for an index out of range; the choice counter advances. -/
theorem run'_predict {α : Type} (l : List α) :
    (MonadPredict.predict l : MachineM M α).run' o m =
      match l[o.predict m.choices l.length]? with
      | some x => (.ok x, { m with choices := m.choices + 1 })
      | none => (.error (.noBehavior s!"oracle prediction {o.predict m.choices l.length} is not \
          one of the {l.length} candidates"), { m with choices := m.choices + 1 }) := by
  simp only [MonadPredict.predict, MachineM.predict, run'_bind, run'_read, run'_get, run'_set,
    bindK_ok]
  cases h : l[o.predict m.choices l.length]? <;> simp only <;> rfl

/-- A `pick` from `{0}` (e.g. the thread pick with one thread): the only valid answer is `0`,
so the success branch continues with the literal `0`. -/
theorem run'_pick_zero (hint : Int) (pred : Int → Bool) :
    (MonadPick.pick { start := 0, «end» := 1, divisor := 1 } hint pred : MachineM M Int).run' o m =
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
    (MonadPick.pick { start := 1, «end» := e, divisor := a } hint pred : MachineM M Int).run' o m =
      let x := o.pick m.choices { start := 1, «end» := e, divisor := a } hint pred
      if ({ start := 1, «end» := e, divisor := a } : IntDistribution).contains x && pred x then
        (.ok x, { m with choices := m.choices + 1 })
      else (.error (.noBehavior s!"oracle answer {x} is not a valid choice"),
            { m with choices := m.choices + 1 }) :=
  run'_pick _ hint pred

/-! ### Loops

`for x in l do …` (`forIn`) and `List.mapM` on a list, one element at a time, as lazy `bindK`s
(plan step 4): applied top-down, so that `simp` runs each iteration with its element instead of
first simplifying the loop body generically (with the element as a bound variable), which
doubled the cost of `create_frame`'s and `Return`'s loops. -/

@[simp] theorem run'_forIn_nil {γ : Type} (b : β) (f : γ → β → MachineM M (ForInStep β)) :
    (forIn ([] : List γ) b f).run' o m = (.ok b, m) := rfl

@[simp] theorem run'_forIn_cons {γ : Type} (a : γ) (l : List γ) (b : β)
    (f : γ → β → MachineM M (ForInStep β)) :
    (forIn (a :: l) b f).run' o m =
      bindK ((f a b).run' o m) (fun r m' => match r with
        | .done b => (.ok b, m')
        | .yield b => (forIn l b f).run' o m') := by
  rw [List.forIn_cons, run'_bind]; congr 1; funext r m'; cases r <;> rfl

@[simp] theorem run'_mapM_nil {γ : Type} (f : γ → MachineM M β) :
    (List.mapM f []).run' o m = (.ok [], m) := rfl

@[simp] theorem run'_mapM_cons {γ : Type} (a : γ) (l : List γ) (f : γ → MachineM M β) :
    (List.mapM f (a :: l)).run' o m =
      bindK ((f a).run' o m) (fun b m' =>
        bindK ((List.mapM f l).run' o m') (fun bs m'' => (.ok (b :: bs), m''))) := by
  rw [List.mapM_cons, run'_bind]; congr 1; funext b m'; rw [run'_bind]; rfl

end MachineM

/-! ## Memory operations

The operations of a memory model run in `MemM σ := ExceptT Outcome (StateM σ)` (a `&mut self`
method that may fail) and `allocate` in `NdMemM σ (MachineM M)` (it also picks an address with
the machine's oracle). The equations below execute them in the same way as `MachineM` code:
`MemM.run'` gives the result and the final memory, sequenced with the same `bindK`. -/

/-- Run a `MemM` computation on the memory `s`. -/
def MemM.run' {σ α : Type} (x : MemM σ α) (s : σ) : Except Outcome α × σ :=
  x.run.run s

namespace MemM
open MachineM
variable {σ α β : Type} {s : σ}

@[simp] theorem run'_pure (a : α) : (pure a : MemM σ α).run' s = (.ok a, s) := rfl

@[simp] theorem run'_bind (x : MemM σ α) (f : α → MemM σ β) :
    (x >>= f).run' s = bindK (x.run' s) (fun a s' => (f a).run' s') := by
  simp only [run', bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    ExceptT.run, StateT.run, bindK]
  rcases (x s) with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl

@[simp] theorem run'_map (x : MemM σ α) (f : α → β) :
    (f <$> x).run' s = bindK (x.run' s) (fun a s' => (.ok (f a), s')) := by
  rw [← bind_pure_comp, run'_bind]
  rfl

@[simp] theorem run'_seqRight (x : MemM σ α) (y : MemM σ β) :
    (x *> y).run' s = bindK (x.run' s) (fun _ s' => y.run' s') := by
  rw [seqRight_eq_bind, run'_bind]

@[simp] theorem run'_throw (e : Outcome) : (throwThe Outcome e : MemM σ α).run' s = (.error e, s) :=
  rfl

@[simp] theorem run'_throw' (e : Outcome) : (throw e : MemM σ α).run' s = (.error e, s) := rfl

@[simp] theorem run'_get : (get : MemM σ σ).run' s = (.ok s, s) := rfl

@[simp] theorem run'_set (s' : σ) : (set s' : MemM σ PUnit).run' s = (.ok ⟨⟩, s') := rfl

@[simp] theorem run'_modify (f : σ → σ) : (modify f : MemM σ PUnit).run' s = (.ok ⟨⟩, f s) := rfl

@[simp] theorem run'_modifyGet (f : σ → β × σ) :
    (modifyGet f : MemM σ β).run' s = (.ok (f s).1, (f s).2) := rfl

@[simp] theorem run'_ofResult (r : Result α) : (MemM.ofResult r : MemM σ α).run' s = (r, s) := by
  cases r <;> rfl

@[simp] theorem run'_liftResult (r : Result α) : (liftResult r : MemM σ α).run' s = (r, s) := by
  cases r <;> rfl

@[simp] theorem run'_ite (c : Prop) [Decidable c] (a b : MemM σ α) :
    (if c then a else b).run' s = if c then a.run' s else b.run' s := by
  split <;> rfl

end MemM

/-- `onMemory op`: `op` on the wrapped memory, whose final state is put back. -/
@[simp] theorem ConcurrentMemory.run'_onMemory {α : Type} (op : MemM M α)
    (cm : ConcurrentMemory M) :
    (ConcurrentMemory.onMemory op).run' cm =
      MachineM.mapK (op.run' cm.memory) (fun memory => { cm with memory }) := rfl

namespace Machine

/-- `withMem f`: `f` on the machine's memory, whose final state is put back. -/
@[simp] theorem run'_withMem {α : Type} (f : MemM (ConcurrentMemory M) α) (o : Oracle)
    (m : Machine M) :
    (withMem f).run' o m = MachineM.mapK (f.run' m.mem) (fun mem => { m with mem }) := rfl

end Machine

/-- Run an `NdMemM` computation over `MachineM` (`allocate`) on the memory `s`, with oracle `o`
on machine `m`: the machine's own result (only a `pick` can fail there, with `noBehavior`) of the
memory operation's result and final memory. -/
def NdMemM.run' {σ α : Type} (x : NdMemM σ (MachineM M) α) (s : σ) (o : Oracle) (m : Machine M) :
    Except Outcome (Except Outcome α × σ) × Machine M :=
  (x.run.run s).run' o m

/-- Continue an `NdMemM` result `r` (with machine `m`): `k` on success; on a failure of the
memory operation, stop the operation with that failure (the machine run continues). -/
def NdMemM.ndK {σ α β : Type} (r : Except Outcome α × σ) (m : Machine M)
    (k : α → σ → Machine M → Except Outcome (Except Outcome β × σ) × Machine M) :
    Except Outcome (Except Outcome β × σ) × Machine M :=
  match r with
  | (.ok a, s') => k a s' m
  | (.error e, s') => (.ok (.error e, s'), m)

namespace NdMemM
open MachineM
variable {σ α β : Type} {s : σ} {o : Oracle} {m : Machine M}

@[simp] theorem ndK_ok (a : α) (s' : σ) (m' : Machine M)
    (k : α → σ → Machine M → Except Outcome (Except Outcome β × σ) × Machine M) :
    ndK (.ok a, s') m' k = k a s' m' := rfl

@[simp] theorem ndK_error (e : Outcome) (s' : σ) (m' : Machine M)
    (k : α → σ → Machine M → Except Outcome (Except Outcome β × σ) × Machine M) :
    ndK (.error e, s') m' k = (.ok (.error e, s'), m') := rfl

@[simp] theorem ndK_ite (c : Prop) [Decidable c] (r₁ r₂ : Except Outcome α × σ) (m' : Machine M)
    (k : α → σ → Machine M → Except Outcome (Except Outcome β × σ) × Machine M) :
    ndK (if c then r₁ else r₂) m' k = if c then ndK r₁ m' k else ndK r₂ m' k := by
  split <;> rfl

@[simp] theorem run'_pure (a : α) :
    NdMemM.run' (pure a : NdMemM σ (MachineM M) α) s o m = (.ok (.ok a, s), m) := rfl

@[simp] theorem run'_bind (x : NdMemM σ (MachineM M) α) (f : α → NdMemM σ (MachineM M) β) :
    NdMemM.run' (x >>= f) s o m =
      bindK (NdMemM.run' x s o m) (fun r m' => ndK r m' (fun a s' m'' => NdMemM.run' (f a) s' o m'')) := by
  show (((x >>= f) s) o).run m = _
  unfold NdMemM.run' MachineM.run'
  show _ = bindK ((x s o).run m) _
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, ReaderT.bind,
    ExceptT.run, StateT.run, ReaderT.run, Id.run]
  rcases x s o m with ⟨⟨⟩ | ⟨⟨⟨⟩ | ⟨⟩, _⟩⟩, _⟩ <;> rfl

@[simp] theorem run'_map (x : NdMemM σ (MachineM M) α) (f : α → β) :
    NdMemM.run' (f <$> x) s o m =
      bindK (NdMemM.run' x s o m) (fun r m' => ndK r m' (fun a s' m'' => (.ok (.ok (f a), s'), m''))) := by
  rw [← bind_pure_comp, run'_bind]
  rfl

@[simp] theorem run'_seqRight (x : NdMemM σ (MachineM M) α) (y : NdMemM σ (MachineM M) β) :
    NdMemM.run' (x *> y) s o m =
      bindK (NdMemM.run' x s o m) (fun r m' => ndK r m' (fun _ s' m'' => NdMemM.run' y s' o m'')) := by
  rw [seqRight_eq_bind, run'_bind]

@[simp] theorem run'_throw (e : Outcome) :
    NdMemM.run' (throwThe Outcome e : NdMemM σ (MachineM M) α) s o m = (.ok (.error e, s), m) := rfl

@[simp] theorem run'_get : NdMemM.run' (get : NdMemM σ (MachineM M) σ) s o m = (.ok (.ok s, s), m) :=
  rfl

@[simp] theorem run'_modify (f : σ → σ) :
    NdMemM.run' (modify f : NdMemM σ (MachineM M) PUnit) s o m = (.ok (.ok ⟨⟩, f s), m) := rfl

@[simp] theorem run'_ite (c : Prop) [Decidable c] (a b : NdMemM σ (MachineM M) α) :
    NdMemM.run' (if c then a else b) s o m = if c then NdMemM.run' a s o m else NdMemM.run' b s o m := by
  split <;> rfl

/-- A `pick` is the machine's `pick`; the memory is unchanged. -/
@[simp] theorem run'_pick (d : IntDistribution) (hint : Int) (pred : Int → Bool) :
    NdMemM.run' (MonadPick.pick d hint pred : NdMemM σ (MachineM M) Int) s o m =
      bindK ((MonadPick.pick d hint pred : MachineM M Int).run' o m) (fun a m' => (.ok (.ok a, s), m')) := by
  unfold NdMemM.run' MachineM.run'
  simp only [MonadPick.pick, ExceptT.lift, ExceptT.mk, StateT.lift, ExceptT.run, StateT.run,
    bind, StateT.bind, ReaderT.bind, Functor.map, ReaderT.run, Id.run, ExceptT.bind,
    ExceptT.bindCont, StateT.map]
  rcases MachineM.pick d hint pred o m with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl

end NdMemM

/-- `ConcurrentMemory::allocate`: the underlying memory's `allocate` on the wrapped memory. -/
@[simp] theorem ConcurrentMemory.run'_allocate (kind : AllocationKind) (size : Size) (align : Align)
    (cm : ConcurrentMemory M) (o : Oracle) (m : Machine M) :
    NdMemM.run' (ConcurrentMemory.allocate kind size align) cm o m =
      MachineM.bindK (NdMemM.run' (Memory.allocate kind size align) cm.memory o m)
        (fun r m' => (.ok (MachineM.mapK r (fun memory => { cm with memory })), m')) := by
  simp only [NdMemM.run', ConcurrentMemory.allocate, ExceptT.run, StateT.run, MachineM.run'_bind]
  rfl

namespace Machine

/-- `memAllocate`: `allocate` on the machine's memory, whose final state is put back. -/
@[simp] theorem run'_memAllocate (kind : AllocationKind) (size : Size) (align : Align) (o : Oracle)
    (m : Machine M) :
    (memAllocate kind size align).run' o m =
      MachineM.bindK (NdMemM.run' (ConcurrentMemory.allocate kind size align) m.mem o
          { m with mem := default })
        (fun r m' => MachineM.mapK r (fun mem => { m' with mem })) := by
  simp only [memAllocate, MachineM.run'_bind, MachineM.run'_modifyGet, MachineM.bindK_ok]
  unfold NdMemM.run'
  rcases (StateT.run (ExceptT.run (ConcurrentMemory.allocate kind size align)) m.mem :
      MachineM M _).run' o { m with mem := default } with ⟨⟨⟩ | ⟨⟨⟨⟩ | ⟨⟩, _⟩⟩, _⟩ <;> rfl

/-! The machine's memory operations in one equation each, generic in the memory model: the
operation of the memory model on `m.mem.memory`, with the final memory put back. This skips
the layers in between (`withMem`, the `ConcurrentMemory` method, `onMemory`), which `simp`
would otherwise go through one rewrite and one structure update at a time. -/

theorem run'_memDeallocate (ptr : TPtr M) (kind : AllocationKind) (size : Size) (align : Align)
    (o : Oracle) (m : Machine M) :
    (memDeallocate ptr kind size align).run' o m =
      MachineM.mapK ((Memory.deallocate ptr kind size align).run' m.mem.memory)
        (fun memory => { m with mem := { m.mem with memory } }) := rfl

theorem run'_memStore (ptr : TPtr M) (bytes : List (Byte M)) (align : Align)
    (atomicity : Atomicity) (o : Oracle) (m : Machine M) :
    (memStore ptr bytes align atomicity).run' o m =
      MachineM.mapK ((Memory.store ptr bytes.toArray align).run' m.mem.memory)
        (fun memory => { m with mem := { memory, accesses := m.mem.accesses ++
          [{ ty := .Store, atomicity, addr := ptr.addr, len := bytes.toArray.size }] } }) := rfl

theorem run'_memLoad (ptr : TPtr M) (len : Size) (align : Align) (atomicity : Atomicity)
    (o : Oracle) (m : Machine M) :
    (memLoad ptr len align atomicity).run' o m =
      MachineM.mapK (MachineM.bindK ((Memory.load ptr len align).run' m.mem.memory)
          (fun bytes memory => (.ok bytes.toList, memory)))
        (fun memory => { m with mem := { memory, accesses := m.mem.accesses ++
          [{ ty := .Load, atomicity, addr := ptr.addr, len }] } }) := by
  rw [memLoad, run'_withMem]
  simp only [ConcurrentMemory.load, MemM.run'_bind, MemM.run'_modify, MachineM.bindK_ok,
    ConcurrentMemory.run'_onMemory, MemM.run'_pure]
  rcases (Memory.load ptr len align).run' m.mem.memory with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl

theorem run'_memDeinit (ptr : TPtr M) (len : Size) (align : Align) (o : Oracle) (m : Machine M) :
    (memDeinit ptr len align).run' o m =
      MachineM.mapK ((Memory.store ptr (Array.replicate len .Uninit) align).run' m.mem.memory)
        (fun memory => { m with mem := { memory, accesses := m.mem.accesses ++
          [{ ty := .Store, atomicity := .None, addr := ptr.addr,
             len := (Array.replicate len (AbstractByte.Uninit : Byte M)).size }] } }) := rfl

theorem run'_memEndCall (extra : Memory.FrameExtra M) (o : Oracle) (m : Machine M) :
    (memEndCall extra).run' o m =
      MachineM.mapK ((Memory.end_call extra).run' m.mem.memory)
        (fun memory => { m with mem := { m.mem with memory } }) := rfl

/-- `end_call` of the basic memory model does nothing. -/
theorem run'_memEndCall_basic (extra : Unit) (o : Oracle) (m : Machine BasicMemory) :
    (memEndCall extra).run' o m = (.ok (), m) := rfl

end Machine

/-- `interp` in terms of `run'`. -/
theorem interp_eq (params : Memory.Params M) (fuel : Nat) (prog : Program) (o : Oracle) :
    interp M params fuel prog o =
      let r := (runProgram fuel).run' o (Machine.empty prog params)
      (toOutcome r.1, r.2) := rfl

end MiniRust
