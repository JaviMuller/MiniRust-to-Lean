import MiniRustLean.Lang.Values
import MiniRustLean.Mem.Concurrent
import MiniRustLean.Mem.IntPtrCast

/-!
# MiniRust abstract machine: state, monad and helpers

Port of the first part of `upstream/minirust/spec/lang/machine.md` (the state and the helper
functions), with `M = BasicMemory<x86_64>`. `Machine::new` and `Machine::step` come after the
evaluation functions, in `MiniRustLean.Lang.Run`.

The interpreter monad `MachineM` is `ReaderT Oracle (ExceptT Outcome (StateM Machine))`:
the spec's `&mut self` methods returning `NdResult<T>` become `MachineM T`. The state survives
exceptions, so the final machine (e.g. its stdout) is available whatever the outcome.

Representation choices (see `docs/DEVIATIONS.md`):
* thread stacks and unwind-payload stacks are lists with the top element *first*;
* `stdout`/`stderr` (`DynWrite` in the spec) are the strings written so far;
* `choices` counts the `pick`s made so far (it indexes the oracle; not in the spec).
-/

namespace MiniRust

/-- The provenance of the memory model in use (`M::Provenance`). -/
abbrev Prov := BasicProvenance

/-- `StackPopAction` (spec/lang/machine.md). -/
inductive StackPopAction where
  /-- This is the bottom of the stack, there is nothing left to do in this thread. -/
  | BottomOfStack
  /-- Go back to the caller. -/
  | BackToCaller (next_block : Option BbName) (unwind_block : Option BbName)
      (ret_val_ptr : ThinPointer Prov)
  deriving Repr, Inhabited

/-- `StackFrame` (spec/lang/machine.md). `extra : M::FrameExtra` is `()` for the basic memory
model and is omitted. -/
structure StackFrame where
  /-- The function this stack frame belongs to. -/
  func : Function
  /-- For each live local, the location in memory where its value is stored. -/
  locals : Map LocalName (ThinPointer Prov)
  /-- What happens after the callee (this function) returns or resumes unwinding. -/
  stack_pop_action : StackPopAction
  /-- The basic block of the next statement/terminator. -/
  next_block : BbName
  /-- The index of the next statement; the terminator if it equals the number of statements. -/
  next_stmt : Nat
  deriving Repr, Inhabited

/-- `ThreadState` (spec/lang/machine.md). -/
inductive ThreadState where
  | Enabled
  | BlockedOnJoin (t : ThreadId)
  | BlockedOnLock (l : Nat)
  | Terminated
  deriving DecidableEq, Repr, Inhabited

/-- `Thread` (spec/lang/machine.md). `stack` and `unwind_payloads` have their top first. -/
structure Thread where
  stack : List StackFrame
  state : ThreadState
  unwind_payloads : List (ThinPointer Prov)
  deriving Repr, Inhabited

/-- `LockState` (spec/lang/step/locks.md). -/
inductive LockState where
  | Unlocked
  | LockedBy (t : ThreadId)
  deriving DecidableEq, Repr, Inhabited

/-- `Machine` (spec/lang/machine.md). -/
structure Machine where
  /-- The program we are executing. -/
  prog : Program
  /-- The contents of memory. -/
  mem : ConcurrentMemory
  /-- The state of the integer-pointer cast subsystem. -/
  intptrcast : IntPtrCast
  /-- The threads (in particular, their stacks). -/
  threads : List Thread
  /-- The currently / most recently active thread. -/
  active_thread : ThreadId
  /-- Threads that have been synchronized by the previous step. -/
  synchronized_threads : List ThreadId
  /-- The locks. -/
  locks : List LockState
  /-- A pointer to each of the global allocations. -/
  global_ptrs : Map GlobalName (ThinPointer Prov)
  /-- A pointer for each function name. -/
  fn_ptrs : Map FnName (ThinPointer Prov)
  /-- A pointer for each vtable. -/
  vtable_ptrs : Map VTableName (ThinPointer Prov)
  /-- What the `PrintStdout` intrinsic wrote. -/
  stdout : String
  /-- What the `PrintStderr` intrinsic wrote. -/
  stderr : String
  /-- Number of non-deterministic choices made so far (indexes the oracle). Not in the spec. -/
  choices : Nat
  deriving Repr, Inhabited

/-- A machine for `prog` before `Machine::new` has run (no memory, no threads). -/
def Machine.empty (prog : Program) : Machine where
  prog
  mem := ConcurrentMemory.new
  intptrcast := IntPtrCast.new
  threads := []
  active_thread := 0
  synchronized_threads := []
  locks := []
  global_ptrs := []
  fn_ptrs := []
  vtable_ptrs := []
  stdout := ""
  stderr := ""
  choices := 0

/-- The interpreter monad: the oracle, outcomes as exceptions, and the machine as state. -/
abbrev MachineM := ReaderT Oracle (ExceptT Outcome (StateM Machine))

/-- libspecr `pick`, answered by the oracle and checked against the spec's predicate. -/
def MachineM.pick (d : IntDistribution) (hint : Int) (pred : Int → Bool) : MachineM Int := do
  let o ← read
  let m ← get
  let x := o.pick m.choices d hint pred
  set { m with choices := m.choices + 1 }
  if d.contains x && pred x then pure x
  else throwThe Outcome (.noBehavior s!"oracle answer {x} is not a valid choice")

instance : MonadPick MachineM := ⟨MachineM.pick⟩

/-- Spec values and places at the machine's provenance. -/
abbrev Val := Value Prov
abbrev Plc := Place Prov
abbrev Ptr := Pointer Prov
abbrev TPtr := ThinPointer Prov
abbrev Byte := AbstractByte Prov

namespace Machine

/-! ## Thread and frame helpers (spec/lang/machine.md) -/

/-- `Machine::active_thread`. -/
def activeThread (m : Machine) : Result Thread :=
  match m.threads[m.active_thread]? with
  | some t => pure t
  | none => specPanic "active thread does not exist"

/-- `Thread::cur_frame`. -/
def _root_.MiniRust.Thread.curFrame (t : Thread) : Result StackFrame :=
  match t.stack with
  | f :: _ => pure f
  | [] => specPanic "`cur_frame` called on empty stack"

/-- `Machine::cur_frame`. -/
def curFrame (m : Machine) : Result StackFrame := do
  Thread.curFrame (← m.activeThread)

/-- Read the current frame. -/
def getCurFrame : MachineM StackFrame := do
  liftResult (curFrame (← get))

/-- `Machine::mutate_active_thread`. -/
def mutateActiveThread (f : Thread → Thread) : MachineM Unit := do
  let m ← get
  let t ← liftResult m.activeThread
  set { m with threads := m.threads.set m.active_thread (f t) }

/-- Replace the current frame (the top of the active thread's stack). -/
def setCurFrame (frame : StackFrame) : MachineM Unit := do
  let m ← get
  let t ← liftResult m.activeThread
  match t.stack with
  | _ :: rest => set { m with threads := m.threads.set m.active_thread { t with stack := frame :: rest } }
  | [] => specPanic "`mutate_cur_frame` called on empty stack!"

/-- `Machine::try_mutate_cur_frame`: run `f` on the current frame (it may also change memory)
and write the new frame back. -/
def tryMutateCurFrame {α : Type} (f : StackFrame → MachineM (α × StackFrame)) : MachineM α := do
  let frame ← getCurFrame
  let (a, frame) ← f frame
  setCurFrame frame
  pure a

/-- `Machine::mutate_cur_stack` for pushing a frame. -/
def pushFrame (frame : StackFrame) : MachineM Unit :=
  mutateActiveThread (fun t => { t with stack := frame :: t.stack })

/-- `Machine::mutate_cur_stack(|stack| stack.pop().unwrap())`. -/
def popFrame : MachineM StackFrame := do
  let m ← get
  let t ← liftResult m.activeThread
  match t.stack with
  | f :: rest =>
    set { m with threads := m.threads.set m.active_thread { t with stack := rest } }
    pure f
  | [] => specPanic "pop from an empty stack"

/-- `StackFrame::jump_to_block`. -/
def _root_.MiniRust.StackFrame.jumpToBlock (f : StackFrame) (b : BbName) : StackFrame :=
  { f with next_block := b, next_stmt := 0 }

/-! ## Memory access helpers -/

/-- Run a memory operation on `self.mem`. -/
def withMem {α : Type} (f : ConcurrentMemory → Result (α × ConcurrentMemory)) : MachineM α := do
  let m ← get
  let (a, mem) ← liftResult (f m.mem)
  set { m with mem }
  pure a

/-- `self.mem.allocate(kind, size, align)`. -/
def memAllocate (kind : AllocationKind) (size : Size) (align : Align) : MachineM TPtr := do
  let (p, mem) ← (← get).mem.allocate kind size align
  modify fun m => { m with mem }
  pure p

/-- `self.mem.deallocate(ptr, kind, size, align)`. -/
def memDeallocate (ptr : TPtr) (kind : AllocationKind) (size : Size) (align : Align) :
    MachineM Unit :=
  withMem fun mem => do pure ((), ← mem.deallocate ptr kind size align)

/-- `self.mem.store(ptr, bytes, align, atomicity)`. -/
def memStore (ptr : TPtr) (bytes : List Byte) (align : Align) (atomicity : Atomicity) :
    MachineM Unit :=
  withMem fun mem => do pure ((), ← mem.store ptr bytes.toArray align atomicity)

/-- `self.mem.load(ptr, len, align, atomicity)`. -/
def memLoad (ptr : TPtr) (len : Size) (align : Align) (atomicity : Atomicity) :
    MachineM (List Byte) :=
  withMem fun mem => do
    let (bytes, mem) ← mem.load ptr len align atomicity
    pure (bytes.toList, mem)

/-- `self.mem.deinit(ptr, len, align)` (spec/lang/step/statements.md). -/
def memDeinit (ptr : TPtr) (len : Size) (align : Align) : MachineM Unit :=
  withMem fun mem => do pure ((), ← mem.deinit ptr len align)

/-! ## In-place memory updates (plan step 4.4)

The memory operations above are written as in the spec: `withMem` reads the machine, computes the
new memory and writes it back. While the new memory is computed, the old machine and the state
both still refer to the old memory, so the allocation array is not uniquely referenced and every
`Array.push`/`Array.set!` on it copies all of it: O(N) per memory write, O(N²) per run
(`docs/perf/RUNTIME.md`). The `…Fast` versions below run the same checks on the memory as it is
and only then take the memory out of the state, so that it is updated in place. Each is proved
equal to the spec-shaped definition, including the state left by a failing operation, and
registered with `@[csimp]`: compiled code uses the fast version, while proofs and the kernel see
the spec-shaped definition. No `@[implemented_by]` (CLAUDE.md rule 3). -/

set_option linter.unusedSimpArgs false in
section
/-! Apply equations for `MachineM` (plain functions on oracle and state). -/

theorem bind_apply {α β : Type} (x : MachineM α) (f : α → MachineM β) (o : Oracle) (s : Machine) :
    (x >>= f) o s = (match x o s with
      | (.ok a, s') => f a o s'
      | (.error e, s') => (.error e, s')) := by
  show (ExceptT.bind (x o) fun a => f a o) s = _
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, StateT.bind]
  rcases x o s with ⟨_ | _, _⟩ <;> rfl

theorem get_apply (o : Oracle) (s : Machine) : (get : MachineM Machine) o s = (.ok s, s) := rfl
theorem modify_apply (f : Machine → Machine) (o : Oracle) (s : Machine) :
    (modify f : MachineM PUnit) o s = (.ok ⟨⟩, f s) := rfl
theorem modifyGet_apply {α : Type} (f : Machine → α × Machine) (o : Oracle) (s : Machine) :
    (modifyGet f : MachineM α) o s = (.ok (f s).1, (f s).2) := rfl
theorem pure_apply {α : Type} (a : α) (o : Oracle) (s : Machine) :
    (pure a : MachineM α) o s = (.ok a, s) := rfl
theorem throwUB_apply {α : Type} (msg : String) (o : Oracle) (s : Machine) :
    (throwUB msg : MachineM α) o s = (.error (.term (.Ub msg)), s) := rfl

theorem read_apply (o : Oracle) (s : Machine) : (read : MachineM Oracle) o s = (.ok o, s) := rfl
theorem set_apply (s' : Machine) (o : Oracle) (s : Machine) :
    (set s' : MachineM PUnit) o s = (.ok ⟨⟩, s') := rfl

theorem pick_apply (d : IntDistribution) (hint : Int) (pred : Int → Bool) (o : Oracle) (s : Machine) :
    (MonadPick.pick d hint pred : MachineM Int) o s =
      (if (d.contains (o.pick s.choices d hint pred) && pred (o.pick s.choices d hint pred)) = true
       then (.ok (o.pick s.choices d hint pred), { s with choices := s.choices + 1 })
       else (.error (.noBehavior s!"oracle answer {o.pick s.choices d hint pred} is not a valid choice"),
             { s with choices := s.choices + 1 })) := by
  simp only [MonadPick.pick, MachineM.pick, bind_apply, read_apply, get_apply, set_apply]
  split <;> rfl

/-- `memAllocate` with the memory updated in place: the address is picked on the memory as it
is, then the memory is taken out of the state, so that `Array.push` does not copy the allocation
list. Equal to `memAllocate` (`memAllocate_eq_fast`). -/
def memAllocateFast (kind : AllocationKind) (size : Size) (align : Align) : MachineM TPtr := do
  let m ← get
  if !T.valid_size size then throwUB "asking for a too large allocation"
  let addr ← MonadPick.pick (BasicMemory.allocDistr T align) (BasicMemory.allocHint m.mem.memory align)
    (BasicMemory.allocPred T m.mem.memory size align)
  let mem ← modifyGet fun m => (m.mem, { m with mem := default })
  let allocation : Allocation :=
    { addr, align, kind, live := true, data := Array.replicate size .Uninit }
  let id : AllocId := ⟨mem.memory.allocations.arr.size⟩
  modify fun m => { m with
    mem := { mem with memory := { mem.memory with allocations := mem.memory.allocations.push allocation } } }
  pure { addr, provenance := some id }

theorem memAllocate_eq_fast : @memAllocate = @memAllocateFast := by
  funext kind size align o s
  simp only [memAllocate, memAllocateFast, ConcurrentMemory.allocate, BasicMemory.allocate,
    bind_apply, get_apply]
  by_cases hv : T.valid_size size = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false, bind_apply, pick_apply]
    generalize o.pick s.choices (BasicMemory.allocDistr T align) (s.mem.memory.allocHint align)
      (BasicMemory.allocPred T s.mem.memory size align) = x
    by_cases h : ((BasicMemory.allocDistr T align).contains x &&
        BasicMemory.allocPred T s.mem.memory size align x) = true
    · simp only [h, ite_true, pure_apply, modify_apply, modifyGet_apply, bind_apply]
    · simp only [h, Bool.false_eq_true, ite_false]
  · simp only [hv, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, bind_apply]
    rfl

/-- `withMem` as a plain function on oracle and state. -/
theorem withMem_apply {α : Type} (f : ConcurrentMemory → Result (α × ConcurrentMemory))
    (o : Oracle) (s : Machine) :
    withMem f o s = (match f s.mem with
      | .ok (a, mem) => (.ok a, { s with mem })
      | .error e => (.error e, s)) := by
  cases h : f s.mem with
  | error e => simp [withMem, h, bind, ReaderT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftResult, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ReaderT.run, ExceptT.run, throwThe, MonadExceptOf.throw,
      pure, StateT.pure, ReaderT.pure, ExceptT.pure, Functor.map, StateT.map] <;> rfl
  | ok p => obtain ⟨a, mem⟩ := p; simp [withMem, h, bind, ReaderT.bind, ExceptT.bind, ExceptT.mk,
      ExceptT.bindCont, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftResult, liftM,
      monadLift, MonadLift.monadLift, ExceptT.lift, ReaderT.run, ExceptT.run, set, StateT.set,
      MonadStateOf.set, pure, StateT.pure, ReaderT.pure, ExceptT.pure, Functor.map, StateT.map] <;> rfl

/-- `memStore` with the memory updated in place (see `memStore_eq_fast`). -/
def memStoreFast (ptr : TPtr) (bytes : List Byte) (align : Align) (atomicity : Atomicity) :
    MachineM Unit := fun _ s =>
  let bs := bytes.toArray
  let access : Access := { ty := .Store, atomicity, addr := ptr.addr, len := bs.size }
  if !Align.isAligned align ptr.addr then (.error (.term (.Ub "store to a misaligned pointer")), s) else
  match s.mem.memory.check_ptr ptr bs.size with
  | .error e => (.error e, s)
  | .ok none => (.ok (), { s with mem := { memory := s.mem.memory, accesses := s.mem.accesses ++ [access] } })
  | .ok (some (id, offset)) =>
    match s.mem.memory.allocations.arr[id.id]? with
    | none => (.error (.specPanic "invalid AllocId"), s)
    | some allocation =>
      -- Take the memory out of the state, so that its arrays are uniquely owned.
      let mem := s.mem
      let s := { s with mem := default }
      let data := (List.range bs.size).foldl (fun d i => d.set! (offset + i) bs[i]!) allocation.data
      let memory : BasicMemory :=
        { mem.memory with allocations := mem.memory.allocations.set id.id { allocation with data } }
      (.ok (), { s with mem := { memory, accesses := mem.accesses ++ [access] } })

theorem memStore_eq_fast : @memStore = @memStoreFast := by
  funext ptr bytes align atomicity o s
  rw [memStore, withMem_apply]
  simp only [memStoreFast]
  by_cases ha : Align.isAligned align ptr.addr = true
  · rcases hc : s.mem.memory.check_ptr ptr bytes.length with e | _ | ⟨id, offset⟩
    · simp [ConcurrentMemory.store, BasicMemory.store, ha, hc, bind, Except.bind, pure, Except.pure]
    · simp [ConcurrentMemory.store, BasicMemory.store, ha, hc, bind, Except.bind, pure, Except.pure]
    · rcases hl : s.mem.memory.allocations.arr[id.id]? with _ | allocation
      · simp [ConcurrentMemory.store, BasicMemory.store, ha, hc, hl, bind, Except.bind, pure,
          Except.pure, specPanic, throwThe, MonadExceptOf.throw]
      · simp [ConcurrentMemory.store, BasicMemory.store, ha, hc, hl, bind, Except.bind, pure,
          Except.pure]
  · simp [ConcurrentMemory.store, BasicMemory.store, ha, bind, Except.bind, throwUB, throwThe,
      MonadExceptOf.throw]


/-- `memDeinit` with the memory updated in place: a store of uninitialised bytes. -/
def memDeinitFast (ptr : TPtr) (len : Size) (align : Align) : MachineM Unit :=
  memStoreFast ptr (List.replicate len .Uninit) align .None

theorem memDeinit_eq_fast : @memDeinit = @memDeinitFast := by
  funext ptr len align
  rw [memDeinitFast, ← memStore_eq_fast]
  rfl

/-- `memDeallocate` with the memory updated in place: the checks of `BasicMemory.deallocate`
on the memory as it is, then the allocation is marked dead in place. -/
def memDeallocateFast (ptr : TPtr) (kind : AllocationKind) (size : Size) (align : Align) :
    MachineM Unit := fun _ s =>
  match ptr.provenance with
  | none => (.error (.term (.Ub "deallocating invalid pointer")), s)
  | some id =>
    match s.mem.memory.allocations.arr[id.id]? with
    | none => (.error (.specPanic "invalid AllocId"), s)
    | some allocation =>
      if !allocation.live then (.error (.term (.Ub "double-free")), s)
      else if ptr.addr != allocation.addr then
        (.error (.term (.Ub "deallocating with pointer not to the beginning of its allocation")), s)
      else if kind != allocation.kind then
        (.error (.term (.Ub s!"deallocating {allocation.kind.debug} memory with {kind.debug} deallocation operation")), s)
      else if size != allocation.size then
        (.error (.term (.Ub "deallocating with incorrect size information")), s)
      else if align != allocation.align then
        (.error (.term (.Ub "deallocating with incorrect alignment information")), s)
      else
        let mem := s.mem
        let s := { s with mem := default }
        (.ok (), { s with mem := { mem with memory := { mem.memory with
          allocations := mem.memory.allocations.set id.id { allocation with live := false } } } })

theorem memDeallocate_eq_fast : @memDeallocate = @memDeallocateFast := by
  funext ptr kind size align o s
  rw [memDeallocate, withMem_apply]
  simp only [memDeallocateFast]
  rcases hp : ptr.provenance with _ | id
  · simp [ConcurrentMemory.deallocate, BasicMemory.deallocate, hp, bind, Except.bind, throwUB,
      throwThe, MonadExceptOf.throw]
  · rcases hl : s.mem.memory.allocations.arr[id.id]? with _ | allocation
    · simp [ConcurrentMemory.deallocate, BasicMemory.deallocate, hp, hl, bind, Except.bind,
        specPanic, throwThe, MonadExceptOf.throw]
    · simp only [ConcurrentMemory.deallocate, BasicMemory.deallocate, hp, hl]
      by_cases h1 : allocation.live = true <;> by_cases h2 : (ptr.addr != allocation.addr) = true <;>
        by_cases h3 : (kind != allocation.kind) = true <;>
        by_cases h4 : (size != allocation.size) = true <;>
        by_cases h5 : (align != allocation.align) = true <;>
        simp [h1, h2, h3, h4, h5, bind, Except.bind, pure, Except.pure, throwUB, throwThe,
          MonadExceptOf.throw]


end

attribute [csimp] memStore_eq_fast memAllocate_eq_fast memDeinit_eq_fast memDeallocate_eq_fast

/-! ## Lookup helpers (spec/lang/machine.md) -/

/-- `Machine::fn_from_ptr`. -/
def fn_from_ptr (m : Machine) (ptr : Val) : Result Function := do
  match ptr with
  | .Ptr ⟨thin_ptr, metadata⟩ =>
    if metadata.isSome then throwUB "invalid pointer for function lookup"
    let some (func_name, _) := m.fn_ptrs.find? (fun (_, p) => p == thin_ptr)
      | throwUB "invalid pointer for function lookup"
    unwrapOr "function name not in program" (m.prog.functions.get? func_name)
  | _ => throwUB "trying to look up a function based on a non-pointer value"

/-- `Machine::vtable_from_ptr`. -/
def vtable_from_ptr (m : Machine) (ptr : TPtr) : Result VTable := do
  let some (vtable_name, _) := m.vtable_ptrs.find? (fun (_, p) => p == ptr)
    | throwUB "invalid pointer for vtable lookup"
  unwrapOr "vtable name not in program" (m.prog.vtables.get? vtable_name)

/-- `Machine::vtable_lookup`: "All vtable lookups must have well-defined pointers. If this
panics it is a spec bug." -/
def vtable_lookup (m : Machine) (ptr : TPtr) : Result VTable := do
  let some (name, _) := m.vtable_ptrs.find? (fun (_, p) => p == ptr)
    | specPanic "vtable_lookup: invalid vtable pointer"
  unwrapOr "vtable name not in program" (m.prog.vtables.get? name)

/-- `LayoutStrategy::compute_size_and_align` (spec/lang/types.md), with the machine's vtables. -/
def compute_size_and_align (m : Machine) : LayoutStrategy → Option (PointerMeta Prov) →
    Result (Size × Align)
  | .Sized size align, none => pure (size, align)
  | .Slice elem_size align, some (.ElementCount count) => pure (count.toNat * elem_size, align)
  | .TraitObject _, some (.VTablePointer vtable_ptr) => do
    let vtable ← m.vtable_lookup vtable_ptr
    pure (vtable.size, vtable.align)
  | .Tuple head tail, some md => do
    let (tail_size, tail_align) ← compute_size_and_align m tail (some md)
    pure (head.full_size_and_align tail_size tail_align)
  | _, _ => specPanic "pointer meta data does not match type"

/-- `Machine::compute_size`. -/
def compute_size (m : Machine) (layout : LayoutStrategy) (md : Option (PointerMeta Prov)) :
    Result Size := do
  pure (← m.compute_size_and_align layout md).1

/-- `Machine::compute_align`. -/
def compute_align (m : Machine) (layout : LayoutStrategy) (md : Option (PointerMeta Prov)) :
    Result Align := do
  pure (← m.compute_size_and_align layout md).2

end Machine

/-- `expect_size` on a type's layout. -/
def Ty.expectSize (ty : Ty) (msg : String) : Result Size :=
  unwrapOr s!"expect_size called on unsized type: {msg}" (ty.layout T).size?

/-- `expect_align` on a type's layout. -/
def Ty.expectAlign (ty : Ty) (msg : String) : Result Align :=
  unwrapOr s!"expect_align called on unsized type: {msg}" (ty.layout T).align?

end MiniRust
