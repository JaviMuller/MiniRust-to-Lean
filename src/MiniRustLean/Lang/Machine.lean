import MiniRustLean.Lang.Values
import MiniRustLean.Mem.Concurrent
import MiniRustLean.Mem.IntPtrCast

/-!
# MiniRust abstract machine: state, monad and helpers

Port of the first part of `upstream/minirust/spec/lang/machine.md` (the state and the helper
functions), generic in the memory model `M` (`[Memory M]`, `MiniRustLean.Mem.Memory`). `Machine::new` and `Machine::step` come after the
evaluation functions, in `MiniRustLean.Lang.Run`.

The interpreter monad `MachineM` is `ReaderT Oracle (ExceptT Outcome (StateM Machine))`:
the spec's `&mut self` methods returning `NdResult<T>` become `MachineM T`. The state survives
exceptions, so the final machine (e.g. its stdout) is available whatever the outcome.

Representation choices (see `docs/DEVIATIONS.md`):
* thread stacks and unwind-payload stacks are lists with the top element *first*;
* `stdout`/`stderr` (`DynWrite` in the spec) are the strings written so far;
* `choices` counts the `pick`s and `predict`s made so far (it indexes the oracle; not in the
  spec).
-/

namespace MiniRust
variable {M : Type} [Memory M]

/-- The provenance of the memory model in use (`M::Provenance`). -/
abbrev Prov (M : Type) [Memory M] := Memory.Provenance M

/-- `StackPopAction` (spec/lang/machine.md). -/
inductive StackPopAction (M : Type) [Memory M] where
  /-- This is the bottom of the stack, there is nothing left to do in this thread. -/
  | BottomOfStack
  /-- Go back to the caller. -/
  | BackToCaller (next_block : Option BbName) (unwind_block : Option BbName)
      (ret_val_ptr : ThinPointer (Prov M))
  deriving Repr, Inhabited

/-- `StackFrame` (spec/lang/machine.md). -/
structure StackFrame (M : Type) [Memory M] where
  /-- The function this stack frame belongs to. -/
  func : Function
  /-- For each live local, the location in memory where its value is stored. -/
  locals : Map LocalName (ThinPointer (Prov M))
  /-- What happens after the callee (this function) returns or resumes unwinding. -/
  stack_pop_action : StackPopAction M
  /-- The basic block of the next statement/terminator. -/
  next_block : BbName
  /-- The index of the next statement; the terminator if it equals the number of statements. -/
  next_stmt : Nat
  /-- The memory model is given the ability to track some extra per-frame data. -/
  extra : Memory.FrameExtra M
  deriving Repr, Inhabited

/-- `ThreadState` (spec/lang/machine.md). -/
inductive ThreadState where
  | Enabled
  | BlockedOnJoin (t : ThreadId)
  | BlockedOnLock (l : Nat)
  | Terminated
  deriving DecidableEq, Repr, Inhabited

/-- `Thread` (spec/lang/machine.md). `stack` and `unwind_payloads` have their top first. -/
structure Thread (M : Type) [Memory M] where
  stack : List (StackFrame M)
  state : ThreadState
  unwind_payloads : List (ThinPointer (Prov M))
  deriving Repr, Inhabited

/-- `LockState` (spec/lang/step/locks.md). -/
inductive LockState where
  | Unlocked
  | LockedBy (t : ThreadId)
  deriving DecidableEq, Repr, Inhabited

/-- `Machine` (spec/lang/machine.md). -/
structure Machine (M : Type) [Memory M] where
  /-- The program we are executing. -/
  prog : Program
  /-- The contents of memory. -/
  mem : ConcurrentMemory M
  /-- The state of the integer-pointer cast subsystem. -/
  intptrcast : IntPtrCast (Prov M)
  /-- The threads (in particular, their stacks). -/
  threads : List (Thread M)
  /-- The currently / most recently active thread. -/
  active_thread : ThreadId
  /-- Threads that have been synchronized by the previous step. -/
  synchronized_threads : List ThreadId
  /-- The locks. -/
  locks : List LockState
  /-- A pointer to each of the global allocations. -/
  global_ptrs : Map GlobalName (ThinPointer (Prov M))
  /-- A pointer for each function name. -/
  fn_ptrs : Map FnName (ThinPointer (Prov M))
  /-- A pointer for each vtable. -/
  vtable_ptrs : Map VTableName (ThinPointer (Prov M))
  /-- What the `PrintStdout` intrinsic wrote. -/
  stdout : String
  /-- What the `PrintStderr` intrinsic wrote. -/
  stderr : String
  /-- Number of non-deterministic choices made so far (indexes the oracle). Not in the spec. -/
  choices : Nat
  deriving Repr, Inhabited

/-- A machine for `prog` before `Machine::new` has run (no allocations, no threads), with the
memory model's parameters. -/
def Machine.empty (prog : Program) (params : Memory.Params M) : Machine M where
  prog
  mem := ConcurrentMemory.new params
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
abbrev MachineM (M : Type) [Memory M] := ReaderT Oracle (ExceptT Outcome (StateM (Machine M)))

/-- libspecr `pick`, answered by the oracle and checked against the spec's predicate. -/
def MachineM.pick (d : IntDistribution) (hint : Int) (pred : Int → Bool) : MachineM M Int := do
  let o ← read
  let m ← get
  let x := o.pick m.choices d hint pred
  set { m with choices := m.choices + 1 }
  if d.contains x && pred x then pure x
  else throwThe Outcome (.noBehavior s!"oracle answer {x} is not a valid choice")

instance : MonadPick (MachineM M) := ⟨MachineM.pick⟩

/-- libspecr `predict` over the candidates satisfying the spec's predicate, answered by the
oracle's `predict` with an index; an index out of range ends the run with `noBehavior`. -/
def MachineM.predict {α : Type} (candidates : List α) : MachineM M α := do
  let o ← read
  let m ← get
  let i := o.predict m.choices candidates.length
  set { m with choices := m.choices + 1 }
  let msg := s!"oracle prediction {i} is not one of the {candidates.length} candidates"
  match candidates[i]? with
  | some x => pure x
  | none => throwThe Outcome (.noBehavior msg)

instance : MonadPredict (MachineM M) := ⟨MachineM.predict⟩

/-- Spec values and places at the machine's provenance. -/
abbrev Val (M : Type) [Memory M] := Value (Prov M)
abbrev Plc (M : Type) [Memory M] := Place (Prov M)
abbrev Ptr (M : Type) [Memory M] := Pointer (Prov M)
abbrev TPtr (M : Type) [Memory M] := ThinPointer (Prov M)
abbrev Byte (M : Type) [Memory M] := AbstractByte (Prov M)

namespace Machine

/-! ## Thread and frame helpers (spec/lang/machine.md) -/

/-- `Machine::active_thread`. -/
def activeThread (m : Machine M) : Result (Thread M) :=
  match m.threads[m.active_thread]? with
  | some t => pure t
  | none => specPanic "active thread does not exist"

/-- `Thread::cur_frame`. -/
def _root_.MiniRust.Thread.curFrame (t : Thread M) : Result (StackFrame M) :=
  match t.stack with
  | f :: _ => pure f
  | [] => specPanic "`cur_frame` called on empty stack"

/-- `Machine::cur_frame`. -/
def curFrame (m : Machine M) : Result (StackFrame M) := do
  Thread.curFrame (← m.activeThread)

/-- Read the current frame. -/
def getCurFrame : MachineM M (StackFrame M) := do
  liftResult (curFrame (← get))

/-- `Machine::mutate_active_thread`. -/
def mutateActiveThread (f : (Thread M) → (Thread M)) : MachineM M Unit := do
  let m ← get
  let t ← liftResult m.activeThread
  set { m with threads := m.threads.set m.active_thread (f t) }

/-- Replace the current frame (the top of the active thread's stack). -/
def setCurFrame (frame : StackFrame M) : MachineM M Unit := do
  let m ← get
  let t ← liftResult m.activeThread
  match t.stack with
  | _ :: rest => set { m with threads := m.threads.set m.active_thread { t with stack := frame :: rest } }
  | [] => specPanic "`mutate_cur_frame` called on empty stack!"

/-- `Machine::try_mutate_cur_frame`: run `f` on the current frame (it may also change memory)
and write the new frame back. -/
def tryMutateCurFrame {α : Type} (f : (StackFrame M) → MachineM M (α × (StackFrame M))) : MachineM M α := do
  let frame ← getCurFrame
  let (a, frame) ← f frame
  setCurFrame frame
  pure a

/-- `Machine::mutate_cur_stack` for pushing a frame. -/
def pushFrame (frame : StackFrame M) : MachineM M Unit :=
  mutateActiveThread (fun t => { t with stack := frame :: t.stack })

/-- `Machine::mutate_cur_stack(|stack| stack.pop().unwrap())`. -/
def popFrame : MachineM M (StackFrame M) := do
  let m ← get
  let t ← liftResult m.activeThread
  match t.stack with
  | f :: rest =>
    set { m with threads := m.threads.set m.active_thread { t with stack := rest } }
    pure f
  | [] => specPanic "pop from an empty stack"

/-- `StackFrame::jump_to_block`. -/
def _root_.MiniRust.StackFrame.jumpToBlock (f : StackFrame M) (b : BbName) : StackFrame M :=
  { f with next_block := b, next_stmt := 0 }

/-! ## Memory access helpers

Each runs an operation of `self.mem` (`MemM`, which returns the memory also when it fails). The
memory is taken out of the machine while the operation runs, so that it is the only reference
and its arrays are updated in place, then put back, whatever the result. -/

/-- Run a memory operation on `self.mem`. -/
def withMem {α : Type} (f : MemM (ConcurrentMemory M) α) : MachineM M α := fun _ (s : Machine M) =>
  let mem := s.mem
  let s := { s with mem := default }
  let (r, mem) := f.run mem
  (r, { s with mem })

/-- `self.mem.allocate(kind, size, align)`. If the oracle's answer is invalid (`noBehavior`, not
a spec outcome), the machine is left without its memory: partial correctness accepts that
outcome whatever the machine (`docs/DEVIATIONS.md`). -/
def memAllocate (kind : AllocationKind) (size : Size) (align : Align) : MachineM M (TPtr M) := do
  let mem ← modifyGet fun (s : Machine M) => (s.mem, { s with mem := default })
  let (r, mem) ← (ConcurrentMemory.allocate kind size align : NdMemM _ (MachineM M) _).run.run mem
  modify fun s => { s with mem }
  liftResult r

/-- `self.mem.deallocate(ptr, kind, size, align)`. -/
def memDeallocate (ptr : TPtr M) (kind : AllocationKind) (size : Size) (align : Align) :
    MachineM M Unit :=
  withMem (ConcurrentMemory.deallocate ptr kind size align)

/-- `self.mem.store(ptr, bytes, align, atomicity)`. -/
def memStore (ptr : TPtr M) (bytes : List (Byte M)) (align : Align) (atomicity : Atomicity) :
    MachineM M Unit :=
  withMem (ConcurrentMemory.store ptr bytes.toArray align atomicity)

/-- `self.mem.load(ptr, len, align, atomicity)`. -/
def memLoad (ptr : TPtr M) (len : Size) (align : Align) (atomicity : Atomicity) :
    MachineM M (List (Byte M)) :=
  withMem do pure (← ConcurrentMemory.load ptr len align atomicity).toList

/-- `self.mem.deinit(ptr, len, align)` (spec/lang/step/statements.md). -/
def memDeinit (ptr : TPtr M) (len : Size) (align : Align) : MachineM M Unit :=
  withMem (ConcurrentMemory.deinit ptr len align)

/-- `self.mem.end_call(extra)` (spec/lang/step/terminators.md). -/
def memEndCall (extra : Memory.FrameExtra M) : MachineM M Unit :=
  withMem (ConcurrentMemory.end_call extra)

/-! ## Lookup helpers (spec/lang/machine.md) -/

/-- `Machine::fn_from_ptr`. -/
def fn_from_ptr (m : Machine M) (ptr : Val M) : Result Function := do
  match ptr with
  | .Ptr ⟨thin_ptr, metadata⟩ =>
    if metadata.isSome then throwUB "invalid pointer for function lookup"
    let some (func_name, _) := m.fn_ptrs.find? (fun (_, p) => p == thin_ptr)
      | throwUB "invalid pointer for function lookup"
    unwrapOr "function name not in program" (m.prog.functions.get? func_name)
  | _ => throwUB "trying to look up a function based on a non-pointer value"

/-- `Machine::vtable_from_ptr`. -/
def vtable_from_ptr (m : Machine M) (ptr : TPtr M) : Result VTable := do
  let some (vtable_name, _) := m.vtable_ptrs.find? (fun (_, p) => p == ptr)
    | throwUB "invalid pointer for vtable lookup"
  unwrapOr "vtable name not in program" (m.prog.vtables.get? vtable_name)

/-- `Machine::vtable_lookup`: "All vtable lookups must have well-defined pointers. If this
panics it is a spec bug." -/
def vtable_lookup (m : Machine M) (ptr : TPtr M) : Result VTable := do
  let some (name, _) := m.vtable_ptrs.find? (fun (_, p) => p == ptr)
    | specPanic "vtable_lookup: invalid vtable pointer"
  unwrapOr "vtable name not in program" (m.prog.vtables.get? name)

/-- `LayoutStrategy::compute_size_and_align` (spec/lang/types.md), with the machine's vtables. -/
def compute_size_and_align (m : Machine M) : LayoutStrategy → Option (PointerMeta (Prov M)) →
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
def compute_size (m : Machine M) (layout : LayoutStrategy) (md : Option (PointerMeta (Prov M))) :
    Result Size := do
  pure (← m.compute_size_and_align layout md).1

/-- `Machine::compute_align`. -/
def compute_align (m : Machine M) (layout : LayoutStrategy) (md : Option (PointerMeta (Prov M))) :
    Result Align := do
  pure (← m.compute_size_and_align layout md).2

/-- `self.mutate_cur_frame(|frame, mem| mem.retag_ptr(&mut frame.extra, ptr, ptr_type, fn_entry,
fn_implicit_writes, self.vtable_lookup()))` (spec/lang/step/statements.md, `retag_val`, and
spec/lang/step/expressions.md, `AddrOf`): let the memory model retag a pointer, with the current
frame's extra state. `fn_implicit_writes` is computed from the current frame. -/
def retagPtr (ptr : Ptr M) (ptr_type : PtrType) (fn_entry : Bool)
    (fn_implicit_writes : StackFrame M → Bool) : MachineM M (Ptr M) := do
  let lookup := (← get).vtable_lookup
  tryMutateCurFrame fun frame => do
    let (ptr, extra) ← withMem (ConcurrentMemory.retag_ptr frame.extra ptr ptr_type fn_entry
      (fn_implicit_writes frame) lookup)
    pure (ptr, { frame with extra })

end Machine

/-- `expect_size` on a type's layout. -/
def Ty.expectSize (ty : Ty) (msg : String) : Result Size :=
  unwrapOr s!"expect_size called on unsized type: {msg}" (ty.layout T).size?

/-- `expect_align` on a type's layout. -/
def Ty.expectAlign (ty : Ty) (msg : String) : Result Align :=
  unwrapOr s!"expect_align called on unsized type: {msg}" (ty.layout T).align?

end MiniRust
