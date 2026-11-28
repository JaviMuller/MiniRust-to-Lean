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
