import MiniRustLean.Mem.Memory

/-!
# MiniRust atomic memory

Port of `upstream/minirust/spec/mem/concurrent.md`: `ConcurrentMemory<M: Memory>`, a wrapper
around any memory model that records the accesses of the current step for data-race detection.
-/

namespace MiniRust

/-- `Atomicity` (spec/mem/concurrent.md). -/
inductive Atomicity where
  /-- A sequentially consistent atomic access. -/
  | Atomic
  /-- A non-atomic memory access. -/
  | None
  deriving DecidableEq, Repr, Inhabited

/-- `AccessType` (spec/mem/concurrent.md). -/
inductive AccessType where
  | Store
  | Load
  deriving DecidableEq, Repr, Inhabited

/-- `Access` (spec/mem/concurrent.md). -/
structure Access where
  ty : AccessType
  atomicity : Atomicity
  addr : Address
  len : Size
  deriving DecidableEq, Repr, Inhabited

/-- `type ThreadId = Int;` (spec/mem/concurrent.md); thread ids are list indices, so `Nat`. -/
abbrev ThreadId := Nat

/-- `ConcurrentMemory<M: Memory>` (spec/mem/concurrent.md). -/
structure ConcurrentMemory (M : Type) [Memory M] where
  memory : M
  /-- List of all memory access done by the active thread in the current step. -/
  accesses : List Access
  deriving Repr, Inhabited

namespace ConcurrentMemory
variable {M : Type} [Memory M]

/-- `ConcurrentMemory::new`. -/
def new (params : Memory.Params M) : ConcurrentMemory M :=
  { memory := Memory.new params, accesses := [] }

/-- Run an operation of the underlying memory on `self.memory` (`self.memory.op(...)`). The
memory is taken out of the wrapper while the operation runs, so that it is the only reference
and its arrays are updated in place. -/
def onMemory {α : Type} (op : MemM M α) : MemM (ConcurrentMemory M) α := fun (cm : ConcurrentMemory M) =>
  let memory := cm.memory
  let cm := { cm with memory := (default : M) }
  let (r, memory) := op.run memory
  (r, { cm with memory })

/-- `ConcurrentMemory::allocate`. -/
def allocate {m : Type → Type} [Monad m] [MonadPick m] (kind : AllocationKind) (size : Size)
    (align : Align) : NdMemM (ConcurrentMemory M) m (ThinPointer (Memory.Provenance M)) :=
  fun (cm : ConcurrentMemory M) => do
    let memory := cm.memory
    let cm := { cm with memory := (default : M) }
    let (r, memory) ← (Memory.allocate kind size align : NdMemM M m _).run.run memory
    pure (r, { cm with memory })

/-- `ConcurrentMemory::deallocate`. -/
def deallocate (ptr : ThinPointer (Memory.Provenance M)) (kind : AllocationKind) (size : Size)
    (align : Align) : MemM (ConcurrentMemory M) Unit :=
  onMemory (Memory.deallocate ptr kind size align)

/-- `ConcurrentMemory::store`: write some bytes to memory and check for data races. -/
def store (ptr : ThinPointer (Memory.Provenance M))
    (bytes : Array (AbstractByte (Memory.Provenance M))) (align : Align) (atomicity : Atomicity) :
    MemM (ConcurrentMemory M) Unit := do
  let access : Access := { ty := .Store, atomicity, addr := ptr.addr, len := bytes.size }
  modify fun cm => { cm with accesses := cm.accesses ++ [access] }
  onMemory (Memory.store ptr bytes align)

/-- `ConcurrentMemory::load`: read some bytes from memory and check for data races. -/
def load (ptr : ThinPointer (Memory.Provenance M)) (len : Size) (align : Align)
    (atomicity : Atomicity) : MemM (ConcurrentMemory M) (Array (AbstractByte (Memory.Provenance M))) := do
  let access : Access := { ty := .Load, atomicity, addr := ptr.addr, len }
  modify fun cm => { cm with accesses := cm.accesses ++ [access] }
  onMemory (Memory.load ptr len align)

/-- `ConcurrentMemory::dereferenceable`. -/
def dereferenceable (cm : ConcurrentMemory M) (ptr : ThinPointer (Memory.Provenance M))
    (len : Size) : Result Unit :=
  Memory.dereferenceable cm.memory ptr len

/-- `ConcurrentMemory::signed_dereferenceable`. -/
def signed_dereferenceable (cm : ConcurrentMemory M) (ptr : ThinPointer (Memory.Provenance M))
    (len : Int) : Result Unit :=
  Memory.signed_dereferenceable cm.memory ptr len

/-- `ConcurrentMemory::retag_ptr`: returns the retagged pointer and the frame's extra state. -/
def retag_ptr (frame_extra : Memory.FrameExtra M) (ptr : Pointer (Memory.Provenance M))
    (ptr_type : PtrType) (fn_entry fn_implicit_writes : Bool)
    (vtable_lookup : ThinPointer (Memory.Provenance M) → Result VTable) :
    MemM (ConcurrentMemory M) (Pointer (Memory.Provenance M) × Memory.FrameExtra M) :=
  onMemory (Memory.retag_ptr frame_extra ptr ptr_type fn_entry fn_implicit_writes vtable_lookup)

/-- `ConcurrentMemory::end_call`: memory model hook invoked at the end of each function call. -/
def end_call (extra : Memory.FrameExtra M) : MemM (ConcurrentMemory M) Unit :=
  onMemory (Memory.end_call extra)

/-- `ConcurrentMemory::leak_check`. -/
def leak_check (cm : ConcurrentMemory M) : Result Unit :=
  Memory.leak_check cm.memory

/-- `ConcurrentMemory::deinit` (spec/lang/step/statements.md). -/
def deinit (ptr : ThinPointer (Memory.Provenance M)) (len : Size) (align : Align) :
    MemM (ConcurrentMemory M) Unit :=
  store ptr (Array.replicate len .Uninit) align .None

end ConcurrentMemory

/-- `Access::races` (spec/mem/concurrent.md). -/
def Access.races (self other : Access) : Bool :=
  -- At least one access modifies the data.
  if self.ty == .Load && other.ty == .Load then false
  -- At least one access is non atomic.
  else if self.atomicity == .Atomic && other.atomicity == .Atomic then false
  else
    -- The accesses overlap.
    let end_addr := self.addr + self.len
    let other_end_addr := other.addr + other.len
    end_addr > other.addr && other_end_addr > self.addr

namespace ConcurrentMemory
variable {M : Type} [Memory M]

/-- `ConcurrentMemory::check_data_races` (spec/mem/concurrent.md). -/
def check_data_races (mem : ConcurrentMemory M) (current_thread : ThreadId)
    (prev : List ThreadId × List Access) : Result Unit :=
  let (prev_sync_threads, prev_accesses) := prev
  if prev_sync_threads.contains current_thread then pure ()
  else if mem.accesses.any (fun a => prev_accesses.any (fun p => a.races p)) then
    throwUB "Data race"
  else pure ()

/-- `ConcurrentMemory::reset_accesses` (spec/mem/concurrent.md). -/
def reset_accesses (mem : ConcurrentMemory M) : List Access × ConcurrentMemory M :=
  (mem.accesses, { mem with accesses := [] })

end ConcurrentMemory

end MiniRust
