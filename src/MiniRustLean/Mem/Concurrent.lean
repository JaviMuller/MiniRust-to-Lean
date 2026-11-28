import MiniRustLean.Mem.Basic

/-!
# MiniRust atomic memory

Port of `upstream/minirust/spec/mem/concurrent.md`, over the basic memory model.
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

/-- `ConcurrentMemory<M>` (spec/mem/concurrent.md), with `M = BasicMemory<x86_64>`. -/
structure ConcurrentMemory where
  memory : BasicMemory
  /-- List of all memory access done by the active thread in the current step. -/
  accesses : List Access
  deriving Repr, Inhabited

namespace ConcurrentMemory

/-- `ConcurrentMemory::new`. -/
def new : ConcurrentMemory := { memory := BasicMemory.new, accesses := [] }

/-- `ConcurrentMemory::allocate`. -/
def allocate {m : Type → Type} [Monad m] [MonadPick m] [MonadExceptOf Outcome m]
    (mem : ConcurrentMemory) (kind : AllocationKind) (size : Size) (align : Align) :
    m (ThinPointer BasicProvenance × ConcurrentMemory) := do
  let (p, memory) ← mem.memory.allocate T kind size align
  pure (p, { mem with memory })

/-- `ConcurrentMemory::deallocate`. -/
def deallocate (mem : ConcurrentMemory) (ptr : ThinPointer BasicProvenance)
    (kind : AllocationKind) (size : Size) (align : Align) : Result ConcurrentMemory := do
  let memory ← mem.memory.deallocate ptr kind size align
  pure { mem with memory }

/-- `ConcurrentMemory::store`. -/
def store (mem : ConcurrentMemory) (ptr : ThinPointer BasicProvenance)
    (bytes : Array (AbstractByte BasicProvenance)) (align : Align) (atomicity : Atomicity) :
    Result ConcurrentMemory := do
  let access : Access := { ty := .Store, atomicity, addr := ptr.addr, len := bytes.size }
  let memory ← mem.memory.store ptr bytes align
  pure { memory, accesses := mem.accesses ++ [access] }

/-- `ConcurrentMemory::load`. -/
def load (mem : ConcurrentMemory) (ptr : ThinPointer BasicProvenance) (len : Size)
    (align : Align) (atomicity : Atomicity) :
    Result (Array (AbstractByte BasicProvenance) × ConcurrentMemory) := do
  let access : Access := { ty := .Load, atomicity, addr := ptr.addr, len }
  let bytes ← mem.memory.load ptr len align
  pure (bytes, { mem with accesses := mem.accesses ++ [access] })

/-- `ConcurrentMemory::dereferenceable`. -/
def dereferenceable (mem : ConcurrentMemory) (ptr : ThinPointer BasicProvenance) (len : Size) :
    Result Unit :=
  mem.memory.dereferenceable ptr len

/-- `ConcurrentMemory::signed_dereferenceable`. -/
def signed_dereferenceable (mem : ConcurrentMemory) (ptr : ThinPointer BasicProvenance)
    (len : Int) : Result Unit :=
  mem.memory.signed_dereferenceable ptr len

/-- `ConcurrentMemory::leak_check`. -/
def leak_check (mem : ConcurrentMemory) : Result Unit :=
  mem.memory.leak_check

/-- `ConcurrentMemory::deinit` (spec/lang/step/statements.md). -/
def deinit (mem : ConcurrentMemory) (ptr : ThinPointer BasicProvenance) (len : Size)
    (align : Align) : Result ConcurrentMemory :=
  mem.store ptr (Array.replicate len .Uninit) align .None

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

/-- `ConcurrentMemory::check_data_races` (spec/mem/concurrent.md). -/
def check_data_races (mem : ConcurrentMemory) (current_thread : ThreadId)
    (prev : List ThreadId × List Access) : Result Unit :=
  let (prev_sync_threads, prev_accesses) := prev
  if prev_sync_threads.contains current_thread then pure ()
  else if mem.accesses.any (fun a => prev_accesses.any (fun p => a.races p)) then
    throwUB "Data race"
  else pure ()

/-- `ConcurrentMemory::reset_accesses` (spec/mem/concurrent.md). -/
def reset_accesses (mem : ConcurrentMemory) : List Access × ConcurrentMemory :=
  (mem.accesses, { mem with accesses := [] })

end ConcurrentMemory

end MiniRust
