import MiniRustLean.Mem.Pointer

/-!
# MiniRust basic memory model

Port of `upstream/minirust/spec/mem/basic.md`, instantiated as in the spec's
`impl<T: Target> Memory for BasicMemory<T>`: `ProvExtra = ()` and `AllocExtra = ()`, so the
"extra" hooks are omitted and the provenance is just the `AllocId`.

Operations are pure functions returning `Result`; only `allocate` needs a monad (for `pick`).
-/

namespace MiniRust

/-- `AllocId` (spec/mem/basic.md). -/
structure AllocId where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `type Provenance = (AllocId, ())` (spec/mem/basic.md, with `ProvExtra = ()`). -/
abbrev BasicProvenance := AllocId

/-- `Allocation` (spec/mem/basic.md), with `AllocExtra = ()`. -/
structure Allocation where
  /-- The data stored in this allocation. -/
  data : Array (AbstractByte BasicProvenance)
  /-- The address where this allocation starts. -/
  addr : Address
  /-- The alignment that was requested for this allocation. -/
  align : Align
  /-- The kind of this allocation. -/
  kind : AllocationKind
  /-- Whether this allocation is still live. -/
  live : Bool
  deriving Repr, Inhabited

namespace Allocation

/-- `Allocation::size`. -/
def size (a : Allocation) : Size := a.data.size

/-- `Allocation::overlaps`. -/
def overlaps (a : Allocation) (other_addr : Address) (other_size : Size) : Bool :=
  let end_addr := a.addr + a.size
  let other_end_addr := other_addr + other_size
  if end_addr ≤ other_addr || other_end_addr ≤ a.addr then
    a.addr == other_addr
  else true

end Allocation

/-- `BasicMemory` (spec/mem/basic.md): the allocations, indexed by `AllocId`. -/
structure BasicMemory where
  allocations : Array Allocation
  deriving Repr, Inhabited

namespace BasicMemory

/-- `BasicMemory::new`. -/
def new : BasicMemory := { allocations := #[] }

/-- The distribution of `allocate`'s address `pick`. -/
def allocDistr (T : Target) (align : Align) : IntDistribution :=
  { start := 1, «end» := 2 ^ (Size.bits T.PTR_SIZE), divisor := align }

/-- The predicate of `allocate`'s address `pick`. -/
def allocPred (T : Target) (mem : BasicMemory) (size : Size) (align : Align) (addr : Address) :
    Bool :=
  -- Pick a strictly positive integer...
  if addr ≤ 0 then false
  -- ... that is suitably aligned...
  else if !Align.isAligned align addr then false
  -- ... such that addr+size is in-bounds of a `usize`...
  else if !Int.inBounds (addr + size) .Unsigned T.PTR_SIZE then false
  -- ... and it does not overlap with any existing live allocation.
  else if mem.allocations.any (fun a => a.live && a.overlaps addr size) then false
  else true

/-- A hint for the test oracle (no semantic meaning): the first suitably aligned address after
the most recent allocation (a bump allocator; with the test oracle, which follows the hint, that is
after every allocation made so far). Allocations keep a gap of 16 bytes so that no two
allocations are adjacent. -/
def allocHint (mem : BasicMemory) (align : Align) : Int :=
  -- The end of the most recent allocation (O(1)). With the test oracle every allocation is placed
  -- at the hint, so this is the highest address in use; for any other oracle the hint is only
  -- advice and does not affect the semantics (plan step 4.4; it used to be a fold over all
  -- allocations, O(N) per allocation).
  let top : Int := match mem.allocations.back? with
    | some a => a.addr + (a.size : Int)
    | none => 0
  let base : Nat := (top + 16).toNat
  (Size.alignTo base align : Int)

/-- `BasicMemory::allocate` (spec/mem/basic.md). -/
def allocate {m : Type → Type} [Monad m] [MonadPick m] [MonadExceptOf Outcome m]
    (T : Target) (mem : BasicMemory) (kind : AllocationKind) (size : Size) (align : Align) :
    m (ThinPointer BasicProvenance × BasicMemory) := do
  -- Reject too large allocations. Size must fit in `isize`.
  if !T.valid_size size then
    throwUB "asking for a too large allocation"
  -- Pick a base address (daemonic non-determinism).
  let addr ← MonadPick.pick (allocDistr T align) (allocHint mem align) (allocPred T mem size align)
  -- Compute allocation.
  let allocation : Allocation :=
    { addr, align, kind, live := true, data := Array.replicate size .Uninit }
  -- Insert it into list, and remember where.
  let id : AllocId := ⟨mem.allocations.size⟩
  let mem := { mem with allocations := mem.allocations.push allocation }
  pure ({ addr, provenance := some id }, mem)

/-- `BasicMemory::deallocate` (spec/mem/basic.md). -/
def deallocate (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (kind : AllocationKind)
    (size : Size) (align : Align) : Result BasicMemory := do
  let some id := ptr.provenance | throwUB "deallocating invalid pointer"
  -- This lookup will definitely work, since AllocId cannot be faked.
  let some allocation := mem.allocations[id.id]? | specPanic "invalid AllocId"
  -- Check a bunch of things.
  if !allocation.live then throwUB "double-free"
  if ptr.addr != allocation.addr then
    throwUB "deallocating with pointer not to the beginning of its allocation"
  if kind != allocation.kind then
    throwUB s!"deallocating {allocation.kind.debug} memory with {kind.debug} deallocation operation"
  if size != allocation.size then throwUB "deallocating with incorrect size information"
  if align != allocation.align then throwUB "deallocating with incorrect alignment information"
  -- Mark it as dead.
  pure { mem with allocations := mem.allocations.set! id.id { allocation with live := false } }

/-- `BasicMemory::check_ptr` (spec/mem/basic.md): for a non-zero-sized access, return the
allocation ID and the offset. -/
def check_ptr (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (len : Size) :
    Result (Option (AllocId × Offset)) := do
  -- For zero-sized accesses, there is nothing to check.
  if len = 0 then return none
  let some id := ptr.provenance | throwUB "dereferencing pointer without provenance"
  let some allocation := mem.allocations[id.id]? | specPanic "invalid AllocId"
  if !allocation.live then throwUB "dereferencing pointer to dead allocation"
  -- Compute relative offset, and ensure we are in-bounds.
  let offset_in_alloc := ptr.addr - allocation.addr
  if offset_in_alloc < 0 || offset_in_alloc + len > allocation.size then
    throwUB "dereferencing pointer outside the bounds of its allocation"
  pure (some (id, offset_in_alloc.toNat))

/-- `BasicMemory::store` (spec/mem/basic.md). -/
def store (mem : BasicMemory) (ptr : ThinPointer BasicProvenance)
    (bytes : Array (AbstractByte BasicProvenance)) (align : Align) : Result BasicMemory := do
  if !Align.isAligned align ptr.addr then throwUB "store to a misaligned pointer"
  let some (id, offset) ← check_ptr mem ptr bytes.size | return mem
  let some allocation := mem.allocations[id.id]? | specPanic "invalid AllocId"
  -- Slice into the contents, and put the new bytes there.
  let data := (List.range bytes.size).foldl (fun d i => d.set! (offset + i) bytes[i]!) allocation.data
  pure { mem with allocations := mem.allocations.set! id.id { allocation with data } }

/-- `BasicMemory::load` (spec/mem/basic.md). -/
def load (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (len : Size) (align : Align) :
    Result (Array (AbstractByte BasicProvenance)) := do
  if !Align.isAligned align ptr.addr then throwUB "load from a misaligned pointer"
  let some (id, offset) ← check_ptr mem ptr len | return #[]
  let some allocation := mem.allocations[id.id]? | specPanic "invalid AllocId"
  pure (allocation.data.extract offset (offset + len))

/-- `Memory::dereferenceable` for the basic memory model. -/
def dereferenceable (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (len : Size) :
    Result Unit := do
  let _ ← check_ptr mem ptr len
  pure ()

/-- `Memory::signed_dereferenceable` (default method, spec/mem/interface.md). -/
def signed_dereferenceable (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (len : Int) :
    Result Unit :=
  if len > 0 then
    mem.dereferenceable ptr len.toNat
  else
    -- Compute a pointer to the beginning of the range, and check `dereferenceable` from there.
    let begin_ptr := { ptr with addr := ptr.addr + len }
    mem.dereferenceable begin_ptr (-len).toNat

/-- `BasicMemory::leak_check` (spec/mem/basic.md). -/
def leak_check (mem : BasicMemory) : Result Unit :=
  if mem.allocations.any (fun a => a.live && a.kind == .Heap) then throwMemoryLeak
  else pure ()

end BasicMemory

end MiniRust
