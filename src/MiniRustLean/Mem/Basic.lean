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

/-! ## The allocation list, with the highest end address cached (plan step 4.4, B3)

The spec's allocation list is an array indexed by `AllocId`. `allocate`'s validity predicate
scans it for overlap, which makes long runs quadratic. `AllocList` keeps the array together with
the highest end address of its allocations, and a proof that the cached value equals the fold over
the array (`top_eq`): the cache is determined by the array, so every `AllocList` is
`AllocList.ofArray l.arr` (`AllocList.eq_ofArray`). Proofs only see `ofArray arr`; `push`/`set`
are *defined* through `ofArray` (recomputing the fold), and their O(1) versions are `@[csimp]`
replacements, as is the overlap check (`BasicMemory.allocPred_eq_fast`): an address above the
cached top overlaps nothing. -/

/-- The highest end address of the allocations (`0` if there is none). -/
def topOf (arr : Array Allocation) : Int :=
  arr.foldl (fun acc a => max acc (a.addr + (a.size : Int))) 0

theorem topOf_push (arr : Array Allocation) (a : Allocation) :
    topOf (arr.push a) = max (topOf arr) (a.addr + (a.size : Int)) := by
  simp [topOf]

theorem foldl_max_ge_init (l : List Allocation) (init : Int) :
    init ≤ l.foldl (fun acc a => max acc (a.addr + (a.size : Int))) init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => exact Int.le_trans (Int.le_max_left _ _) (ih _)

theorem le_foldl_max (l : List Allocation) (init : Int) (a : Allocation) (h : a ∈ l) :
    a.addr + (a.size : Int) ≤ l.foldl (fun acc a => max acc (a.addr + (a.size : Int))) init := by
  induction l generalizing init with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_trans (Int.le_max_right _ _) (foldl_max_ge_init _ _)
    · exact ih _ h

theorem le_topOf (arr : Array Allocation) (a : Allocation) (h : a ∈ arr) :
    a.addr + (a.size : Int) ≤ topOf arr := by
  rw [topOf, ← Array.foldl_toList]
  exact le_foldl_max _ _ _ (Array.mem_toList_iff.mpr h)

theorem foldl_max_set (l : List Allocation) (init : Int) (i : Nat) (old a : Allocation)
    (hi : l[i]? = some old) (he : a.addr + (a.size : Int) = old.addr + (old.size : Int)) :
    (l.set i a).foldl (fun acc a => max acc (a.addr + (a.size : Int))) init =
      l.foldl (fun acc a => max acc (a.addr + (a.size : Int))) init := by
  induction l generalizing i init with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hi; subst hi
      simp [List.set, he]
    | succ i =>
      simp at hi
      simp [List.set, ih _ _ hi]

theorem topOf_set (arr : Array Allocation) (i : Nat) (old a : Allocation)
    (hi : arr[i]? = some old) (he : a.addr + (a.size : Int) = old.addr + (old.size : Int)) :
    topOf (arr.set! i a) = topOf arr := by
  rw [topOf, topOf, ← Array.foldl_toList, ← Array.foldl_toList]
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  exact foldl_max_set _ _ _ old a (by simpa using hi) he


/-- The allocation list with its highest end address cached. -/
structure AllocList where
  arr : Array Allocation
  top : Int
  top_eq : top = topOf arr

namespace AllocList

/-- The list with the cache computed from the array (the normal form proofs see). -/
def ofArray (arr : Array Allocation) : AllocList := ⟨arr, topOf arr, rfl⟩

@[simp] theorem ofArray_arr (arr : Array Allocation) : (ofArray arr).arr = arr := rfl

/-- Every list is `ofArray` of its array: the cache carries no information of its own. -/
theorem eq_ofArray (l : AllocList) : l = ofArray l.arr := by
  cases l with | mk arr top h => subst h; rfl

instance : Inhabited AllocList := ⟨ofArray #[]⟩

instance : Repr AllocList := ⟨fun l n => reprPrec l.arr n⟩

/-- `Array.push` (spec). -/
def push (l : AllocList) (a : Allocation) : AllocList := ofArray (l.arr.push a)

/-- `push` with the cache updated in O(1). -/
def pushFast (l : AllocList) (a : Allocation) : AllocList :=
  ⟨l.arr.push a, max l.top (a.addr + (a.size : Int)), by rw [topOf_push, l.top_eq]⟩

@[csimp] theorem push_eq_fast : @push = @pushFast := by
  funext l a
  simp only [push, pushFast, ofArray]
  congr 1
  rw [topOf_push, l.top_eq]

/-- `Array.set!` (spec). -/
def set (l : AllocList) (i : Nat) (a : Allocation) : AllocList := ofArray (l.arr.set! i a)

/-- `set` with the cache kept when the replaced allocation has the same end address (every use:
`store` changes the data, `deallocate` the liveness), recomputed otherwise. -/
def setFast (l : AllocList) (i : Nat) (a : Allocation) : AllocList :=
  match h : l.arr[i]? with
  | some old =>
    if he : a.addr + (a.size : Int) = old.addr + (old.size : Int) then
      ⟨l.arr.set! i a, l.top, by rw [topOf_set _ _ _ _ h he, l.top_eq]⟩
    else ofArray (l.arr.set! i a)
  | none => ofArray (l.arr.set! i a)

@[csimp] theorem set_eq_fast : @set = @setFast := by
  funext l i a
  simp only [set, setFast]
  split
  · rename_i old h
    split
    · rename_i he
      simp only [ofArray]
      congr 1
      rw [topOf_set _ _ _ _ h he, l.top_eq]
    · rfl
  · rfl

end AllocList

/-- `BasicMemory` (spec/mem/basic.md): the allocations, indexed by `AllocId`. -/
structure BasicMemory where
  allocations : AllocList
  deriving Repr, Inhabited

namespace BasicMemory

/-- `BasicMemory::new`. -/
def new : BasicMemory := { allocations := AllocList.ofArray #[] }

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
  else if mem.allocations.arr.any (fun a => a.live && a.overlaps addr size) then false
  else true

/-- `allocPred` with the overlap scan skipped for an address above every allocation (O(1) for the
test oracle's fresh addresses). Equal to `allocPred` (`allocPred_eq_fast`, `@[csimp]`). -/
def allocPredFast (T : Target) (mem : BasicMemory) (size : Size) (align : Align) (addr : Address) :
    Bool :=
  if addr ≤ 0 then false
  else if !Align.isAligned align addr then false
  else if !Int.inBounds (addr + size) .Unsigned T.PTR_SIZE then false
  else if mem.allocations.top < addr then true
  else if mem.allocations.arr.any (fun a => a.live && a.overlaps addr size) then false
  else true

/-- No allocation overlaps an address above the highest end address. -/
theorem any_overlaps_above (l : AllocList) (addr : Address) (size : Size) (h : l.top < addr) :
    l.arr.any (fun a => a.live && a.overlaps addr size) = false := by
  rw [Array.any_eq_false]
  intro i hi
  have hmem : l.arr[i] ∈ l.arr := Array.getElem_mem hi
  generalize l.arr[i] = x at hmem ⊢
  have hle := le_topOf l.arr x hmem
  rw [← l.top_eq] at hle
  have hs : (0 : Int) ≤ (x.size : Int) := Int.natCast_nonneg _
  -- (Plain `Int` lemmas: `omega` does not use facts whose arithmetic is elaborated at the
  -- abbreviation `Address`.)
  have hlt : x.addr + (x.size : Int) < addr := Int.lt_of_le_of_lt hle h
  have h1 : x.addr + (x.size : Int) ≤ addr := Int.le_of_lt hlt
  have h2 : x.addr ≠ addr :=
    Int.ne_of_lt (Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right hs) hlt)
  simp [Allocation.overlaps, h1, h2]

@[csimp] theorem allocPred_eq_fast : @allocPred = @allocPredFast := by
  funext T mem size align addr
  simp only [allocPred, allocPredFast]
  by_cases h : mem.allocations.top < addr
  · simp only [h, ite_true, any_overlaps_above _ _ _ h, Bool.false_eq_true, ite_false]
  · simp only [h, ite_false]

/-- The splitmix64 finalizer of `n + 1`: a fixed pseudo-random 64-bit number for the `n`-th
allocation, for `allocHint` (not part of the spec). -/
def allocHintMix (n : Nat) : Nat :=
  -- `UInt64`: splitmix64 is arithmetic modulo 2^64, and `Nat` products would be big numbers.
  let x : UInt64 := (n + 1).toUInt64 * 0x9E3779B97F4A7C15
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  (x ^^^ (x >>> 31)).toNat

/-- A hint for the test oracle (no semantic meaning): an address after the most recent allocation
(a bump allocator; with the test oracle, which follows the hint, that is after every allocation
made so far), aligned to `align` and placed pseudo-randomly among the next `4096 / align`
multiples of `align`, so that its residue modulo 4096 is spread like a random address's. Allocations keep a gap of at least 16 bytes so that no two
allocations are adjacent.

Why pseudo-random: `minirun` picks a uniformly random address, so an allocation is aligned to
`2 * align` only half of the time. Programs whose behaviour depends on more alignment than they
ask for (Miri's `fail/unaligned_pointers` tests, which try 20 times "as this might work by
chance") then show UB almost surely; a bump allocator that always rounds up to `align` would
instead often be more aligned than asked, and one that always avoids `2 * align` would miss the
opposite case (`unaligned_ptr4`). Spreading the low bits like `minirun` does matches its almost-sure
result in both (`docs/DECISIONS.md`, 2026-12-02). -/
def allocHint (mem : BasicMemory) (align : Align) : Int :=
  -- The end of the most recent allocation (O(1)). With the test oracle every allocation is placed
  -- at the hint, so this is the highest address in use; for any other oracle the hint is only
  -- advice and does not affect the semantics (plan step 4.4; it used to be a fold over all
  -- allocations, O(N) per allocation).
  let top : Int := match mem.allocations.arr.back? with
    | some a => a.addr + (a.size : Int)
    | none => 0
  let base : Nat := Size.alignTo (top + 16).toNat align
  -- `4096 / align` multiples of `align` (none when `align > 4096`).
  let slots := 4096 / align
  let offset := if slots = 0 then 0 else allocHintMix mem.allocations.arr.size % slots
  ((base + align * offset : Nat) : Int)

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
  let id : AllocId := ⟨mem.allocations.arr.size⟩
  let mem := { mem with allocations := mem.allocations.push allocation }
  pure ({ addr, provenance := some id }, mem)

/-- `BasicMemory::deallocate` (spec/mem/basic.md). -/
def deallocate (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (kind : AllocationKind)
    (size : Size) (align : Align) : Result BasicMemory := do
  let some id := ptr.provenance | throwUB "deallocating invalid pointer"
  -- This lookup will definitely work, since AllocId cannot be faked.
  let some allocation := mem.allocations.arr[id.id]? | specPanic "invalid AllocId"
  -- Check a bunch of things.
  if !allocation.live then throwUB "double-free"
  if ptr.addr != allocation.addr then
    throwUB "deallocating with pointer not to the beginning of its allocation"
  if kind != allocation.kind then
    throwUB s!"deallocating {allocation.kind.debug} memory with {kind.debug} deallocation operation"
  if size != allocation.size then throwUB "deallocating with incorrect size information"
  if align != allocation.align then throwUB "deallocating with incorrect alignment information"
  -- Mark it as dead.
  pure { mem with allocations := mem.allocations.set id.id { allocation with live := false } }

/-- `BasicMemory::check_ptr` (spec/mem/basic.md): for a non-zero-sized access, return the
allocation ID and the offset. -/
def check_ptr (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (len : Size) :
    Result (Option (AllocId × Offset)) := do
  -- For zero-sized accesses, there is nothing to check.
  if len = 0 then return none
  let some id := ptr.provenance | throwUB "dereferencing pointer without provenance"
  let some allocation := mem.allocations.arr[id.id]? | specPanic "invalid AllocId"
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
  let some allocation := mem.allocations.arr[id.id]? | specPanic "invalid AllocId"
  -- Slice into the contents, and put the new bytes there.
  let data := (List.range bytes.size).foldl (fun d i => d.set! (offset + i) bytes[i]!) allocation.data
  pure { mem with allocations := mem.allocations.set id.id { allocation with data } }

/-- `BasicMemory::load` (spec/mem/basic.md). -/
def load (mem : BasicMemory) (ptr : ThinPointer BasicProvenance) (len : Size) (align : Align) :
    Result (Array (AbstractByte BasicProvenance)) := do
  if !Align.isAligned align ptr.addr then throwUB "load from a misaligned pointer"
  let some (id, offset) ← check_ptr mem ptr len | return #[]
  let some allocation := mem.allocations.arr[id.id]? | specPanic "invalid AllocId"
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
  if mem.allocations.arr.any (fun a => a.live && a.kind == .Heap) then throwMemoryLeak
  else pure ()

end BasicMemory

end MiniRust
