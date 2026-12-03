import MiniRustLean.Mem.TreeBorrows.ReborrowSettings
import MiniRustLean.Mem.Basic

/-!
# Tree Borrows: the memory model

Port of `upstream/minirust/spec/mem/tree_borrows/memory.md`: the basic memory with a tree per
allocation as its extra state (`TreeBorrowsAllocationExtra`), the path to a node as each
pointer's provenance extra, and the protectors of each call as the frame's extra state.

As in the rest of the port, `&mut self` methods run in `MemM` and return the memory also when
they fail; where the spec mutates part of an allocation before it finds UB, the Lean code
returns the memory as it was before (unobservable: UB ends the execution, `docs/DEVIATIONS.md`).
-/

namespace MiniRust

/-- `TreeBorrowsAllocationExtra` (spec/mem/tree_borrows/memory.md): the tree of an allocation. -/
structure TreeBorrowsAllocationExtra where
  root : Node
  deriving Repr, Inhabited

/-- `type TreeBorrowsProvenance = (AllocId, Path);` (spec/mem/tree_borrows/memory.md). It is the
basic model's provenance with the path as its extra. -/
abbrev TreeBorrowsProvenance := BasicProvenance Path

/-- `TreeBorrowsMemory` (spec/mem/tree_borrows/memory.md). -/
structure TreeBorrowsMemory where
  params : TreeBorrowsParams
  mem : BasicMemory Path TreeBorrowsAllocationExtra
  deriving Repr, Inhabited

/-- `TreeBorrowsFrameExtra` (spec/mem/tree_borrows/memory.md): the nodes protected by this
call. -/
structure TreeBorrowsFrameExtra where
  protectors : List TreeBorrowsProvenance
  deriving Repr, Inhabited

/-- `TreeBorrowsFrameExtra::new`. -/
def TreeBorrowsFrameExtra.new : TreeBorrowsFrameExtra := { protectors := [] }

namespace TreeBorrowsMemory

/-- Run an operation of the underlying basic memory on `self.mem` (`self.mem.op(...)`). The
basic memory is taken out while the operation runs, so that it is updated in place. -/
def onMem {α : Type} (op : MemM (BasicMemory Path TreeBorrowsAllocationExtra) α) :
    MemM TreeBorrowsMemory α := fun (s : TreeBorrowsMemory) =>
  let mem := s.mem
  let s := { s with mem := default }
  let (r, mem) := op.run mem
  (r, { s with mem })

/-- Run a nondeterministic operation of the underlying basic memory (`allocate`) on `self.mem`,
like `onMem`. -/
def onMemNd {m : Type → Type} [Monad m] {α : Type}
    (op : NdMemM (BasicMemory Path TreeBorrowsAllocationExtra) m α) :
    NdMemM TreeBorrowsMemory m α := fun (s : TreeBorrowsMemory) => do
  let mem := s.mem
  let s := { s with mem := default }
  let (r, mem) ← op.run.run mem
  pure (r, { s with mem })

/-- Replace allocation `alloc_id` by `allocation` (the write-back of the spec's
`self.mem.allocations.mutate_at(alloc_id.0, …)`). -/
def setAllocation (alloc_id : AllocId) (allocation : Allocation Path TreeBorrowsAllocationExtra) :
    MemM TreeBorrowsMemory Unit :=
  modify fun s => { s with mem := { s.mem with allocations := s.mem.allocations.set alloc_id.id allocation } }

/-- Allocation `alloc_id` (`self.mem.allocations.mutate_at(alloc_id.0, …)` panics when there is
none). -/
def getAllocation (alloc_id : AllocId) :
    MemM TreeBorrowsMemory (Allocation Path TreeBorrowsAllocationExtra) := do
  let some allocation := (← get).mem.allocations.arr[alloc_id.id]?
    | specPanic "List::mutate_at: index out of range"
  pure allocation

/-- `TreeBorrowsMemory::reborrow`: create a new node for a pointer. Returns the new pointer and
the frame's extra state (with the new protector, if any). -/
def reborrow (ptr : ThinPointer TreeBorrowsProvenance) (settings : ReborrowSettings)
    (frame_extra : TreeBorrowsFrameExtra) :
    MemM TreeBorrowsMemory (ThinPointer TreeBorrowsProvenance × TreeBorrowsFrameExtra) := do
  let pointee_size : Size := settings.inside.length
  -- Make sure the pointer is dereferenceable. However, ignore the result of `check_ptr`: even
  -- if pointee_size is 0, we want to create a child pointer.
  let _ ← MemM.ofResult ((← get).mem.check_ptr ptr pointee_size)
  let some (alloc_id, parent_path) := ptr.provenance | do
    if pointee_size != 0 then specPanic "assertion failed: pointee_size.is_zero()"
    -- Pointers without provenance cannot access any memory, so giving them a new tag makes no
    -- sense.
    return (ptr, frame_extra)
  let allocation ← getAllocation alloc_id
  -- `permissions` covers the *entire allocation*, not just the part "inside" the pointer.
  let alloc_size := allocation.size
  let some offset := Size.fromBytes? (ptr.addr - allocation.addr)
    | specPanic "Offset::from_bytes(ptr.addr - allocation.addr).unwrap() failed"
  let mut permissions := Array.replicate alloc_size settings.outside
  if settings.inside.length > 0 then
    -- `permissions.write_subslice_at_index(offset.bytes(), settings.inside)`
    if offset + settings.inside.length > permissions.size then
      specPanic "`write_subslice_at_index`: trying to write out of range!"
    permissions := (permissions.toList.take offset ++ settings.inside ++
      permissions.toList.drop (offset + settings.inside.length)).toArray
  -- Create the new child node.
  let child_node : Node := { children := [], permissions, «protected» := settings.«protected» }
  -- Assert that the node's internal invariant is upheld.
  if !child_node.permissions.all (·.matches_protector child_node.«protected») then
    specPanic "assertion failed: child_node.permissions.all(|x| x.matches_protector(child_node.protected))"
  -- Add the new node to the tree.
  let (child_path, root) ← MemM.ofResult (allocation.extra.root.add_node parent_path child_node)
  -- Perform a read or write access on all bytes inside the pointee whose permission requires
  -- such an access.
  let mut root := root
  for (perm, idx) in settings.inside.zipIdx do
    if let some access := perm.init_access then
      root ← MemM.ofResult (root.access (some child_path) access (offset + idx) 1)
  setAllocation alloc_id { allocation with extra := { root } }
  -- Track the new protector.
  let frame_extra :=
    if settings.«protected».yes then
      { frame_extra with protectors := frame_extra.protectors ++ [(alloc_id, child_path)] }
    else frame_extra
  -- Create the child pointer and return it.
  pure ({ ptr with provenance := some (alloc_id, child_path) }, frame_extra)

/-- `TreeBorrowsMemory::release_protector`: remove the protector of the node `provenance`, and
perform the protector end accesses on all locations that have been accessed. -/
def release_protector (provenance : TreeBorrowsProvenance) : MemM TreeBorrowsMemory Unit := do
  let (alloc_id, path) := provenance
  let allocation ← getAllocation alloc_id
  let (protector_accesses, root) ← MemM.ofResult <| allocation.extra.root.access_node path
    fun node => do
      if !node.«protected».yes then specPanic "assertion failed: node.protected.yes()"
      -- Pairs of the unprotected permission and the protector end access, per location.
      let list_of_perms_and_accesses ← node.permissions.toList.mapM (·.unprotect)
      -- The unprotected permissions are stored back in the tree; the accesses are used below.
      pure (list_of_perms_and_accesses.map (·.2),
        { node with permissions := (list_of_perms_and_accesses.map (·.1)).toArray })
  if !allocation.live then
    -- The protected memory got deallocated already. This is fine, and expected for weak
    -- allocations. The permissions changed above are kept, as in the spec.
    setAllocation alloc_id { allocation with extra := { root } }
    return ()
  let root ← MemM.ofResult (root.release_protector (some path) protector_accesses)
  setAllocation alloc_id { allocation with extra := { root } }

end TreeBorrowsMemory

open TreeBorrowsMemory in
/-- `impl<T: Target> Memory for TreeBorrowsMemory<T>` (spec/mem/tree_borrows/memory.md). -/
instance treeBorrowsMemory : Memory TreeBorrowsMemory where
  Provenance := TreeBorrowsProvenance
  FrameExtra := TreeBorrowsFrameExtra
  Params := TreeBorrowsParams
  new params := { mem := BasicMemory.new, params }
  allocate kind size align :=
    -- The root node of the tree; initially every location is `Unique`.
    let root : Node :=
      { children := [], permissions := Array.replicate size (.Unprot .Unique), «protected» := .No }
    onMemNd (BasicMemory.allocate kind size align ([] : Path) { root })
  deallocate ptr kind size align :=
    onMem <| BasicMemory.deallocate ptr kind size align fun extra path => do
      -- Check that ptr has the permission to write the entire allocation.
      let root ← extra.root.access (some path) .Write 0 size
      -- Check that allocation is not strongly protected.
      if root.contains_strong_protector_preventing_deallocation then
        throwUB "Tree Borrows: deallocating strongly protected allocation"
      pure { root }
  load ptr len align :=
    onMem <| BasicMemory.load ptr len align fun extra path offset => do
      -- Check for aliasing violations.
      pure { root := ← extra.root.access (some path) .Read offset len }
  store ptr bytes align :=
    onMem <| BasicMemory.store ptr bytes align fun extra path offset => do
      -- Check for aliasing violations.
      pure { root := ← extra.root.access (some path) .Write offset bytes.size }
  dereferenceable self ptr len := do
    let _ ← self.mem.check_ptr ptr len
    pure ()
  retag_ptr frame_extra ptr ptr_type fn_entry fn_implicit_writes vtable_lookup := do
    let params := (← get).params
    match ← MemM.ofResult
        (ReborrowSettings.new ptr ptr_type fn_entry params fn_implicit_writes vtable_lookup) with
    | some perms =>
      let (thin, frame_extra) ← reborrow ptr.thin_pointer perms frame_extra
      pure (thin.widen ptr.metadata, frame_extra)
    | none => pure (ptr, frame_extra)
  new_call := TreeBorrowsFrameExtra.new
  end_call extra := do
    for provenance in extra.protectors do
      release_protector provenance
  leak_check self := self.mem.leak_check

end MiniRust
