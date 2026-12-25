import MiniRustCore.Equations.SimpSet
import MiniRustLean.Mem.TreeBorrows.Memory

/-!
# Symbolic execution with the Tree Borrows memory model

The Tree Borrows definitions (`MiniRustLean.Mem.TreeBorrows`) in the `minirust_unfold` simp set,
and the methods of its `Memory` instance one equation each, as for the basic model in
`MiniRustCore.Equations.Unfold` (unfolding the instance itself would put its whole record wherever
it appears). With these, `minirust_exec` runs a program on `interp TreeBorrowsMemory params`.
-/

namespace MiniRust

attribute [minirust_unfold]
  -- state machines (state_machine*.md)
  Protected.yes
  PermissionUnprot.local_read PermissionUnprot.local_write PermissionUnprot.foreign_read
  PermissionUnprot.foreign_write PermissionUnprot.transition PermissionUnprot.prevents_deallocation
  PermissionUnprot.init_access
  PermissionProt.local_read PermissionProt.local_write PermissionProt.foreign_read
  PermissionProt.foreign_write PermissionProt.transition PermissionProt.init_access
  PermissionProt.unprotect PermissionProt.prevents_deallocation
  Permission.transition Permission.unprotect Permission.prevents_deallocation
  Permission.matches_protector Permission.init_access
  -- the tree (tree.md)
  mutateAt List.split_first Node.transition Node.subPath Node.access Node.accessChildren
  Node.is_leaf Node.access_node Node.add_node Node.release_protector Node.releaseChildren
  Node.contains_strong_protector_preventing_deallocation Node.anyChildPreventsDeallocation
  -- reborrow settings (reborrow_settings.md)
  cells_to_freeze_mask UnsafeCellStrategy.freeze_mask ReborrowSettings.new
  -- the memory (memory.md)
  TreeBorrowsFrameExtra.new TreeBorrowsMemory.setAllocation
  TreeBorrowsMemory.getAllocation TreeBorrowsMemory.reborrow TreeBorrowsMemory.release_protector

/-- Array literals: evaluate `all` element by element (as `array_any_toArray`); used by the node
invariant check of `reborrow`. -/
@[minirust_unfold] theorem array_all_toArray {α : Type} (l : List α) (p : α → Bool) :
    l.toArray.all p = l.all p := by
  simp

-- General lemmas the Tree Borrows operations need on concrete permissions (a node's permissions
-- are built with `replicate`, `take`, `drop` and `set`), collected with `minirust.collectSimp`
-- from `frozenWrite_spec`.
attribute [minirust_simps]
  Array.toList_replicate Array.size_eq_zero_iff List.set_toArray List.length_replicate
  List.replicate_one List.take_replicate List.drop_replicate List.all_replicate List.all_append
  List.all_eq_false List.all_toArray' Bool.decide_or Bool.not_or Bool.ite_eq_false_distrib
  Bool.ite_eq_true_distrib Bool.ite_true_left Bool.not_ite_eq_true_eq_true Int.natCast_nonneg
  min_eq_zero zero_le OfNat.ofNat_ne_zero

/-- `onMem op`: `op` on the basic memory inside, whose final state is put back. -/
@[minirust_unfold] theorem TreeBorrowsMemory.run'_onMem {α : Type}
    (op : MemM (BasicMemory Path TreeBorrowsAllocationExtra) α) (s : TreeBorrowsMemory) :
    (TreeBorrowsMemory.onMem op).run' s = MachineM.mapK (op.run' s.mem) (fun mem => { s with mem }) :=
  rfl

/-- `onMemNd op` (`allocate`): `op` on the basic memory inside, whose final state is put back. -/
@[minirust_unfold] theorem TreeBorrowsMemory.run'_onMemNd {M : Type} [Memory M] {α : Type}
    (op : NdMemM (BasicMemory Path TreeBorrowsAllocationExtra) (MachineM M) α)
    (s : TreeBorrowsMemory) (o : Oracle) (m : Machine M) :
    NdMemM.run' (TreeBorrowsMemory.onMemNd op) s o m =
      MachineM.bindK (NdMemM.run' op s.mem o m)
        (fun r m' => (.ok (MachineM.mapK r (fun mem => { s with mem })), m')) := by
  simp only [NdMemM.run', TreeBorrowsMemory.onMemNd, ExceptT.run, StateT.run, MachineM.run'_bind]
  rfl

section
variable {m : Type → Type} [Monad m] [MonadPick m] (kind : AllocationKind) (size : Size)
  (align : Align) (ptr : ThinPointer TreeBorrowsProvenance) (mem : TreeBorrowsMemory)

@[minirust_unfold] theorem treeBorrowsMemory_new (params : TreeBorrowsParams) :
    Memory.new (M := TreeBorrowsMemory) params = { mem := BasicMemory.new, params } := rfl
@[minirust_unfold] theorem treeBorrowsMemory_allocate :
    (Memory.allocate (M := TreeBorrowsMemory) kind size align : NdMemM TreeBorrowsMemory m _) =
      TreeBorrowsMemory.onMemNd (BasicMemory.allocate kind size align ([] : Path)
        { root := { children := [], permissions := Array.replicate size (.Unprot .Unique),
                    «protected» := .No } }) := rfl
@[minirust_unfold] theorem treeBorrowsMemory_deallocate :
    Memory.deallocate (M := TreeBorrowsMemory) ptr kind size align =
      TreeBorrowsMemory.onMem (BasicMemory.deallocate ptr kind size align fun extra path => do
        let root ← extra.root.access (some path) .Write 0 size
        if root.contains_strong_protector_preventing_deallocation then
          throwUB "Tree Borrows: deallocating strongly protected allocation"
        pure { root }) := rfl
@[minirust_unfold] theorem treeBorrowsMemory_store
    (bytes : Array (AbstractByte TreeBorrowsProvenance)) :
    Memory.store (M := TreeBorrowsMemory) ptr bytes align =
      TreeBorrowsMemory.onMem (BasicMemory.store ptr bytes align fun extra path offset => do
        pure { root := ← extra.root.access (some path) .Write offset bytes.size }) := rfl
@[minirust_unfold] theorem treeBorrowsMemory_load :
    Memory.load (M := TreeBorrowsMemory) ptr size align =
      TreeBorrowsMemory.onMem (BasicMemory.load ptr size align fun extra path offset => do
        pure { root := ← extra.root.access (some path) .Read offset size }) := rfl
@[minirust_unfold] theorem treeBorrowsMemory_dereferenceable :
    Memory.dereferenceable mem ptr size = (do let _ ← mem.mem.check_ptr ptr size; pure ()) := rfl
@[minirust_unfold] theorem treeBorrowsMemory_retag_ptr (frame_extra : TreeBorrowsFrameExtra)
    (p : Pointer TreeBorrowsProvenance) (ty : PtrType) (fn_entry iw : Bool)
    (lookup : ThinPointer TreeBorrowsProvenance → Result VTable) :
    Memory.retag_ptr (M := TreeBorrowsMemory) frame_extra p ty fn_entry iw lookup = (do
      let params := (← get).params
      match ← MemM.ofResult (ReborrowSettings.new p ty fn_entry params iw lookup) with
      | some perms =>
        let (thin, frame_extra) ← TreeBorrowsMemory.reborrow p.thin_pointer perms frame_extra
        pure (thin.widen p.metadata, frame_extra)
      | none => pure (p, frame_extra)) := rfl
@[minirust_unfold] theorem treeBorrowsMemory_new_call :
    Memory.new_call (M := TreeBorrowsMemory) = TreeBorrowsFrameExtra.new := rfl
@[minirust_unfold] theorem treeBorrowsMemory_end_call (extra : TreeBorrowsFrameExtra) :
    Memory.end_call (M := TreeBorrowsMemory) extra = (do
      for provenance in extra.protectors do
        TreeBorrowsMemory.release_protector provenance) := rfl
@[minirust_unfold] theorem treeBorrowsMemory_leak_check :
    Memory.leak_check mem = mem.mem.leak_check := rfl

end

end MiniRust
