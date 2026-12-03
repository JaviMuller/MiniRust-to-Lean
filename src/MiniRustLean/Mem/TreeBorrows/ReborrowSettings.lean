import MiniRustLean.Mem.TreeBorrows.Tree
import MiniRustLean.Mem.Memory

/-!
# Tree Borrows: permission information for a reborrow

Port of `upstream/minirust/spec/mem/tree_borrows/reborrow_settings.md`, with
`TreeBorrowsParams` of `memory.md` (the settings depend on it). The spec's `vtable_lookup`
closure (`impl Fn(ThinPointer) -> VTable`) returns a `Result`, as in `Memory.retag_ptr`.
-/

namespace MiniRust

/-- `TreeBorrowsParams` (spec/mem/tree_borrows/memory.md): global parameters controlling Tree
Borrows behavior (`--minirust-tree-borrows-implicit-writes`). -/
structure TreeBorrowsParams where
  /-- Whether implicit writes are enabled or not. -/
  implicit_writes : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `ReborrowSettings` (spec/mem/tree_borrows/reborrow_settings.md): which permissions the new
tag gets where. -/
structure ReborrowSettings where
  /-- The permissions "inside" the data the reference points to (indexed relative to the
  reference). -/
  inside : List Permission
  /-- The permission for the "outside" part. -/
  outside : Permission
  /-- Whether and which protector to set. -/
  «protected» : Protected
  deriving Repr, Inhabited

/-- `cells_to_freeze_mask`: a list of cell locations as a "freeze mask", where each `Bool` says
whether the byte is frozen (outside all cells). The spec's `list![true; n]` with `n < 0` and its
final `assert!` panic. -/
def cells_to_freeze_mask (cells : List (Offset × Size)) (size : Size) : Result (List Bool) := do
  let padded_front := ((0 : Offset), (0 : Size)) :: cells
  let padded_back := cells ++ [(size, (0 : Size))]
  let mut mask : List Bool := []
  for (current, next) in padded_front.zip padded_back do
    -- The `current` bytes are inside an UnsafeCell, and hence not frozen.
    mask := mask ++ List.replicate current.2 false
    -- The bytes until `next` are frozen.
    let no_cell_size : Int := (next.1 : Int) - ((current.1 + current.2 : Nat) : Int)
    if no_cell_size < 0 then specPanic "invalid number of elements in List::from_elem"
    mask := mask ++ List.replicate no_cell_size.toNat true
  if mask.length != size then specPanic "assertion failed: mask.len() == size.bytes()"
  pure mask

/-- `UnsafeCellStrategy::freeze_mask`: the freeze mask of a pointee with this layout and pointer
metadata. -/
def UnsafeCellStrategy.freeze_mask {P : Type} (self : UnsafeCellStrategy) (layout : LayoutStrategy)
    (ptr_metadata : Option (PointerMeta P)) (vtable_lookup : ThinPointer P → Result VTable) :
    Result (List Bool) :=
  match self, layout, ptr_metadata with
  | .Sized cells, .Sized size _align, _ => cells_to_freeze_mask cells size
  | .Slice element_cells, .Slice size _align, some (.ElementCount count) => do
    let element_mask ← cells_to_freeze_mask element_cells size
    -- `for _ in Int::ZERO..count { mask.append(element_mask) }`
    pure (List.replicate count.toNat element_mask).flatten
  | .TraitObject, .TraitObject _trait_name, some (.VTablePointer ptr) => do
    let vtable ← vtable_lookup ptr
    cells_to_freeze_mask vtable.cells vtable.size
  | .Tuple head_cells tail_cells, .Tuple head tail, _ => do
    let mask ← cells_to_freeze_mask head_cells head.«end»
    pure (mask ++ (← tail_cells.freeze_mask tail ptr_metadata vtable_lookup))
  | _, _, _ => specPanic "Invalid LayoutStrategy and PointerMeta combination"

/-- `ReborrowSettings::new`: the permissions for retagging `ptr` at type `ptr_type`; `none` if
no retagging should happen. -/
def ReborrowSettings.new {P : Type} (ptr : Pointer P) (ptr_type : PtrType) (fn_entry : Bool)
    (params : TreeBorrowsParams) (fn_implicit_writes : Bool)
    (vtable_lookup : ThinPointer P → Result VTable) : Result (Option ReborrowSettings) := do
  -- `None` for `Raw`, `FnPtr` and `VTablePtr`, so `ptr_type` can only be `Ref` and `Box` below.
  let some pointee_info := ptr_type.safe_pointee | return none
  match ptr_type with
  | .Ref .Mutable pointee | .Box pointee =>
    -- Mutable reference / Box to pinning type: retagging is a NOP.
    if !pointee.unpin then return none
  | _ => pure ()
  -- We protect upon function entry; Boxes weakly, everything else strongly.
  let «protected» : Protected :=
    if fn_entry then
      match ptr_type with
      | .Box _ => .Weak
      | _ => .Strong
    else .No
  -- Implicit writes are performed for protected references, only if globally enabled and only
  -- if the function has not opted out (`#[rustc_no_writable]`).
  let implicit_writes_enabled := «protected».yes && params.implicit_writes && fn_implicit_writes
  -- The permission, given whether it is inside the pointee and whether it is frozen.
  let mk_perm (unprot : PermissionUnprot) (prot : PermissionProt) : Permission :=
    if «protected».yes then .Prot prot else .Unprot unprot
  let perm (inside frozen : Bool) : Result Permission :=
    match ptr_type with
    -- Shared references
    | .Ref .Immutable _ =>
      pure (if frozen then mk_perm .Frozen (.Frozen false) else mk_perm .Cell .Cell)
    -- Mutable references and Boxes (Boxes are treated the same as mutable references)
    | .Ref .Mutable _ | .Box _ =>
      if implicit_writes_enabled && inside then
        -- The implicit write only happens on the inside (`implicit_writes_enabled` implies
        -- `protected.yes()`).
        pure (.Prot .Unique)
      else
        -- Unprotected interior-mutable references and boxes start in `ReservedIm`; if they are
        -- protected the `Im` is ignored.
        pure (mk_perm (if frozen then .Reserved else .ReservedIm) (.Reserved false false))
    | .Raw _ | .Fn | .VTable _ =>
      specPanic "safe_pointee() returns None for Raw, FnPtr, and VTablePtr"
  let mask ← pointee_info.unsafe_cells.freeze_mask pointee_info.layout ptr.metadata vtable_lookup
  let inside ← mask.mapM (perm true)
  let outside ← perm false pointee_info.freeze
  pure (some { «protected», inside, outside })

end MiniRust
