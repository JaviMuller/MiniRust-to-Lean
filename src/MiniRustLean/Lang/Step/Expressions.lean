import MiniRustLean.Lang.Step.Operators

/-!
# Expressions

Port of `upstream/minirust/spec/lang/step/expressions.md`: evaluation of value expressions
(`eval_value`) and place expressions (`eval_place`).

`retag_ptr` of the basic memory model is the identity (`Memory::retag_ptr`'s default method,
spec/mem/interface.md), so `AddrOf` does not call into memory.
-/

namespace MiniRust
namespace Machine

/-- `Machine::eval_constant`. -/
def eval_constant (c : Constant) : MachineM Val := do
  let m ← get
  match c with
  | .Int i => pure (.Int i)
  | .Bool b => pure (.Bool b)
  | .GlobalPointer relocation => do
    let p ← unwrapOr "global does not exist" (m.global_ptrs.get? relocation.name)
    pure (.Ptr ((p.wrapping_offset T relocation.offset).widen none))
  | .FnPointer fn_name => do
    let p ← unwrapOr "function does not exist" (m.fn_ptrs.get? fn_name)
    pure (.Ptr (p.widen none))
  | .VTablePointer vtable_name => do
    let p ← unwrapOr "vtable does not exist" (m.vtable_ptrs.get? vtable_name)
    pure (.Ptr (p.widen none))
  | .PointerWithoutProvenance addr =>
    pure (.Ptr ({ addr, provenance := none : TPtr }.widen none))

/-- `Machine::place_load`. -/
def place_load (place : Plc) (ty : Ty) : MachineM Val := do
  if !place.aligned then throwUB "loading from a place based on a misaligned pointer"
  -- Alignment was already checked.
  typed_load place.ptr.thin_pointer ty 1 .None

/-- `ptr_offset_inbounds` on the current machine. -/
def ptrOffsetInbounds (ptr : TPtr) (offset : Int) : MachineM TPtr := do
  liftResult ((← get).ptr_offset_inbounds ptr offset)

mutual

/-- `Machine::eval_value` (spec/lang/step/expressions.md). -/
def eval_value : ValueExpr → MachineM (Val × Ty)
  | .Constant constant ty => do
    pure (← eval_constant constant, ty)
  | .Tuple exprs ty => do
    let vals ← exprs.mapM eval_value
    pure (.Tuple (vals.map (·.1)), ty)
  | .Union field expr union_ty => do
    let .Union fields _ size _ := union_ty | specPanic "ValueExpr::Union requires union type"
    let some (offset, expr_ty) := (if field < 0 then none else fields[field.toNat]?)
      | specPanic "ValueExpr::Union: invalid field"
    let data : List Byte := List.replicate size .Uninit
    let (val, _) ← eval_value expr
    let data := writeSubsliceAtIndex data offset (← liftResult (expr_ty.encode val))
    let some v ← liftResult (union_ty.decode data) | specPanic "union decode cannot fail"
    pure (v, union_ty)
  | .Variant discriminant data enum_ty => do
    pure (.Variant discriminant (← eval_value data).1, enum_ty)
  | .GetDiscriminant place => do
    -- Get the place of the enum and its information.
    let (place, ty) ← eval_place place
    let .Enum _ discriminant_ty discriminator _ _ := ty
      | specPanic "ValueExpr::GetDiscriminant requires enum type"
    if !place.aligned then
      throwUB "Getting the discriminant of a place based on a misaligned pointer."
    -- We are only interested in the bytes that the discriminator actually touches.
    let accessor (idx : Offset) (size : Size) : MachineM (List Byte) := do
      let ptr ← ptrOffsetInbounds place.ptr.thin_pointer idx
      -- We have ensured that the place is aligned, so no alignment requirement here.
      memLoad ptr size 1 .None
    let some discriminant ← decode_discriminant accessor discriminator
      | throwUB "ValueExpr::GetDiscriminant encountered invalid discriminant."
    pure (.Int discriminant, .Int discriminant_ty)
  | .Load source => do
    let (place, ty) ← eval_place source
    -- WF ensures all load expressions are sized.
    let v ← place_load place ty
    pure (v, ty)
  | .AddrOf target ptr_ty => do
    let (place, _ty) ← eval_place target
    -- Make sure the new pointer has a valid address.
    liftResult ((← get).check_value (.Ptr place.ptr) (.Ptr ptr_ty))
    -- Let the aliasing model know (identity for the basic memory model).
    pure (.Ptr place.ptr, .Ptr ptr_ty)
  | .UnOp operator operand => do
    let (v, ty) ← eval_value operand
    liftResult ((← get).eval_un_op operator v ty)
  | .BinOp operator left right => do
    let (l, l_ty) ← eval_value left
    let (r, r_ty) ← eval_value right
    liftResult ((← get).eval_bin_op operator l l_ty r r_ty)

/-- `Machine::eval_place` (spec/lang/step/expressions.md). Like a raw pointer, the result can
be misaligned or null. -/
def eval_place : PlaceExpr → MachineM (Plc × Ty)
  | .Local name => do
    let frame ← getCurFrame
    let ty ← unwrapOr "local does not exist" (frame.func.locals.get? name)
    let some ptr := frame.locals.get? name | throwUB "access to a dead local"
    pure ({ ptr := ptr.widen none, aligned := true }, ty)
  | .Deref operand ty => do
    let (v, vty) ← eval_value operand
    let .Ptr ptr := v | specPanic "dereferencing a non-pointer"
    let .Ptr ptr_type := vty | specPanic "dereferencing a non-pointer"
    let m ← get
    -- Make sure safe pointers are dereferenceable.
    if let some pointee := ptr_type.safe_pointee then
      let align ← liftResult (m.compute_align pointee.layout ptr.metadata)
      if !Align.isAligned align ptr.thin_pointer.addr then
        specPanic "safe pointer alignment was checked when the value got created"
      let size ← liftResult (m.compute_size pointee.layout ptr.metadata)
      liftResult (m.mem.dereferenceable ptr.thin_pointer size)
    -- Check whether this pointer is sufficiently aligned (don't error yet).
    let align ← liftResult (m.compute_align (ty.layout T) ptr.metadata)
    pure ({ ptr, aligned := Align.isAligned align ptr.thin_pointer.addr }, ty)
  | .Field root field => do
    let (root, ty) ← eval_place root
    let m ← get
    let (offset, field_ty) ← match ty with
      | .Tuple sized_fields sized_head_layout unsized_field =>
        if field ≥ 0 && field < sized_fields.length then
          pure sized_fields[field.toNat]!
        else if field == sized_fields.length then do
          let some tail_ty := unsized_field
            | specPanic "field projection to non-existing unsized tail"
          let tail_align ← liftResult (m.compute_align (tail_ty.layout T) root.ptr.metadata)
          pure (sized_head_layout.tail_offset tail_align, tail_ty)
        else specPanic "field projection to invalid field"
      | .Union fields _ _ _ =>
        unwrapOr "field projection to invalid field" (if field < 0 then none else fields[field.toNat]?)
      | _ => specPanic "field projection on non-projectable type"
    let size ← liftResult (m.compute_size (ty.layout T) root.ptr.metadata)
    if offset > size then specPanic "field offset outside of the type"
    let ptr ← ptrOffsetInbounds root.ptr.thin_pointer offset
    let ptr := if !(field_ty.layout T).is_sized then
        -- Unsized fields should retain the metadata.
        ptr.widen root.ptr.metadata
      else ptr.widen none
    pure ({ root with ptr }, field_ty)
  | .Index root index => do
    let (root, ty) ← eval_place root
    let (iv, _) ← eval_value index
    let .Int index := iv | specPanic "non-integer operand for array index"
    let (elem_ty, count) ← match ty with
      | .Array elem count => pure (elem, count)
      | .Slice elem => do
        let some (.ElementCount count) := root.ptr.metadata
          | specPanic "eval_place should always return a ptr which matches meta for the LayoutStrategy of ty"
        pure (elem, count)
      | _ => specPanic "index projection on non-indexable type"
    if index < 0 || index ≥ count then throwUB "access to out-of-bounds index"
    let elem_size ← liftResult (elem_ty.expectSize "WF ensures array & slice elements are sized")
    let offset := index * elem_size
    let m ← get
    let size ← liftResult (m.compute_size (ty.layout T) root.ptr.metadata)
    if offset > size then
      specPanic "sanity check: the indexed offset should not be outside what the type allows."
    let ptr ← ptrOffsetInbounds root.ptr.thin_pointer offset
    pure ({ root with ptr := ptr.widen none }, elem_ty)
  | .Downcast root discriminant => do
    let (root, ty) ← eval_place root
    -- Since all the enum data must have the same size with offset 0 (invariant).
    let var_ty ← match ty with
      | .Enum variants _ _ _ _ => do
        let v ← unwrapOr "enum downcast to invalid variant" (variants.lookup discriminant)
        pure v.ty
      | _ => specPanic "enum downcast on non-enum"
    pure (root, var_ty)

end

end Machine
end MiniRust
