import MiniRustLean.Lang.Step.Expressions

/-!
# Statements

Port of `upstream/minirust/spec/lang/step/statements.md`.
-/

namespace MiniRust
variable {M : Type} [Memory M]
namespace Machine

/-- `Machine::place_store`. -/
def place_store (place : Plc M) (val : Val M) (ty : Ty) : MachineM M Unit := do
  if !place.aligned then throwUB "storing to a place based on a misaligned pointer"
  -- Alignment was already checked.
  typed_store place.ptr.thin_pointer val ty 1 .None

/-- `Machine::retag_val`: find all pointers in this value, ensure they are valid, and retag
them. -/
def retag_val (val : Val M) (ty : Ty) (fn_entry : Bool) : MachineM M (Val M) :=
  match val, ty with
  -- no (identifiable) pointers
  | .Int _, _ | .Bool _, _ | .Union _, _ => pure val
  -- base case
  | .Ptr ptr, .Ptr ptr_type => do
    pure (.Ptr (← retagPtr ptr ptr_type fn_entry (·.func.implicit_writes)))
  -- recurse into tuples/arrays/enums
  | .Tuple vals, .Tuple sized_fields _ _ => do
    let vals ← (vals.zip sized_fields.attach).mapM fun (v, ⟨(_, fty), _⟩) => retag_val v fty fn_entry
    pure (.Tuple vals)
  | .Tuple vals, .Array elem _ => do
    pure (.Tuple (← vals.mapM fun v => retag_val v elem fn_entry))
  | .Variant discriminant data, .Enum variants _ _ _ _ =>
    match findVariant variants discriminant with
    | some ⟨.mk vty _, _⟩ => do pure (.Variant discriminant (← retag_val data vty fn_entry))
    | none => specPanic "this value does not have that type"
  | _, _ => specPanic "this value does not have that type"
termination_by sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_field_lt (by assumption); omega)
    | (have := sizeOf_variant_ty_lt (by assumption); omega)

/-- `StackFrame::storage_dead`. -/
def storage_dead (frame : StackFrame M) (local_ : LocalName) : MachineM M (StackFrame M) := do
  let ty ← unwrapOr "local does not exist" (frame.func.locals.get? local_)
  let pointee_size ← liftResult (ty.expectSize "WF ensures all locals are sized")
  let pointee_align ← liftResult (ty.expectAlign "WF ensures all locals are sized")
  match frame.locals.get? local_ with
  | some ptr => do
    let frame := { frame with locals := frame.locals.remove local_ }
    memDeallocate ptr .Stack pointee_size pointee_align
    pure frame
  | none => pure frame

/-- `StackFrame::storage_live`. -/
def storage_live (frame : StackFrame M) (local_ : LocalName) : MachineM M (StackFrame M) := do
  -- First remove the old storage, if any.
  let frame ← storage_dead frame local_
  -- Then allocate the new storage.
  let ty ← unwrapOr "local does not exist" (frame.func.locals.get? local_)
  let pointee_size ← liftResult (ty.expectSize "WF ensures all locals are sized")
  let pointee_align ← liftResult (ty.expectAlign "WF ensures all locals are sized")
  let ptr ← memAllocate .Stack pointee_size pointee_align
  pure { frame with locals := frame.locals.insert local_ ptr }

/-- `Machine::eval_statement` (spec/lang/step/statements.md). -/
def eval_statement : Statement → MachineM M Unit
  | .Assign destination source => do
    let (place, ty) ← eval_place destination
    let (val, _) ← eval_value source
    place_store place val ty
  | .PlaceMention place => do
    let _ ← eval_place place
    pure ()
  | .SetDiscriminant destination value => do
    let (place, ty) ← eval_place destination
    let .Enum variants _ _ _ _ := ty
      | specPanic "setting the discriminant type of a non-enum contradicts well-formedness"
    if !place.aligned then
      throwUB "setting the discriminant of a place based on a misaligned pointer"
    let some variant := variants.lookup value
      | specPanic s!"setting an invalid discriminant ({value})"
    -- Write the tag directly into memory.
    let accessor (offset : Offset) (bytes : List (Byte M)) : MachineM M Unit := do
      let ptr ← ptrOffsetInbounds place.ptr.thin_pointer offset
      -- We have ensured that the place is aligned, so no alignment requirement here.
      memStore ptr bytes 1 .None
    encode_discriminant accessor variant.tagger
  | .Validate place fn_entry => do
    let (place, ty) ← eval_place place
    let val ← place_load place ty
    let val ← retag_val val ty fn_entry
    place_store place val ty
  | .Deinit place => do
    let (p, ty) ← eval_place place
    if !p.aligned then throwUB "de-initializing a place based on a misaligned pointer"
    -- Alignment was already checked.
    let size ← liftResult (ty.expectSize "WF ensures deinits are sized")
    memDeinit p.ptr.thin_pointer size 1
  | .StorageLive local_ =>
    tryMutateCurFrame fun frame => do pure ((), ← storage_live frame local_)
  | .StorageDead local_ =>
    tryMutateCurFrame fun frame => do pure ((), ← storage_dead frame local_)

end Machine
end MiniRust
