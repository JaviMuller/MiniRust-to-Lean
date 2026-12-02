import MiniRustLean.Lang.Syntax

/-!
# MiniRust well-formedness requirements

Port of `upstream/minirust/spec/lang/well-formed.md`: the `check_wf` functions, which reject
ill-formed programs with `TerminationInfo::IllFormed` (`throw_ill_formed!`) before they run.
`Machine.init` calls `Program.check_wf` first, like `Machine::new`.

Recursion through the nested types (`Ty` inside lists of fields and variants, `ValueExpr` inside
lists of expressions, `Discriminator` inside its children) is structural, through mutually
defined helpers that compute the check of every element of a list (`…Wfs`). The spec checks the
elements in a loop that interleaves each element's check with other checks and stops at the first
error; the port computes the elements' results first (the checks are pure) and then goes through
them in the spec's order, so it reports the same first error. Structural recursion keeps
`check_wf` reducible by `rfl`/`decide` on a concrete program (the example proofs need that in
`Machine.init`).

Map iteration follows the order of the JSON, as everywhere in the port (`docs/DEVIATIONS.md`);
it only matters for which error is reported when a program has several.
-/

namespace MiniRust

/-- `ensure_wf` (spec/lang/well-formed.md). -/
def ensureWf (b : Bool) (msg : String) : Result Unit :=
  if b then pure () else throwIllFormed msg

/-- Whether `n` is `2 ^ k` for some `k < fuel`, by halving. -/
def isPowerOfTwoAux : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, n => n == 1 || (n % 2 == 0 && isPowerOfTwoAux fuel (n / 2))

/-- `u64::is_power_of_two` on a byte count (sizes are at most `2 ^ 64` bytes; larger ones fail
`valid_size` anyway, but up to `2 ^ 127` this gives the spec's answer). Structural, so that it
reduces by `rfl`, unlike `n &&& (n - 1) == 0` (`Nat.land` is well-founded recursion). -/
def isPowerOfTwo (n : Nat) : Bool := isPowerOfTwoAux 128 n

/-- Insert into a list sorted by offset, after the elements with the same offset. -/
def insertByOffset {α : Type} (x : Offset × α) : List (Offset × α) → List (Offset × α)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertByOffset x ys

/-- `sort_by_key(|(offset, _)| offset)`: a stable sort by offset (insertion sort; structural,
unlike `List.mergeSort`, so that it reduces by `rfl`). -/
def sortByOffset {α : Type} (l : List (Offset × α)) : List (Offset × α) :=
  l.foldl (fun acc x => insertByOffset x acc) []

/-! ## Well-formed layouts and types -/

/-- `IntType::check_wf` (spec/lang/well-formed.md). -/
def IntType.check_wf (self : IntType) : Result Unit :=
  -- In particular, this checks that the size is at least one byte.
  ensureWf (isPowerOfTwo self.size) "IntType: size is not power of two"

/-- `TupleHeadLayout::check_wf` (spec/lang/well-formed.md). -/
def TupleHeadLayout.check_wf (self : TupleHeadLayout) : Result Unit := do
  ensureWf (T.valid_size self.end) "TupleHeadLayout: end not valid"
  if let some packed := self.packed_align then
    ensureWf (self.align ≤ packed) "TupleHeadLayout: align bigger than packed attribute"

/-- `LayoutStrategy::check_wf` (spec/lang/well-formed.md). Does *not* require that size is a
multiple of align. -/
def LayoutStrategy.check_wf (prog : Program) : LayoutStrategy → Result Unit
  | .Sized size _ => ensureWf (T.valid_size size) "LayoutStrategy: size not valid"
  | .Slice size _ => ensureWf (T.valid_size size) "LayoutStrategy: element size not valid"
  | .TraitObject trait_name =>
    ensureWf (prog.traits.contains trait_name) "LayoutStrategy: trait name doesn't exist"
  | .Tuple head tail => do
    head.check_wf
    LayoutStrategy.check_wf prog tail
    ensureWf (!tail.is_sized) "LayoutStrategy: tuple with sized tail"

/-- `LayoutStrategy::check_aligned` (spec/lang/well-formed.md). -/
def LayoutStrategy.check_aligned : LayoutStrategy → Result Unit
  | .Sized size align =>
    ensureWf (size % align == 0) "check_aligned: size not a multiple of alignment"
  | .Slice size align =>
    ensureWf (size % align == 0) "check_aligned: element size not a multiple of alignment"
  -- WF for vtables ensures the size is aligned.
  | .TraitObject .. => pure ()
  -- The size and align computation aligns the size of the full tuple.
  | .Tuple _ tail => LayoutStrategy.check_aligned tail

/-- `UnsafeCellStrategy::check_cells` (spec/lang/well-formed.md). -/
def UnsafeCellStrategy.check_cells (cells : List (Offset × Size)) (size : Size) : Result Unit := do
  let last_end ← cells.foldlM (init := (0 : Size)) fun last_end (start, size) => do
    ensureWf (start ≥ last_end) "LayoutStrategy: invalid cells"
    pure (start + size)
  ensureWf (last_end ≤ size) "LayoutStrategy: invalid cells"

/-- `UnsafeCellStrategy::check_wf` (spec/lang/well-formed.md). -/
def UnsafeCellStrategy.check_wf : UnsafeCellStrategy → LayoutStrategy → Result Unit
  | .Sized cells, .Sized size _ => UnsafeCellStrategy.check_cells cells size
  | .Slice element_cells, .Slice size _ => UnsafeCellStrategy.check_cells element_cells size
  | .TraitObject, .TraitObject .. => pure ()
  | .Tuple head_cells tail_cells, .Tuple head tail => do
    UnsafeCellStrategy.check_cells head_cells head.end
    UnsafeCellStrategy.check_wf tail_cells tail
  | _, _ => ensureWf false "UnsafeCellStrategy and LayoutStrategy variants do not match"

/-- `PointeeInfo::check_wf` (spec/lang/well-formed.md). -/
def PointeeInfo.check_wf (self : PointeeInfo) (prog : Program) : Result Unit := do
  -- We do *not* require that size is a multiple of align!
  self.layout.check_wf prog
  self.unsafe_cells.check_wf self.layout

/-- `PtrType::check_wf` (spec/lang/well-formed.md). -/
def PtrType.check_wf (self : PtrType) (prog : Program) : Result Unit :=
  match self with
  | .Ref _ pointee | .Box pointee => pointee.check_wf prog
  | .Raw .. | .Fn => pure ()
  | .VTable trait_name =>
    ensureWf (prog.traits.contains trait_name) "PtrType::VTable: trait name doesn't exist"

/-- The "for each child, in order" part of `Discriminator::check_wf`: the overlap test against
all `children` (`others`) and the child's own check `r`. -/
def Discriminator.checkChildren (value_type : IntType) (others : List ((Int × Int) × Discriminator))
    (children : List (Nat × (Int × Int) × Result Unit)) : Result Unit :=
  children.forM fun (idx, (start, «end»), r) => do
    ensureWf (value_type.can_represent start) "Discriminator: invalid branch start bound"
    -- Since the end is exclusive we only need to represent the number before the end.
    ensureWf (value_type.can_represent («end» - 1)) "Discriminator: invalid branch end bound"
    ensureWf (start < «end») "Discriminator: invalid bound values"
    -- Ensure that the ranges don't overlap.
    ensureWf ((others.map (·.1)).zipIdx.all fun ((other_start, other_end), other_idx) =>
        other_end ≤ start || other_start ≥ «end» || idx == other_idx)
      "Discriminator: branch ranges overlap"
    r

mutual
/-- `Discriminator::check_wf` (spec/lang/well-formed.md). -/
def Discriminator.check_wf (size : Size) (variants : List (Int × Variant)) :
    Discriminator → Result Unit
  | .Known discriminant =>
    ensureWf (variants.lookup discriminant).isSome "Discriminator: invalid discriminant"
  | .Invalid => pure ()
  | .Branch offset value_type fallback children => do
    -- Ensure that the value we branch on is stored in bounds and that all children all valid.
    value_type.check_wf
    ensureWf (offset + value_type.size ≤ size) "Discriminator: branch offset exceeds size"
    Discriminator.check_wf size variants fallback
    Discriminator.checkChildren value_type children
      ((Discriminator.childrenWfs size variants children).zipIdx.map fun ((k, r), i) => (i, k, r))

/-- The check of every child, in order. -/
def Discriminator.childrenWfs (size : Size) (variants : List (Int × Variant)) :
    List ((Int × Int) × Discriminator) → List ((Int × Int) × Result Unit)
  | [] => []
  | (k, d) :: rest =>
    (k, Discriminator.check_wf size variants d) :: Discriminator.childrenWfs size variants rest
end

/-- The end of `Type::check_wf`: now that we know the type is well-formed, we are allowed to call
the layout function to check that the layout is valid and its size aligned. -/
def Ty.checkLayout (prog : Program) (ty : Ty) : Result Unit := do
  let layout := ty.layout T
  layout.check_wf prog
  layout.check_aligned
  -- ensure consistent definitions.
  unless layout.meta_kind == ty.meta_kind do
    specPanic "Type::meta_kind() must match the Type::layout()'s kind"

/-- The checks of `Type::Tuple` after its fields' own checks `fields` (with their results): the
loop over the fields in the order of their offsets, then the unsized field (`unsized` is its type
and its check) and the head layout. -/
def Ty.checkTuple (fields : List (Offset × Ty × Result Unit)) (unsized : Option (Ty × Result Unit))
    (sized_head_layout : TupleHeadLayout) : Result Unit := do
  -- The fields must not overlap.
  -- We check fields in the order of their (absolute) offsets (`sort_by_key`: a stable sort).
  let sorted := sortByOffset fields
  let last_end ← sorted.foldlM (init := (0 : Size)) fun last_end (offset, ty, r) => do
    -- Recursively check the field type.
    r
    -- Ensure it fits after the one we previously checked.
    ensureWf (offset ≥ last_end) "Type::Tuple: overlapping fields"
    ensureWf (ty.layout T).is_sized "Type::Tuple: unsized field type in head"
    pure (offset + ((ty.layout T).size?.getD 0))
  -- The unsized field must actually be unsized.
  if let some (unsized_field, r) := unsized then
    r
    ensureWf (!(unsized_field.layout T).is_sized) "Type::Tuple: sized unsized field type"
  -- And they must all fit into the size.
  -- The size is in turn checked to be valid for `M`, and hence all offsets are valid, too.
  sized_head_layout.check_wf
  ensureWf (sized_head_layout.end ≥ last_end)
    "Type::Tuple: size of fields is bigger than the end of the sized head"
  if sized_head_layout.packed_align.isSome then
    -- If the tuple is sized, the packed attribute is already embedded in the offsets and total align.
    ensureWf unsized.isSome "Type::Tuple: meaningless packed align for sized tuple"

/-- The checks of `Type::Union`, after its fields' own checks. -/
def Ty.checkUnion (fields : List (Offset × Ty × Result Unit)) (chunks : List (Offset × Size))
    (size : Size) : Result Unit := do
  -- The fields may overlap, but they must all fit the size.
  fields.forM fun (offset, ty, r) => do
    r
    ensureWf (ty.layout T).is_sized "Type::Union: unsized field type"
    ensureWf (size ≥ offset + ((ty.layout T).size?.getD 0))
      "Type::Union: field size does not fit union"
  -- The chunks must be sorted in their offsets and disjoint.
  let last_end ← chunks.foldlM (init := (0 : Size)) fun last_end (offset, size) => do
    ensureWf (offset ≥ last_end) "Type::Union: chunks are not stored in ascending order"
    pure (offset + size)
  -- And they must all fit into the size.
  ensureWf (size ≥ last_end) "Type::Union: chunks do not fit union"

/-- The checks of `Type::Enum`, after its variants' own checks. -/
def Ty.checkEnum (prog : Program) (variants : List (_root_.Int × Variant))
    (checked : List (_root_.Int × Variant × Result Unit)) (discriminant_ty : IntType)
    (discriminator : Discriminator) (size : Size) (align : Align) : Result Unit := do
  checked.forM fun (discriminant, variant, r) => do
    ensureWf (discriminant_ty.can_represent discriminant) "Type::Enum: invalid value for discriminant"
    r
    let .Sized var_size var_align := variant.ty.layout T
      | throwIllFormed "Type::Enum: variant type is unsized"
    ensureWf (var_size == size) "Type::Enum: variant size is not the same as enum size"
    ensureWf (var_align ≤ align) "Type::Enum: invalid align requirement"
    variant.tagger.forM fun (offset, (value_type, value)) => do
      value_type.check_wf
      ensureWf (value_type.can_represent value) "Type::Enum: invalid tagger value"
      ensureWf (offset + value_type.size ≤ size) "Type::Enum tagger type size too big for enum"
    -- FIXME (spec): check that the values written by the tagger do not overlap.
  -- check that all variants reached by the discriminator are valid,
  -- that it never performs out-of-bounds accesses and all discriminant values
  -- can be represented by the discriminant type.
  let _ := prog
  discriminator.check_wf size variants

mutual
/-- `Type::check_wf` (spec/lang/well-formed.md). -/
def Ty.check_wf (prog : Program) : Ty → Result Unit
  | ty@(.Int int_type) => do int_type.check_wf; Ty.checkLayout prog ty
  | ty@.Bool => Ty.checkLayout prog ty
  | ty@(.Ptr ptr_type) => do ptr_type.check_wf prog; Ty.checkLayout prog ty
  | ty@(.Tuple sized_fields sized_head_layout unsized_field) => do
    Ty.checkTuple (Ty.fieldWfs prog sized_fields) (Ty.optWf prog unsized_field) sized_head_layout
    Ty.checkLayout prog ty
  | ty@(.Array elem count) => do
    ensureWf (count ≥ 0) "Type::Array: negative amount of elements"
    ensureWf (elem.layout T).is_sized "Type::Array: unsized element type"
    Ty.check_wf prog elem
    Ty.checkLayout prog ty
  | ty@(.Slice elem) => do
    ensureWf (elem.layout T).is_sized "Type::Slice: unsized element type"
    Ty.check_wf prog elem
    Ty.checkLayout prog ty
  | ty@(.Union fields chunks size _align) => do
    Ty.checkUnion (Ty.fieldWfs prog fields) chunks size
    Ty.checkLayout prog ty
  | ty@(.Enum variants discriminant_ty discriminator size align) => do
    -- All the variants need to be well-formed and be the size of the enum so
    -- we don't have to handle different sizes in the memory representation.
    -- Also their alignment may not be larger than the total enum alignment and
    -- all the values written by the tagger must fit into the variant.
    Ty.checkEnum prog variants (Ty.variantWfs prog variants) discriminant_ty discriminator size align
    Ty.checkLayout prog ty
  | ty@(.TraitObject trait_name) => do
    ensureWf (prog.traits.contains trait_name) "Type::TraitObject: trait name doesn't exist"
    Ty.checkLayout prog ty

/-- The check of every field type, in order. -/
def Ty.fieldWfs (prog : Program) : List (Offset × Ty) → List (Offset × Ty × Result Unit)
  | [] => []
  | (offset, ty) :: rest => (offset, ty, Ty.check_wf prog ty) :: Ty.fieldWfs prog rest

/-- The check of an optional (unsized) field type. -/
def Ty.optWf (prog : Program) : Option Ty → Option (Ty × Result Unit)
  | none => none
  | some ty => some (ty, Ty.check_wf prog ty)

/-- The check of every variant's type, in order. -/
def Ty.variantWfs (prog : Program) :
    List (_root_.Int × Variant) → List (_root_.Int × Variant × Result Unit)
  | [] => []
  | (d, v) :: rest => (d, v, Variant.check_ty_wf prog v) :: Ty.variantWfs prog rest

/-- `variant.ty.check_wf::<T>(prog)`. -/
def Variant.check_ty_wf (prog : Program) : Variant → Result Unit
  | .mk ty _ => Ty.check_wf prog ty
end

/-! ## Well-formed expressions -/

/-- `Relocation::check_wf` (spec/lang/well-formed.md): the relocation is within bounds. -/
def Relocation.check_wf (self : Relocation) (globals : Map GlobalName Global) : Result Unit := do
  -- The global we are pointing to needs to exist.
  let some global := globals.get? self.name | throwIllFormed "Relocation: invalid global name"
  let size : Size := global.bytes.length
  -- And the offset needs to be in-bounds of its size.
  ensureWf (self.offset ≤ size) "Relocation: offset out-of-bounds"

/-- `Constant::check_wf` (spec/lang/well-formed.md): the constant has the expected type.
Assumes that `ty` has already been checked. -/
def Constant.check_wf (self : Constant) (ty : Ty) (prog : Program) : Result Unit :=
  -- For now, we only support integer and boolean literals and pointers.
  match self, ty with
  | .Int i, .Int int_type =>
    ensureWf (int_type.can_represent i) "Constant::Int: invalid int value"
  | .Bool _, .Bool => pure ()
  | .GlobalPointer relocation, .Ptr _ => relocation.check_wf prog.globals
  | .FnPointer fn_name, .Ptr ptr_ty => do
    ensureWf (ptr_ty == .Fn) "Constant::FnPointer: non function pointer type"
    ensureWf (prog.functions.contains fn_name) "Constant::FnPointer: invalid function name"
  | .VTablePointer vtable_name, .Ptr ptr_ty => do
    let some vtable := prog.vtables.get? vtable_name
      | throwIllFormed "Constant::VTablePointer: invalid vtable name"
    ensureWf (ptr_ty == .VTable vtable.trait_name)
      "Constant::VTablePointer: non or wrong vtable pointer type"
  | .PointerWithoutProvenance addr, .Ptr _ =>
    ensureWf (Int.inBounds addr .Unsigned T.PTR_SIZE)
      "Constant::PointerWithoutProvenance: pointer out-of-bounds"
  | _, _ => throwIllFormed "Constant: value does not match type"

/-- `ValueExpr::check_wf` for `UnOp`, given the operand's type. -/
def UnOp.check_wf (operator : UnOp) (operand : Ty) (prog : Program) : Result Ty :=
  match operator with
  | .Int int_op => do
    let .Int int_ty := operand | throwIllFormed "UnOp::Int: invalid operand"
    let ret_ty := match int_op with
      | .CountOnes => { signed := .Unsigned, size := 4 }
      | _ => int_ty
    pure (.Int ret_ty)
  | .Cast (.IntToInt int_ty) => do
    ensureWf (operand matches .Int _) "Cast::IntToInt: invalid operand"
    pure (.Int int_ty)
  | .Cast (.Transmute new_ty) => do
    ensureWf (operand.layout T).is_sized "Cast::Transmute: unsized source type"
    ensureWf (new_ty.layout T).is_sized "Cast::Transmute: unsized target type"
    pure new_ty
  | .GetThinPointer => do
    ensureWf (operand matches .Ptr _) "UnOp::GetThinPointer: invalid operand: not a pointer"
    pure (.Ptr (.Raw .None))
  | .GetMetadata => do
    let .Ptr ptr_ty := operand | throwIllFormed "UnOp::GetMetadata: invalid operand: not a pointer"
    -- If the pointer does not have metadata, this will still be well-formed but return the unit type.
    pure (ptr_ty.meta_kind.ty T)
  | .ComputeSize ty | .ComputeAlign ty => do
    ty.check_wf prog
    -- A thin pointer can also be the target type, with unit metadata.
    let meta_ty := ty.meta_kind.ty T
    if operand != meta_ty then
      throwIllFormed "UnOp::ComputeSize|ComputeAlign: invalid operand type: not metadata of type"
    pure (.Int (IntType.usize_ty T))
  | .VTableMethodLookup method => do
    let .Ptr (.VTable trait_name) := operand
      | throwIllFormed "UnOp::VTableMethodLookup: invalid operand: not a vtable pointer"
    -- The trait must exist since the type is well-formed.
    let trait_methods ← unwrapOr "trait does not exist" (prog.traits.get? trait_name)
    ensureWf (trait_methods.contains method)
      "UnOp::VTableMethodLookup: invalid operand: method doesn't exist in trait"
    pure (.Ptr .Fn)

/-- `ValueExpr::check_wf` for `BinOp`, given the operands' types. -/
def BinOp.check_wf (operator : BinOp) (left right : Ty) : Result Ty :=
  match operator with
  | .Int int_op => do
    let .Int left := left | throwIllFormed "BinOp::Int: invalid left type"
    let .Int right := right | throwIllFormed "BinOp::Int: invalid right type"
    -- Shift operators allow unequal left and right type
    unless int_op matches .Shl | .Shr | .ShlUnchecked | .ShrUnchecked do
      ensureWf (left == right) "BinOp:Int: right and left type are not equal"
    pure (.Int left)
  | .IntWithOverflow _ => do
    let .Int int_ty := left | throwIllFormed "BinOp::IntWithOverflow: invalid left type"
    ensureWf (right == .Int int_ty) "BinOp::IntWithOverflow: invalid right type"
    pure (int_ty.with_overflow T)
  | .Rel rel_op => do
    ensureWf (left matches .Int _ | .Bool | .Ptr _) "BinOp::Rel: invalid left type"
    ensureWf (right == left) "BinOp::Rel: invalid right type"
    pure (match rel_op with
      | .Cmp => .Int IntType.I8
      | _ => .Bool)
  | .PtrOffset _ => do
    let .Ptr left_ptr_ty := left
      | throwIllFormed "BinOp::PtrOffset: invalid left type: not a pointer"
    if left_ptr_ty.meta_kind != .None then
      throwIllFormed "BinOp::PtrOffset: invalid left type: unsized pointee"
    ensureWf (right matches .Int _) "BinOp::PtrOffset: invalid right type"
    pure left
  | .PtrOffsetFrom _ _ => do
    let .Ptr left_ptr_ty := left
      | throwIllFormed "BinOp::PtrOffsetFrom: invalid left type: not a pointer"
    if left_ptr_ty.meta_kind != .None then
      throwIllFormed "BinOp::PtrOffsetFrom: invalid left type: unsized pointee"
    let .Ptr right_ptr_ty := right
      | throwIllFormed "BinOp::PtrOffsetFrom: invalid right type: not a pointer"
    if right_ptr_ty.meta_kind != .None then
      throwIllFormed "BinOp::PtrOffsetFrom: invalid right type: unsized pointee"
    pure (.Int { signed := .Signed, size := T.PTR_SIZE })
  | .ConstructWidePointer ptr_ty => do
    let .Ptr thin_ptr_ty := left
      | throwIllFormed "BinOp::ConstructWidePointer: invalid left type: not a pointer"
    if thin_ptr_ty.meta_kind != .None then
      throwIllFormed "BinOp::ConstructWidePointer: invalid left type: not a thin pointer"
    -- A thin pointer can also be the target type, with unit metadata.
    let meta_ty := ptr_ty.meta_kind.ty T
    if right != meta_ty then
      throwIllFormed "BinOp::ConstructWidePointer: invalid right type: not metadata of target"
    pure (.Ptr ptr_ty)

/-- `ValueExpr::check_wf` for `Tuple`, given the type `t` (already checked) and the checks of
the expressions. -/
def ValueExpr.checkTuple (checked : List (Result Ty)) (t : Ty) : Result Ty := do
  match t with
  | .Tuple sized_fields _ unsized_field => do
    ensureWf unsized_field.isNone "ValueExpr::Tuple: constructing an unsized tuple value"
    ensureWf (checked.length == sized_fields.length)
      "ValueExpr::Tuple: invalid number of tuple fields"
    (checked.zip sized_fields).forM fun (r, (_offset, ty)) => do
      let c ← r
      ensureWf (c == ty) "ValueExpr::Tuple: invalid tuple field type"
  | .Array elem count => do
    ensureWf ((checked.length : Int) == count) "ValueExpr::Tuple: invalid number of array elements"
    checked.forM fun r => do
      let c ← r
      ensureWf (c == elem) "ValueExpr::Tuple: invalid array element type"
  | _ => throwIllFormed "ValueExpr::Tuple: expression does not match type"
  pure t

/-- `PlaceExpr::check_wf` for `Field`, given the root's type. -/
def PlaceExpr.checkField (root : Ty) (field : Int) : Result Ty :=
  match root with
  | .Tuple sized_fields _ unsized_field =>
    if field ≥ 0 && field < sized_fields.length then
      pure (sized_fields[field.toNat]?.map (·.2) |>.getD .Bool)
    else if field == sized_fields.length then
      match unsized_field with
      | some unsized_ty => pure unsized_ty
      | none => throwIllFormed "PlaceExpr::Field: invalid field"
    else throwIllFormed "PlaceExpr::Field: invalid field"
  | .Union fields .. =>
    -- libspecr `List::get(Int)`: `None` out of range, negative indices included.
    match (if field < 0 then none else fields[field.toNat]?) with
    | none => throwIllFormed "PlaceExpr::Field: invalid field"
    | some f => pure f.2
  | _ => throwIllFormed "PlaceExpr::Field: expression does not match type"

mutual
/-- `ValueExpr::check_wf` (spec/lang/well-formed.md): the type of the expression. -/
def ValueExpr.check_wf (locals : Map LocalName Ty) (prog : Program) : ValueExpr → Result Ty
  | .Constant value ty => do
    ty.check_wf prog
    value.check_wf ty prog
    pure ty
  | .Tuple exprs t => do
    t.check_wf prog
    ValueExpr.checkTuple (ValueExpr.listWf locals prog exprs) t
  | .Union field expr union_ty => do
    union_ty.check_wf prog
    let .Union fields .. := union_ty | throwIllFormed "ValueExpr::Union: invalid type"
    ensureWf (field < fields.length) "ValueExpr::Union: invalid field length"
    let some (_offset, ty) := (if field < 0 then none else fields[field.toNat]?)
      | specPanic "index out of bounds"
    let checked ← ValueExpr.check_wf locals prog expr
    ensureWf (checked == ty) "ValueExpr::Union: invalid field type"
    pure union_ty
  | .Variant discriminant data enum_ty => do
    let .Enum variants .. := enum_ty | throwIllFormed "ValueExpr::Variant: invalid type"
    enum_ty.check_wf prog
    let some variant := variants.lookup discriminant
      | throwIllFormed "ValueExpr::Variant: invalid discriminant"
    let checked ← ValueExpr.check_wf locals prog data
    ensureWf (checked == variant.ty) "ValueExpr::Variant: invalid type"
    pure enum_ty
  | .GetDiscriminant place => do
    let .Enum _ discriminant_ty .. ← PlaceExpr.check_wf locals prog place
      | throwIllFormed "ValueExpr::GetDiscriminant: invalid type"
    pure (.Int discriminant_ty)
  | .Load source => do
    let val_ty ← PlaceExpr.check_wf locals prog source
    ensureWf (val_ty.layout T).is_sized "ValueExpr::Load: unsized value type"
    pure val_ty
  | .AddrOf target ptr_ty => do
    ptr_ty.check_wf prog
    let target_ty ← PlaceExpr.check_wf locals prog target
    ensureWf (target_ty.meta_kind == ptr_ty.meta_kind) "ValueExpr::AddrOf: mismatched metadata kind"
    -- No check of how the alignment changes here -- that is purely a runtime constraint.
    pure (.Ptr ptr_ty)
  | .UnOp operator operand => do
    let operand ← ValueExpr.check_wf locals prog operand
    operator.check_wf operand prog
  | .BinOp operator left right => do
    let left ← ValueExpr.check_wf locals prog left
    let right ← ValueExpr.check_wf locals prog right
    operator.check_wf left right

/-- The check of every expression of a list, in order. -/
def ValueExpr.listWf (locals : Map LocalName Ty) (prog : Program) :
    List ValueExpr → List (Result Ty)
  | [] => []
  | e :: rest => ValueExpr.check_wf locals prog e :: ValueExpr.listWf locals prog rest

/-- `PlaceExpr::check_wf` (spec/lang/well-formed.md): the type of the place. -/
def PlaceExpr.check_wf (locals : Map LocalName Ty) (prog : Program) : PlaceExpr → Result Ty
  | .Local name => match locals.get? name with
    | none => throwIllFormed "PlaceExpr::Local: unknown local name"
    | some local_ => pure local_
  | .Deref operand ty => do
    ty.check_wf prog
    let op_ty ← ValueExpr.check_wf locals prog operand
    let .Ptr op_ptr_ty := op_ty | throwIllFormed "PlaceExpr::Deref: invalid operand type"
    ensureWf (op_ptr_ty.meta_kind == ty.meta_kind)
      "PlaceExpr::Deref: metadata kind of operand and type don't match"
    -- No check of how the alignment changes here -- that is purely a runtime constraint.
    pure ty
  | .Field root field => do
    let root ← PlaceExpr.check_wf locals prog root
    PlaceExpr.checkField root field
  | .Index root index => do
    let root ← PlaceExpr.check_wf locals prog root
    let index ← ValueExpr.check_wf locals prog index
    ensureWf (index matches .Int _) "PlaceExpr::Index: invalid index type"
    match root with
    | .Array elem _ | .Slice elem => pure elem
    | _ => throwIllFormed "PlaceExpr::Index: expression type is not indexable"
  | .Downcast root discriminant => do
    let root ← PlaceExpr.check_wf locals prog root
    match root with
    -- A valid downcast points to an existing variant.
    | .Enum variants .. => match variants.lookup discriminant with
      | none => throwIllFormed "PlaceExpr::Downcast: invalid discriminant"
      | some variant => pure variant.ty
    | _ => throwIllFormed "PlaceExpr::Downcast: invalid root type"
end

/-- `ArgumentExpr::check_wf` (spec/lang/well-formed.md). -/
def ArgumentExpr.check_wf (self : ArgumentExpr) (locals : Map LocalName Ty) (prog : Program) :
    Result Ty :=
  match self with
  | .ByValue value => value.check_wf locals prog
  | .InPlace place => place.check_wf locals prog

/-! ## Well-formed functions and programs -/

/-- `Statement::check_wf` (spec/lang/well-formed.md). -/
def Statement.check_wf (self : Statement) (func : Function) (prog : Program) : Result Unit :=
  match self with
  | .Assign destination source => do
    let left ← destination.check_wf func.locals prog
    let right ← source.check_wf func.locals prog
    ensureWf (left == right) "Statement::Assign: destination and source type differ"
    unless (right.layout T).is_sized do specPanic "ValueExpr always return sized types"
  | .PlaceMention place => do
    let _ ← place.check_wf func.locals prog
  | .SetDiscriminant destination value => do
    let .Enum variants .. ← destination.check_wf func.locals prog
      | throwIllFormed "Statement::SetDiscriminant: invalid type"
    -- We don't ensure that we can actually represent the discriminant (see the spec).
    if (variants.lookup value).isNone then
      throwIllFormed "Statement::SetDiscriminant: invalid discriminant write"
  | .Validate place _ => do
    let ty ← place.check_wf func.locals prog
    ensureWf (ty.layout T).is_sized "Statement::Validate: unsized place"
  | .Deinit place => do
    let ty ← place.check_wf func.locals prog
    ensureWf (ty.layout T).is_sized "Statement::Deinit: unsized place"
  | .StorageLive local_ =>
    ensureWf (func.locals.contains local_) "Statement::StorageLive: invalid local variable"
  | .StorageDead local_ => do
    ensureWf (func.locals.contains local_) "Statement::StorageDead: invalid local variable"
    if local_ == func.ret || func.args.any (fun arg_name => local_ == arg_name) then
      throwIllFormed "Statement::StorageDead: trying to mark argument or return local as dead"

/-- `is_atomic_binop` (spec/lang/well-formed.md): the integer binary operations allowed in atomic
fetch operations. -/
def is_atomic_binop : IntBinOp → Bool
  | .Add | .Sub => true
  | _ => false

/-- `Function::check_next_block` (spec/lang/well-formed.md): the next block exists and has the
correct block kind. -/
def Function.check_next_block (self : Function) (expected_block_kind : BbKind)
    (next_block_name : BbName) : Result Unit := do
  let some next_block := self.blocks.get? next_block_name
    | throwIllFormed "Terminator: next block does not exist"
  ensureWf (next_block.kind == expected_block_kind) "Terminator: next block has the wrong block kind"

/-- `Function::check_unwind_block` (spec/lang/well-formed.md): the unwind block exists and has
the correct block kind. -/
def Function.check_unwind_block (self : Function) (current_block_kind : BbKind)
    (unwind_block_name : BbName) : Result Unit := do
  let expected_block_kinds ← match current_block_kind with
    | .Regular => pure [BbKind.Cleanup, .Catch]
    | .Cleanup | .Terminate => pure [BbKind.Terminate]
    | .Catch => throwIllFormed "Terminator: unwinding is not allowed in a catch block"
  let some unwind_block := self.blocks.get? unwind_block_name
    | throwIllFormed "Terminator: unwind block does not exist"
  ensureWf (expected_block_kinds.any (· == unwind_block.kind))
    "Terminator: unwind block has the wrong block kind"

/-- `Terminator::check_wf` (spec/lang/well-formed.md): the terminator and the block transitions.
`block_kind` is the kind of the block in which the terminator is used. -/
def Terminator.check_wf (self : Terminator) (block_kind : BbKind) (func : Function)
    (prog : Program) : Result Unit :=
  match self with
  | .Goto block_name => func.check_next_block block_kind block_name
  | .Switch value cases fallback => do
    let ty ← value.check_wf func.locals prog
    -- We only switch on integers (unlike MIR, where `char`s and booleans are allowed too).
    let .Int switch_ty := ty | throwIllFormed "Terminator::Switch: switch is not Int"
    -- Ensure the switch cases are all valid.
    cases.forM fun (case, next_block) => do
      ensureWf (switch_ty.can_represent case) "Terminator::Switch: value does not fit in switch type"
      func.check_next_block block_kind next_block
    -- Ensure the fallback is valid.
    func.check_next_block block_kind fallback
  | .Unreachable => pure ()
  | .Intrinsic intrinsic arguments ret next_block => do
    -- Return and argument expressions must all typecheck with some type.
    let ret_ty ← ret.check_wf func.locals prog
    ensureWf (ret_ty.layout T).is_sized "Terminator::Intrinsic: unsized return type"
    arguments.forM fun arg => do
      let arg_ty ← arg.check_wf func.locals prog
      ensureWf (arg_ty.layout T).is_sized "Terminator::Intrinsic: unsized argument type"
    -- Currently only AtomicFetchAndOp has special well-formedness requirements.
    if let .AtomicFetchAndOp op := intrinsic then
      if !is_atomic_binop op then
        throwIllFormed "IntrinsicOp::AtomicFetchAndOp: non atomic op"
    if let some next_block := next_block then
      func.check_next_block block_kind next_block
  | .Call callee _ arguments ret next_block unwind_block => do
    let ty ← callee.check_wf func.locals prog
    ensureWf (ty matches .Ptr .Fn) "Terminator::Call: invalid type"
    -- Return and argument expressions must all typecheck with some sized type.
    let ret_ty ← ret.check_wf func.locals prog
    ensureWf (ret_ty.layout T).is_sized "Terminator::Call: unsized return type"
    arguments.forM fun arg => do
      let arg_ty ← arg.check_wf func.locals prog
      ensureWf (arg_ty.layout T).is_sized "Terminator::Call: unsized argument type"
    if let some next_block := next_block then
      func.check_next_block block_kind next_block
    if let some unwind_block := unwind_block then
      func.check_unwind_block block_kind unwind_block
  | .Return =>
    ensureWf (block_kind == .Regular) "Terminator::Return has to be called in a regular block"
  | .StartUnwind unwind_payload unwind_block => do
    let payload_type ← unwind_payload.check_wf func.locals prog
    ensureWf (payload_type == .Ptr (.Raw .None))
      "Terminator::StartUnwind: the unwind payload should be a raw pointer"
    ensureWf (block_kind == .Regular) "Terminator::StartUnwind has to be called in a regular block"
    func.check_unwind_block block_kind unwind_block
  | .StopUnwind next_block => do
    ensureWf (block_kind == .Catch) "Terminator::StopUnwind has to be called in a catch block"
    func.check_next_block .Regular next_block
  | .ResumeUnwind =>
    ensureWf (block_kind == .Cleanup) "Terminator::ResumeUnwind: has to be called in cleanup block"

/-- `Function::check_wf` (spec/lang/well-formed.md). -/
def Function.check_wf (self : Function) (prog : Program) : Result Unit := do
  -- Ensure all locals have a valid type.
  self.locals.forM fun (_, ty) => do
    ensureWf (ty.layout T).is_sized "Function: unsized local variable"
    ty.check_wf prog
  -- Compute initially live locals: arguments and return values.
  -- They must all exist and be distinct.
  let start_live ← self.args.foldlM (init := ([] : List LocalName)) fun start_live arg => do
    ensureWf (self.locals.contains arg) "Function: argument local does not exist"
    if start_live.contains arg then throwIllFormed "Function: two arguments refer to the same local"
    pure (arg :: start_live)
  ensureWf (self.locals.contains self.ret) "Function: return local does not exist"
  if start_live.contains self.ret then
    throwIllFormed "Function: return local is also used for an argument"
  -- Check all basic blocks.
  self.blocks.forM fun (_, block) => do
    block.statements.forM fun statement => statement.check_wf self prog
    block.terminator.check_wf block.kind self prog

/-- `Program::check_wf` (spec/lang/well-formed.md). -/
def Program.check_wf (self : Program) : Result Unit := do
  -- Check vtables: All vtables for the same trait must have all trait methods defined.
  self.vtables.forM fun (_name, vtable) => do
    ensureWf (vtable.size % vtable.align == 0)
      "Program: size stored in vtable not a multiple of alignment"
    UnsafeCellStrategy.check_cells vtable.cells vtable.size
    let some trait_methods := self.traits.get? vtable.trait_name
      | throwIllFormed "Program: vtable for unknown trait"
    -- `Set` equality.
    let methods := vtable.methods.keys
    ensureWf (methods.all trait_methods.contains && trait_methods.all methods.contains)
      "Program: vtable has not the right set of methods"
  -- Check all the functions.
  self.functions.forM fun (_, function) => function.check_wf self
  -- Ensure the start function exists, has the right ABI, takes no arguments, and returns a 1-ZST.
  let some start := self.functions.get? self.start
    | throwIllFormed "Program: start function does not exist"
  ensureWf (start.calling_convention == .C) "Program: start function has invalid calling convention"
  let ret_ty ← unwrapOr "start function return local does not exist" (start.locals.get? start.ret)
  ensureWf (ret_ty.layout T == .Sized 0 1) "Program: start function return local has invalid layout"
  ensureWf start.args.isEmpty "Program: start function has arguments"
  -- Check globals.
  self.globals.forM fun (_name, global) => do
    let size : Size := global.bytes.length
    global.relocations.forM fun (offset, relocation) => do
      -- A relocation fills `PTR_SIZE` many bytes starting at the offset, those need to fit into the size.
      ensureWf (offset + T.PTR_SIZE ≤ size) "Program: invalid global pointer value"
      relocation.check_wf self.globals

end MiniRust
