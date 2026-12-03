import MiniRustLean.Lang.Representation

/-!
# Operators

Port of `upstream/minirust/spec/lang/step/operators.md`. The spec's `&self` methods are pure
functions of the machine here.
-/

namespace MiniRust
variable {M : Type} [Memory M]
namespace Machine

/-! ## Unary operators -/

/-- `Machine::eval_count_ones`: count the ones in the `int_ty.size.bits()` least significant
bits of `operand` (two's complement). -/
def eval_count_ones (operand : Int) (int_ty : IntType) : Int :=
  let rec go : Nat → Int → Int → Int
    | 0, ones, _ => ones
    | n + 1, ones, remaining =>
      go n (ones + Int.land' remaining 1) (Int.shiftRight remaining 1)
  go (Size.bits int_ty.size) 0 operand

/-- `Machine::eval_int_un_op`. -/
def eval_int_un_op (op : IntUnOp) (operand : Int) (operand_ty : IntType) : Result Int :=
  match op with
  -- Put the result into the right range (in case of overflow).
  | .Neg => pure (operand_ty.bring_in_bounds (-operand))
  -- `!` on an unbounded integer is `-x - 1`; bring the result into range.
  | .BitNot => pure (operand_ty.bring_in_bounds (Int.not operand))
  | .CountOnes => pure (eval_count_ones operand operand_ty)

/-- `Machine::eval_cast_op`. -/
def eval_cast_op (m : Machine M) (cast_op : CastOp) (operand : Val M) (old_ty : Ty) :
    Result ((Val M) × Ty) :=
  match cast_op with
  | .IntToInt int_ty => do
    let .Int operand := operand | specPanic "non-integer input to int-to-int cast"
    pure (.Int (int_ty.bring_in_bounds operand), .Int int_ty)
  | .Transmute new_ty => do
    let s_old ← old_ty.expectSize "WF ensures transmutes are sized"
    let s_new ← new_ty.expectSize "WF ensures transmutes are sized"
    if s_old != s_new then throwUB "transmute between types of different size"
    let val ← m.transmute operand old_ty new_ty
    pure (val, new_ty)

/-- `Machine::eval_un_op` (all unary operators). -/
def eval_un_op (m : Machine M) (operator : UnOp) (operand : Val M) (op_ty : Ty) : Result ((Val M) × Ty) :=
  match operator with
  | .Int op => do
    let .Int int_ty := op_ty | specPanic "non-integer input to integer operation"
    let .Int operand := operand | specPanic "non-integer input to integer operation"
    let ret_ty : IntType := match op with
      | .CountOnes => { signed := .Unsigned, size := 4 }
      | _ => int_ty
    let result := Value.Int (← eval_int_un_op op operand int_ty)
    -- Sanity-check that the result of `eval_int_un_op` is in-bounds.
    match m.check_value result (.Int ret_ty) with
    | .ok _ => pure (result, .Int ret_ty)
    | .error _ => specPanic "sanity check: result of UnOp::Int does not fit in the return type"
  | .Cast cast_op => m.eval_cast_op cast_op operand op_ty
  | .GetThinPointer => do
    let .Ptr ptr := operand | specPanic "non-pointer GetThinPointer"
    pure (.Ptr { ptr with metadata := none }, .Ptr (.Raw .None))
  | .GetMetadata => do
    let .Ptr ptr := operand | specPanic "non-pointer GetMetadata"
    let .Ptr ptr_ty := op_ty | specPanic "non-pointer GetMetadata"
    let meta_value ← ptr_ty.meta_kind.encode_as_value ptr.metadata
    let meta_ty := ptr_ty.meta_kind.ty T
    match m.check_value meta_value meta_ty with
    | .ok _ => pure (meta_value, meta_ty)
    | .error _ => specPanic "GetMetadata: sanity check, returned meta is well-formed"
  | .ComputeSize ty => do
    let md ← ty.meta_kind.decode_value operand
    let size ← m.compute_size (ty.layout T) md
    pure (.Int size, .Int (IntType.usize_ty T))
  | .ComputeAlign ty => do
    let md ← ty.meta_kind.decode_value operand
    let align ← m.compute_align (ty.layout T) md
    pure (.Int align, .Int (IntType.usize_ty T))
  | .VTableMethodLookup method => do
    let .Ptr ptr := operand | specPanic "vtable lookup on non-pointer"
    let .Ptr _ := op_ty | specPanic "vtable lookup on non-pointer"
    let vtable ← m.vtable_lookup ptr.thin_pointer
    let fn_name ← unwrapOr "vtable method does not exist" (vtable.methods.get? method)
    let fn_ptr ← unwrapOr "function pointer does not exist" (m.fn_ptrs.get? fn_name)
    pure (.Ptr (fn_ptr.widen none), .Ptr .Fn)

/-! ## Binary operators -/

/-- `Machine::eval_int_bin_op`. Returns the mathematical result; the caller brings it into
bounds. (`&`, `|`, `^` use `BigInt`'s two's complement semantics, see `Int.land'`.) -/
def eval_int_bin_op (op : IntBinOp) (left right : Int) (left_ty : IntType) : Result Int :=
  match op with
  | .Add => pure (left + right)
  | .AddUnchecked => do
    let result := left + right
    if !left_ty.can_represent result then throwUB "overflow in unchecked add"
    pure result
  | .Sub => pure (left - right)
  | .SubUnchecked => do
    let result := left - right
    if !left_ty.can_represent result then throwUB "overflow in unchecked sub"
    pure result
  | .Mul => pure (left * right)
  | .MulUnchecked => do
    let result := left * right
    if !left_ty.can_represent result then throwUB "overflow in unchecked mul"
    pure result
  | .Div => do
    if right == 0 then throwUB "division by zero"
    let result := Int.rdiv left right
    if !left_ty.can_represent result then throwUB "overflow in division"
    pure result
  | .DivExact => do
    if right == 0 then throwUB "division by zero"
    let result := Int.rdiv left right
    if !left_ty.can_represent result then throwUB "overflow in division"
    if Int.rrem left right != 0 then throwUB "non-zero remainder in exact division"
    pure result
  | .Rem => do
    if right == 0 then throwUB "modulus of remainder is zero"
    if !left_ty.can_represent (Int.rdiv left right) then throwUB "overflow in remainder"
    pure (Int.rrem left right)
  | .Shl | .Shr => do
    let bits : Int := Size.bits left_ty.size
    let offset := Int.remEuclid right bits
    match op with
    | .Shl => pure (Int.shiftLeft left offset.toNat)
    | _ => pure (Int.shiftRight left offset.toNat)
  | .ShlUnchecked | .ShrUnchecked => do
    let bits : Int := Size.bits left_ty.size
    if right < 0 || right ≥ bits then throwUB "overflow in unchecked shift"
    match op with
    | .ShlUnchecked => pure (Int.shiftLeft left right.toNat)
    | _ => pure (Int.shiftRight left right.toNat)
  | .BitAnd => pure (Int.land' left right)
  | .BitOr => pure (Int.lor' left right)
  | .BitXor => pure (Int.xor' left right)

/-- `Machine::eval_rel_op`. -/
def eval_rel_op (rel : RelOp) (ord : Ordering) : (Val M) × Ty :=
  match rel with
  | .Lt => (.Bool (ord == .lt), .Bool)
  | .Gt => (.Bool (ord == .gt), .Bool)
  | .Le => (.Bool (ord != .gt), .Bool)
  | .Ge => (.Bool (ord != .lt), .Bool)
  | .Eq => (.Bool (ord == .eq), .Bool)
  | .Ne => (.Bool (ord != .eq), .Bool)
  | .Cmp =>
    let val : Int := match ord with | .lt => -1 | .eq => 0 | .gt => 1
    (.Int val, .Int IntType.I8)

/-- Rust's `Ord` on `bool` (`false < true`). -/
def compareBool (a b : Bool) : Ordering :=
  match a, b with
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

/-- `Machine::compare_ptr`: compare two pointers including their metadata, ignoring provenance. -/
def compare_ptr (left right : Ptr M) : Result Ordering := do
  let thin_cmp := compare left.thin_pointer.addr right.thin_pointer.addr
  let meta_cmp ← match left.metadata, right.metadata with
    | none, none => pure Ordering.eq
    | some (.ElementCount l), some (.ElementCount r) => pure (compare l r)
    | some (.VTablePointer l), some (.VTablePointer r) => pure (compare l.addr r.addr)
    | _, _ => specPanic "unmatching metadata in wide pointer comparasion"
  pure (thin_cmp.then meta_cmp)

/-- `Machine::ptr_offset_wrapping`. -/
def ptr_offset_wrapping (ptr : TPtr M) (offset : Int) : TPtr M :=
  ptr.wrapping_offset T offset

/-- `Machine::ptr_offset_inbounds`. -/
def ptr_offset_inbounds (m : Machine M) (ptr : TPtr M) (offset : Int) : Result (TPtr M) := do
  -- Ensure dereferenceability.
  m.mem.signed_dereferenceable ptr offset
  if !Int.inBounds offset .Signed T.PTR_SIZE then specPanic "ptr_offset_inbounds: offset"
  if !Int.inBounds (ptr.addr + offset) .Unsigned T.PTR_SIZE then
    specPanic "ptr_offset_inbounds: address"
  pure { ptr with addr := ptr.addr + offset }

/-- `Machine::eval_bin_op` (all binary operators). -/
def eval_bin_op (m : Machine M) (operator : BinOp) (left : Val M) (l_ty : Ty) (right : Val M)
    (_r_ty : Ty) : Result ((Val M) × Ty) :=
  match operator with
  | .Int op => do
    let .Int int_ty := l_ty | specPanic "non-integer input to integer operation"
    let .Int left := left | specPanic "non-integer input to integer operation"
    let .Int right := right | specPanic "non-integer input to integer operation"
    -- Perform the operation.
    let result ← eval_int_bin_op op left right int_ty
    -- Put the result into the right range (in case of overflow).
    pure (.Int (int_ty.bring_in_bounds result), .Int int_ty)
  | .IntWithOverflow op => do
    let .Int int_ty := l_ty | specPanic "non-integer input to integer operation"
    let .Int left := left | specPanic "non-integer input to integer operation"
    let .Int right := right | specPanic "non-integer input to integer operation"
    let result := match op with
      | .Add => left + right
      | .Sub => left - right
      | .Mul => left * right
    let overflow := !int_ty.can_represent result
    let result := int_ty.bring_in_bounds result
    pure (.Tuple [.Int result, .Bool overflow], int_ty.with_overflow T)
  | .Rel rel_op => do
    let ord ← match l_ty, left, right with
      | .Int _, .Int l, .Int r => pure (compare l r)
      | .Bool, .Bool l, .Bool r => pure (compareBool l r)
      | .Ptr _, .Ptr l, .Ptr r => compare_ptr l r
      | _, _, _ => specPanic "relational operator on incomparable type or value-type mismatch"
    pure (eval_rel_op rel_op ord)
  | .PtrOffset inbounds => do
    let .Ptr ⟨left, none⟩ := left | specPanic "non-thin-pointer left input to `PtrOffset`"
    let .Int right := right | specPanic "non-integer right input to `PtrOffset`"
    let offset_ptr ← if inbounds then m.ptr_offset_inbounds left right
      else pure (ptr_offset_wrapping left right)
    pure (.Ptr (offset_ptr.widen none), l_ty)
  | .PtrOffsetFrom inbounds nonneg => do
    let .Ptr ⟨left, none⟩ := left | specPanic "non-thin-pointer left input to `PtrOffsetFrom`"
    let .Ptr ⟨right, none⟩ := right | specPanic "non-thin-pointer right input to `PtrOffsetFrom`"
    let distance := left.addr - right.addr
    let distance ← if inbounds then do
        -- The "gap" between the two pointers must be dereferenceable from both of them.
        m.mem.signed_dereferenceable left (-distance)
        m.mem.signed_dereferenceable right distance
        pure distance
      else pure (Int.bringInBounds distance .Signed T.PTR_SIZE)
    if nonneg && distance < 0 then throwUB "PtrOffsetFrom: negative result with `nonneg` flag set"
    pure (.Int distance, .Int { signed := .Signed, size := T.PTR_SIZE })
  | .ConstructWidePointer ptr_ty => do
    let .Ptr ⟨thin_pointer, none⟩ := left
      | specPanic "non-thin-pointer left input to `ConstructWidePointer`"
    let metadata ← ptr_ty.meta_kind.decode_value right
    let wide_ptr : Val M := .Ptr { thin_pointer, metadata }
    -- Check that the decoded pointer is well-formed.
    m.check_value wide_ptr (.Ptr ptr_ty)
    pure (wide_ptr, .Ptr ptr_ty)

end Machine
end MiniRust
