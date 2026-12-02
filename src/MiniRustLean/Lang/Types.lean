import MiniRustLean.Mem.Pointer

/-!
# MiniRust types

Port of `upstream/minirust/spec/lang/types.md`, plus `unit_type` from
`spec/lang/step/intrinsics.md` and `PointerMetaKind::ty` / `PtrType::as_wide_pair` from
`spec/lang/representation.md` (they only depend on types).

Lean needs the type definitions before the syntax, so this module comes before
`MiniRustLean.Lang.Syntax`.
-/

namespace MiniRust

/-- `IntType` (spec/lang/types.md). -/
structure IntType where
  signed : Signedness
  size : Size
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `Discriminator` (spec/lang/types.md): the decision tree that computes the discriminant out
of the tag. -/
inductive Discriminator where
  /-- We know the discriminant. -/
  | Known (discriminant : Int)
  /-- Tag decoding failed, there is no valid discriminant. -/
  | Invalid
  /-- We branch on the value at `offset`. `children` maps left-inclusive right-exclusive
  ranges to sub-discriminators. -/
  | Branch (offset : Offset) (value_type : IntType) (fallback : Discriminator)
      (children : List ((Int × Int) × Discriminator))
  deriving Repr, Inhabited

/-- libspecr `Map` equality (order-independent), for maps with unique keys. -/
def Map.beqUnordered {K V : Type} [BEq K] [BEq V] (a b : Map K V) : Bool :=
  a.length == b.length && a.all (fun (k, v) => match Map.get? b k with
    | some v' => v == v'
    | none => false)

mutual
/-- Equality on `Discriminator` (derived `PartialEq` in the spec; the `children` map is a
libspecr `Map`, compared without regard to order). Written by hand because Lean derives an
opaque `BEq` for nested inductives, which proofs cannot unfold; structurally recursive (through
`Discriminator.childrenBeq`), so it reduces by `rfl` on concrete discriminators. -/
def Discriminator.beq : Discriminator → Discriminator → Bool
  | .Known a, .Known b => a == b
  | .Invalid, .Invalid => true
  | .Branch o1 t1 f1 c1, .Branch o2 t2 f2 c2 =>
    o1 == o2 && t1 == t2 && Discriminator.beq f1 f2 && c1.length == c2.length &&
      Discriminator.childrenBeq c1 c2
  | _, _ => false
termination_by structural d _ => d

/-- Every child of `c1` has an equal child under the same range in `c2`. -/
def Discriminator.childrenBeq :
    List ((Int × Int) × Discriminator) → List ((Int × Int) × Discriminator) → Bool
  | [], _ => true
  | (r, d) :: rest, c2 =>
    (match List.lookup r c2 with
      | some d' => Discriminator.beq d d'
      | none => false) && Discriminator.childrenBeq rest c2
termination_by structural l _ => l
end

instance : BEq Discriminator := ⟨Discriminator.beq⟩

-- Note: inside inductive declarations, `Map K V` is spelled out as `List (K × V)`, because the
-- kernel does not unfold `abbrev`s in nested occurrences.

mutual
/-- `Type` (spec/lang/types.md). Named `Ty` in Lean, because `Type` is a keyword. -/
inductive Ty where
  | Int (int_type : IntType)
  | Bool
  /-- All pointer types: references, raw pointers, boxes, function and vtable pointers. -/
  | Ptr (ptr_type : PtrType)
  /-- Rust tuples and structs. -/
  | Tuple (sized_fields : List (Offset × Ty)) (sized_head_layout : TupleHeadLayout)
      (unsized_field : Option Ty)
  | Array (elem : Ty) (count : Int)
  /-- `[T]` and `str`. -/
  | Slice (elem : Ty)
  | Union (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size)
      (align : Align)
  | Enum (variants : List (Int × Variant)) (discriminant_ty : IntType)
      (discriminator : Discriminator) (size : Size) (align : Align)
  /-- A `dyn TraitName`. -/
  | TraitObject (trait_name : TraitName)

/-- `Variant` (spec/lang/types.md). -/
inductive Variant where
  | mk (ty : Ty) (tagger : List (Offset × (IntType × Int)))
end

mutual
/-- Equality on types (derived `PartialEq` in the spec; maps compared without regard to
order). Written by hand because Lean derives an opaque `BEq` for nested inductives; structurally
recursive (through the helpers below), so it reduces by `rfl` on concrete types. -/
def Ty.beq : Ty → Ty → _root_.Bool
  | .Int a, .Int b => a == b
  | .Bool, .Bool => true
  | .Ptr a, .Ptr b => a == b
  | .Tuple f1 h1 u1, .Tuple f2 h2 u2 =>
    f1.length == f2.length && Ty.fieldsBeq f1 f2 && h1 == h2 && Ty.optBeq u1 u2
  | .Array e1 c1, .Array e2 c2 => Ty.beq e1 e2 && c1 == c2
  | .Slice e1, .Slice e2 => Ty.beq e1 e2
  | .Union f1 c1 s1 a1, .Union f2 c2 s2 a2 =>
    f1.length == f2.length && Ty.fieldsBeq f1 f2 && c1 == c2 && s1 == s2 && a1 == a2
  | .Enum v1 d1 di1 s1 a1, .Enum v2 d2 di2 s2 a2 =>
    v1.length == v2.length && Ty.variantsBeq v1 v2 && d1 == d2 && di1 == di2 && s1 == s2 && a1 == a2
  | .TraitObject a, .TraitObject b => a == b
  | _, _ => false
termination_by structural a _ => a

/-- Fields compared pairwise (offset and type), up to the shorter list (`zip`). -/
def Ty.fieldsBeq : List (Offset × Ty) → List (Offset × Ty) → _root_.Bool
  | (o1, t1) :: r1, (o2, t2) :: r2 => (o1 == o2 && Ty.beq t1 t2) && Ty.fieldsBeq r1 r2
  | _, _ => true
termination_by structural l _ => l

/-- Optional (unsized) fields. -/
def Ty.optBeq : Option Ty → Option Ty → _root_.Bool
  | none, none => true
  | some a, some b => Ty.beq a b
  | _, _ => false
termination_by structural o _ => o

/-- Every variant of `v1` has an equal variant under the same discriminant in `v2`. -/
def Ty.variantsBeq : List (_root_.Int × Variant) → List (_root_.Int × Variant) → _root_.Bool
  | [], _ => true
  | (k, v) :: rest, v2 => Variant.beqLookup v (List.lookup k v2) && Ty.variantsBeq rest v2
termination_by structural l _ => l

/-- A variant and the variant found under its discriminant (if any): same type, same tagger
(a map, compared without regard to order). -/
def Variant.beqLookup : Variant → Option Variant → _root_.Bool
  | .mk t g, some (.mk t' g') => Ty.beq t t' && Map.beqUnordered g g'
  | .mk _ _, none => false
termination_by structural v _ => v
end

instance : BEq Ty := ⟨Ty.beq⟩
deriving instance Repr for Ty
instance : Inhabited Ty := ⟨.Bool⟩
instance : Inhabited Variant := ⟨.mk .Bool []⟩

/-- `type Fields = List<(Offset, Type)>;` (spec/lang/types.md). -/
abbrev Fields := List (Offset × Ty)

/-- `Variant::ty`. -/
def Variant.ty : Variant → Ty | .mk t _ => t
/-- `Variant::tagger`. -/
def Variant.tagger : Variant → Map Offset (IntType × Int) | .mk _ t => t

/-! ## Layout of a type -/

/-- `IntType::align` (spec/lang/types.md). -/
def IntType.align (T : Target) (it : IntType) : Align :=
  min it.size T.INT_MAX_ALIGN

namespace TupleHeadLayout

/-- `TupleHeadLayout::capped_tail_align`. -/
def capped_tail_align (h : TupleHeadLayout) (tail_align : Align) : Align :=
  match h.packed_align with
  | some p => min tail_align p
  | none => tail_align

/-- `TupleHeadLayout::tail_offset`. -/
def tail_offset (h : TupleHeadLayout) (tail_align : Align) : Offset :=
  h.end.alignTo (h.capped_tail_align tail_align)

/-- `TupleHeadLayout::full_size_and_align`. -/
def full_size_and_align (h : TupleHeadLayout) (tail_size : Size) (tail_align : Align) :
    Size × Align :=
  let capped := h.capped_tail_align tail_align
  let align := max capped h.align
  let tail_offset := h.tail_offset tail_align
  let «end» := tail_offset + tail_size
  (Size.alignTo «end» align, align)

/-- `TupleHeadLayout::head_size_and_align`. -/
def head_size_and_align (h : TupleHeadLayout) : Size × Align :=
  (h.end.alignTo h.align, h.align)

end TupleHeadLayout

namespace LayoutStrategy

/-- `LayoutStrategy::is_sized`. -/
def is_sized : LayoutStrategy → Bool
  | .Sized .. => true
  | _ => false

/-- The size of a statically sized layout (`expect_size`), if it is sized. -/
def size? : LayoutStrategy → Option Size
  | .Sized s _ => some s
  | _ => none

/-- The alignment of a statically sized layout (`expect_align`), if it is sized. -/
def align? : LayoutStrategy → Option Align
  | .Sized _ a => some a
  | _ => none

end LayoutStrategy

/-- `Type::layout` (spec/lang/types.md). The spec's `expect_size` panics on unsized array
elements; here such (ill-formed) arrays get size 0, which well-formedness rules out. -/
def Ty.layout (T : Target) : Ty → LayoutStrategy
  | .Int it => .Sized it.size (it.align T)
  | .Bool => .Sized 1 1
  | .Ptr p => if p.meta_kind = .None then .Sized T.PTR_SIZE T.PTR_ALIGN
              else .Sized (2 * T.PTR_SIZE) T.PTR_ALIGN
  | .Union _ _ size align | .Enum _ _ _ size align => .Sized size align
  | .Tuple _ h none => let (s, a) := h.head_size_and_align; .Sized s a
  | .Tuple _ h (some tail) => .Tuple h (tail.layout T)
  | .Array elem count =>
    let l := elem.layout T
    .Sized ((l.size?.getD 0) * count.toNat) (l.align?.getD 1)
  | .Slice elem =>
    let l := elem.layout T
    .Slice (l.size?.getD 0) (l.align?.getD 1)
  | .TraitObject n => .TraitObject n

/-- `Type::meta_kind` (spec/lang/types.md). -/
def Ty.meta_kind : Ty → PointerMetaKind
  | .Slice _ => .ElementCount
  | .TraitObject n => .VTablePointer n
  | .Tuple _ _ none => .None
  | .Tuple _ _ (some t) => t.meta_kind
  | _ => .None

/-! ## Integer type convenience functions -/

namespace IntType

/-- `IntType::I8`. -/
def I8 : IntType := { signed := .Signed, size := 1 }
/-- `IntType::I32`. -/
def I32 : IntType := { signed := .Signed, size := 4 }

/-- `IntType::usize_ty`. -/
def usize_ty (T : Target) : IntType := { signed := .Unsigned, size := T.PTR_SIZE }

/-- `IntType::can_represent`. -/
def can_represent (it : IntType) (i : Int) : Bool := Int.inBounds i it.signed it.size

/-- `IntType::bring_in_bounds`. -/
def bring_in_bounds (it : IntType) (i : Int) : Int := Int.bringInBounds i it.signed it.size

/-- `IntType::with_overflow`: the return type of `IntWithOverflow`. -/
def with_overflow (T : Target) (it : IntType) : Ty :=
  let fields := [(0, Ty.Int it), (it.size, Ty.Bool)]
  let align := it.align T
  let size := it.size + align
  .Tuple fields { «end» := size, align, packed_align := none } none

end IntType

/-- `unit_type()` (spec/lang/step/intrinsics.md; `unit_ty` in types.md is the same type). -/
def unit_type : Ty := .Tuple [] { «end» := 0, align := 1, packed_align := none } none

/-- `PointerMetaKind::ty` (spec/lang/representation.md). -/
def PointerMetaKind.ty (T : Target) : PointerMetaKind → Ty
  | .None => unit_type
  | .ElementCount => .Int (IntType.usize_ty T)
  | .VTablePointer n => .Ptr (.VTable n)

/-- `PtrType::as_wide_pair` (spec/lang/representation.md). The spec's size/align assertions on
the metadata type hold for every metadata kind on `x86_64`. -/
def PtrType.as_wide_pair (T : Target) (p : PtrType) : Option Ty :=
  if p.meta_kind = .None then none else
  let meta_ty := p.meta_kind.ty T
  some (.Tuple [(0, .Ptr (.Raw .None)), (T.PTR_SIZE, meta_ty)]
    { «end» := 2 * T.PTR_SIZE, align := T.PTR_ALIGN, packed_align := none } none)

end MiniRust
