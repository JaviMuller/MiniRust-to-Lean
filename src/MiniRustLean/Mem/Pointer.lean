import MiniRustLean.Mem.Interface

/-!
# MiniRust pointers

Port of `upstream/minirust/spec/mem/pointer.md`.
-/

namespace MiniRust

/-- `type Address = Int;` (spec/mem/pointer.md). -/
abbrev Address := Int

/-- `ThinPointer` (spec/mem/pointer.md): an address together with its (optional) provenance. -/
structure ThinPointer (Provenance : Type) where
  addr : Address
  provenance : Option Provenance
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `PointerMeta` (spec/mem/pointer.md): the runtime metadata of a wide pointer. -/
inductive PointerMeta (Provenance : Type) where
  /-- The metadata counts the number of elements in the slice. -/
  | ElementCount (n : Int)
  /-- The metadata points to a vtable referred at this location. -/
  | VTablePointer (ptr : ThinPointer Provenance)
  deriving DecidableEq, Repr, Inhabited

/-- `Pointer` (spec/mem/pointer.md): a thin pointer with optional metadata. -/
structure Pointer (Provenance : Type) where
  thin_pointer : ThinPointer Provenance
  metadata : Option (PointerMeta Provenance)
  deriving DecidableEq, Repr, Inhabited

namespace ThinPointer
variable {P : Type}

/-- `ThinPointer::wrapping_offset` (spec/mem/pointer.md). -/
def wrapping_offset (T : Target) (p : ThinPointer P) (offset : Int) : ThinPointer P :=
  { p with addr := Int.bringInBounds (p.addr + offset) .Unsigned T.PTR_SIZE }

/-- `ThinPointer::widen` (spec/mem/pointer.md). -/
def widen (p : ThinPointer P) (metadata : Option (PointerMeta P)) : Pointer P :=
  { thin_pointer := p, metadata }

end ThinPointer

/-- `TupleHeadLayout` (spec/mem/pointer.md). -/
structure TupleHeadLayout where
  /-- The offset where the head ends and tail starts. -/
  «end» : Offset
  /-- The alignment of the head. -/
  align : Align
  /-- If this is `Some(a)` the alignment of the tail will be capped at this value. -/
  packed_align : Option Align
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `TraitName` (spec/mem/pointer.md). -/
structure TraitName where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `LayoutStrategy` (spec/mem/pointer.md). -/
inductive LayoutStrategy where
  /-- The type is statically `Sized` with the given size and align. -/
  | Sized (size : Size) (align : Align)
  /-- The type contains zero or more elements of the inner layout. -/
  | Slice (elemSize : Size) (align : Align)
  /-- The size of the type must be looked up in the VTable of a wide pointer. -/
  | TraitObject (trait_name : TraitName)
  /-- The type consists of a sized head an unsized tail. -/
  | Tuple (head : TupleHeadLayout) (tail : LayoutStrategy)
  deriving DecidableEq, Repr, Inhabited

/-- `UnsafeCellStrategy` (spec/mem/pointer.md). -/
inductive UnsafeCellStrategy where
  | Sized (cells : List (Offset × Size))
  | Slice (element_cells : List (Offset × Size))
  | TraitObject
  | Tuple (head_cells : List (Offset × Size)) (tail_cells : UnsafeCellStrategy)
  deriving DecidableEq, Repr, Inhabited

/-- `PointeeInfo` (spec/mem/pointer.md). -/
structure PointeeInfo where
  layout : LayoutStrategy
  inhabited : Bool
  unsafe_cells : UnsafeCellStrategy
  freeze : Bool
  unpin : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `PointerMetaKind` (spec/mem/pointer.md). -/
inductive PointerMetaKind where
  | None
  | ElementCount
  | VTablePointer (trait_name : TraitName)
  deriving DecidableEq, Repr, Inhabited

/-- libspecr `Mutability`. -/
inductive Mutability where
  | Mutable
  | Immutable
  deriving DecidableEq, Repr, Inhabited

/-- `PtrType` (spec/mem/pointer.md). -/
inductive PtrType where
  | Ref (mutbl : Mutability) (pointee : PointeeInfo)
  | Box (pointee : PointeeInfo)
  | Raw (meta_kind : PointerMetaKind)
  | Fn
  /-- A "stand-alone" vtable pointer. -/
  | VTable (trait_name : TraitName)
  deriving DecidableEq, Repr, Inhabited

/-- `LayoutStrategy::meta_kind` (spec/lang/types.md). -/
def LayoutStrategy.meta_kind : LayoutStrategy → PointerMetaKind
  | .Sized .. => .None
  | .Slice .. => .ElementCount
  | .TraitObject n => .VTablePointer n
  | .Tuple _ tail => tail.meta_kind

namespace PtrType

/-- `PtrType::safe_pointee` (spec/mem/pointer.md). -/
def safe_pointee : PtrType → Option PointeeInfo
  | .Ref _ p | .Box p => some p
  | .Raw _ | .Fn | .VTable _ => none

/-- `PtrType::meta_kind` (spec/mem/pointer.md). -/
def meta_kind : PtrType → PointerMetaKind
  | .Ref _ p | .Box p => p.layout.meta_kind
  | .Raw k => k
  | .Fn | .VTable _ => .None

end PtrType

end MiniRust
