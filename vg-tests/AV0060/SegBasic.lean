import AV0060.Fns
import MiniRustStd.Memory.BoxNew
import MiniRustStd.Common
import MiniRustTools.Closures.Closure
import MiniRustTools.Speed.Engine
import MiniRustTools.Types.Append
import MiniRustStd.Iter.CollectStep

/-! The node's type, value and bytes. -/

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload

/-- The type of a node. -/
abbrev nTy : Ty := .Tuple [(0, .Int ⟨.Signed, 8⟩), (8, .Int ⟨.Signed, 8⟩), (16, .Int ⟨.Signed, 8⟩), (24, Entry.optBoxTy 40 8), (32, Entry.optBoxTy 40 8)]
  ⟨40, 8, none⟩ none

/-- The value of a node. -/
abbrev nVal (v lo hi : Int) (l r : Option (Nat × Int)) : Val BasicMemory :=
  .Tuple [.Int v, .Int lo, .Int hi, Entry.optBoxVal (Entry.childPtr l), Entry.optBoxVal (Entry.childPtr r)]

/-- Its bytes. -/
def nB (v lo hi : Int) (l r : Option (Nat × Int)) : Bytes := i64Bytes v ++ i64Bytes lo ++ i64Bytes hi ++ optPtrBytes l ++ optPtrBytes r

theorem nB_length (v lo hi : Int) (l r : Option (Nat × Int)) : (nB v lo hi l r).length = 40 := by
  simp [nB, i64Bytes_length, optPtrBytes_length]

/-! ### Decoding a node whose bytes are a variable

The executor decodes a struct field by field; a node's bytes are a variable here, with a `TypedAt` fact. So the equation for `Ty.decode` of a struct
is used at a node (a struct whose first field is an integer) only when its bytes are written out. `attribute [-minirust_unfold] Ty.decode_tuple_cons`
goes with it, in every file. -/
section
variable {P : Type} [DecidableEq P] (o : Offset) (fs : List (Offset × Ty)) (h : TupleHeadLayout) (u : Option Ty)

theorem decode_tuple_int (it : IntType) (b : AbstractByte P) (bs : List (AbstractByte P)) :
    (Ty.Tuple ((o, .Int it) :: fs) h u).decode (b :: bs) = (do
      if u.isSome then specPanic "decode of Type::Tuple with unsized field"
      let (size, _) := h.head_size_and_align
      if ((b :: bs)).length != size then specPanic "decode of Type::Tuple with invalid length"
      let vals ← ((o, .Int it) :: fs).attach.mapM fun ⟨(offset, ty), _⟩ => do
        let sz ← ty.expectSize "WF ensures all sized tuple fields are sized"
        ty.decode (subsliceWithLength (b :: bs) offset sz)
      pure ((vals.mapM id).map .Tuple)) := Ty.decode_tuple_cons ..
theorem decode_tuple_enum (a : List (Int × Variant)) (b : IntType) (c : Discriminator) (d : Size) (e : Align) (bytes : List (AbstractByte P)) :
    (Ty.Tuple ((o, .Enum a b c d e) :: fs) h u).decode bytes = (do
      if u.isSome then specPanic "decode of Type::Tuple with unsized field"
      let (size, _) := h.head_size_and_align
      if (bytes).length != size then specPanic "decode of Type::Tuple with invalid length"
      let vals ← ((o, .Enum a b c d e) :: fs).attach.mapM fun ⟨(offset, ty), _⟩ => do
        let sz ← ty.expectSize "WF ensures all sized tuple fields are sized"
        ty.decode (subsliceWithLength bytes offset sz)
      pure ((vals.mapM id).map .Tuple)) := Ty.decode_tuple_cons ..
theorem decode_tuple_tuple (a : List (Offset × Ty)) (b : TupleHeadLayout) (c : Option Ty) (bytes : List (AbstractByte P)) :
    (Ty.Tuple ((o, .Tuple a b c) :: fs) h u).decode bytes = (do
      if u.isSome then specPanic "decode of Type::Tuple with unsized field"
      let (size, _) := h.head_size_and_align
      if (bytes).length != size then specPanic "decode of Type::Tuple with invalid length"
      let vals ← ((o, .Tuple a b c) :: fs).attach.mapM fun ⟨(offset, ty), _⟩ => do
        let sz ← ty.expectSize "WF ensures all sized tuple fields are sized"
        ty.decode (subsliceWithLength bytes offset sz)
      pure ((vals.mapM id).map .Tuple)) := Ty.decode_tuple_cons ..
theorem decode_tuple_ptr (a : PtrType) (bytes : List (AbstractByte P)) :
    (Ty.Tuple ((o, .Ptr a) :: fs) h u).decode bytes = (do
      if u.isSome then specPanic "decode of Type::Tuple with unsized field"
      let (size, _) := h.head_size_and_align
      if (bytes).length != size then specPanic "decode of Type::Tuple with invalid length"
      let vals ← ((o, .Ptr a) :: fs).attach.mapM fun ⟨(offset, ty), _⟩ => do
        let sz ← ty.expectSize "WF ensures all sized tuple fields are sized"
        ty.decode (subsliceWithLength bytes offset sz)
      pure ((vals.mapM id).map .Tuple)) := Ty.decode_tuple_cons ..
end
attribute [minirust_unfold] decode_tuple_int decode_tuple_enum decode_tuple_tuple decode_tuple_ptr

/-- A 40-byte return place, its bytes variables. -/
theorem elim40 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat} (h : RetSlot pre r addr 40 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39, r < pre.length ∧ pre[r]? = some ⟨(b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: []).toArray, addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨(b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: []).toArray, addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: []), _, h1, h2 => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hr, h1, h2⟩

theorem typed_nB {pre : List Allocation} {v lo hi : Int} {l r : Option (Nat × Int)} (hv : I64 v) (hlo : I64 lo) (hhi : I64 hi)
    (hl : BoxTarget 40 pre l) (hr : BoxTarget 40 pre r) : TypedAt pre nTy (nVal v lo hi l r) (nB v lo hi l r) := by
  have := TypedAt.i64 (pre := pre) hv
  have := TypedAt.i64 (pre := pre) hlo
  have := TypedAt.i64 (pre := pre) hhi
  have := TypedAt.optBox (by decide) hl
  have := TypedAt.optBox (by decide) hr
  minirust_typed_at [nTy, nVal, nB]

end MiniRust.VGTest.AV0060
