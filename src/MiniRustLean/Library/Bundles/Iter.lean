import MiniRustLean.Proof.ClosureCall
import MiniRustLean.Proof.TypedTuple
import MiniRustLean.Library.Vec.Push
import MiniRustLean.Library.Vec.Reserve
import MiniRustLean.Library.Vec.WithCapacity
import MiniRustLean.Library.Iter.RangeNext

/-!
# The functions of `Iterator::map` and `collect::<Vec<_>>`

`(a..b).map(f).collect::<Vec<U>>()` and `s.iter().map(f).collect::<Vec<U>>()`, for closures `f` with any environment. Every
function that calls a closure, or one that depends on the iterator, is a bundle of its own that leaves the callee open; its
summary takes what that callee does as a relation (`Proof/ClosureCall.lean`). The reference program is `rust/iter.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `for_each::call`'s closure around the writer of `Vec::extend_trusted`
minirust_generic_library ExtendCall from "../rust/iter.json" fn 533 also 536, 539, 543, 547, 550 uses MutPtrAdd, PtrWrite
-- `map_fold`'s closure, with the accumulator `()`; the mapped closure is left open
minirust_generic_library MapFoldCallUnit from "../rust/iter.json" fn 468 also 470, 472, 477, 482, 486 uses ExtendCall leaving 532
-- the drop of that closure: `SetLenOnDrop` writes the length back
minirust_generic_library MapFoldDrop from "../rust/iter.json" fn 469 also 471, 473, 475, 480, 484
-- `<Range<usize> as Iterator>::fold` and `<slice::Iter<T> as Iterator>::fold` with that closure
minirust_generic_library RangeFoldUnit from "../rust/iter.json" fn 421 also 423, 425 uses RangeNext, MapFoldCallUnit, MapFoldDrop
minirust_generic_library SliceFoldUnit from "../rust/iter.json" fn 428 also 430, 432 uses MapFoldCallUnit, MapFoldDrop
-- `<Map<I, F> as Iterator>::{size_hint, fold, for_each}`; the iterator's functions are left open
minirust_generic_library MapSizeHint from "../rust/iter.json" fn 49 also 59, 67, 77, 82, 87 leaving 102
minirust_generic_library RangeSizeHint from "../rust/iter.json" fn 102
minirust_generic_library SliceSizeHint from "../rust/iter.json" fn 127 also 137, 147
minirust_generic_library MapFoldUnit from "../rust/iter.json" fn 375 also 379, 382, 385, 387, 389 leaving 421
minirust_generic_library ForEach from "../rust/iter.json" fn 322 also 329, 333, 337, 339, 341 uses MapFoldUnit
-- `Vec::spec_extend` (`extend_trusted`), `SpecFromIterNested::from_iter`, `Iterator::collect`; the iterator's functions and the panics are left open
minirust_generic_library ExtendTrusted from "../rust/iter.json" fn 227 also 234, 237, 242, 245, 248 uses VecReserve, VecAsMutPtr leaving 49, 51, 318, 319, 322, 158
minirust_generic_library FromIterNested from "../rust/iter.json" fn 177 also 180, 182, 188, 194, 200 uses VecWithCapacity, ExtendTrusted leaving 49, 158, 5
minirust_generic_library Collect from "../rust/iter.json" fn 20 also 24, 28, 34, 37, 40 uses FromIterNested leaving 49, 51, 52
-- `Iterator::map`
minirust_generic_library IterMap from "../rust/iter.json" fn 19 also 23, 27, 33, 36, 39

/-! ## Types and environments -/

/-- `()`. -/
abbrev unitV : VTy := ⟨.Tuple [] ⟨0, 1, none⟩ none, 0, 1⟩

/-- `usize`. -/
abbrev usizeV : VTy := ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩

/-- `&mut usize`. -/
abbrev mutUsizeTy : Ty := .Ptr (.Ref .Mutable ⟨.Sized 8 8, true, .Sized [], true, true⟩)

/-- The environment of `extend_trusted`'s writer: the `SetLenOnDrop` (a `&mut usize` and the length so far) and the buffer's
pointer. -/
abbrev writerV : VTy :=
  ⟨.Tuple [(16, .Ptr (.Raw .None)), (0, .Tuple [(0, mutUsizeTy), (8, .Int ⟨.Unsigned, 8⟩)] ⟨16, 8, none⟩ none)] ⟨24, 8, none⟩ none, 24, 8⟩

/-- The environment of `for_each`'s closure around the writer. -/
abbrev forEachV : VTy := ⟨.Tuple [(0, writerV.ty)] ⟨24, 8, none⟩ none, 24, 8⟩

/-- The environment of `map_fold`'s closure: that of `for_each`'s closure, then that of the mapped closure (`fs` bytes). -/
abbrev mapFoldV (tot : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) : VTy :=
  ⟨.Tuple [(0, forEachV.ty), (24, .Tuple fl ⟨fs, fa, none⟩ none)] ⟨tot, 8, none⟩ none, tot, 8⟩

/-- `Range<usize>`. -/
abbrev rangeV : VTy := ⟨.Tuple [(0, .Int ⟨.Unsigned, 8⟩), (8, .Int ⟨.Unsigned, 8⟩)] ⟨16, 8, none⟩ none, 16, 8⟩

/-- An iterator of 16 bytes with the fields `itf` (`Range<usize>`, `slice::Iter<T>`). -/
abbrev iterV (itf : List (Nat × Ty)) : VTy := ⟨.Tuple itf ⟨16, 8, none⟩ none, 16, 8⟩

/-- `Map<I, F>` with the fields `mf`. -/
abbrev mapV (mf : List (Nat × Ty)) (sz : Nat) : VTy := ⟨.Tuple mf ⟨sz, 8, none⟩ none, sz, 8⟩

/-- The bytes of the writer's environment: the place `(kx, hx)` of the `Vec`'s length, the length `n` so far, the buffer's
pointer `q`. -/
def extendEnv (kx : Nat) (hx : Int) (n : Nat) (q : Bytes) : Bytes :=
  ptrBytes kx hx ++ ((u64Bytes n).toList ++ q)

/-- Eight bytes. -/
theorem Bytes.eight {l : Bytes} (h : l.length = 8) : ∃ a b c d e f g i, l = [a, b, c, d, e, f, g, i] := by
  match l, h with
  | [a, b, c, d, e, f, g, i], _ => exact ⟨a, b, c, d, e, f, g, i, rfl⟩

theorem Bytes.eightArray {d : Array (AbstractByte BasicProvenance)} (h : d.size = 8) :
    ∃ a b c d' e f g i, d = #[a, b, c, d', e, f, g, i] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [a, b, c, d', e, f, g, i], _ => exact ⟨a, b, c, d', e, f, g, i, rfl⟩

end MiniRust.Library
