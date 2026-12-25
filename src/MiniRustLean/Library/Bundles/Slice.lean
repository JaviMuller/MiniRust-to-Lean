import MiniRustLean.Library.Bundles.Basic

/-!
# The bundles of slices, their iterator and ranges

The functions of `<[T]>`, `slice::Iter<T>`, `Range<T>` and `RangeInclusive<T>` that VerificationGym's translations call, generic
in the element type like `Library/Bundles/Vec.lean`, over the dump `rust/vec5.json`. Their summaries: `Library/Slice/Basic.lean`,
`Slice/IterNext.lean`, `Iter/RangeIntoIter.lean`, `Iter/RangeNextInt.lean`, `Iter/RangeInclusiveNext.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `<[T]>::len(&self)`, `<[T]>::is_empty(&self)`.
minirust_generic_library SliceLen from "../rust/vec5.json" fn 36 also 61, 86
minirust_generic_library SliceIsEmpty from "../rust/vec5.json" fn 37 also 62, 87 uses SliceLen
-- `<[T]>::iter(&self)`, `<&[T] as IntoIterator>::into_iter(self)`.
minirust_generic_library SliceIter from "../rust/vec5.json" fn 38 also 63, 88 uses SliceLen
minirust_generic_library SliceIntoIter from "../rust/vec5.json" fn 41 also 66, 91 uses SliceIter
-- `<slice::Iter<T> as Iterator>::next(&mut self)`.
minirust_generic_library SliceIterNext from "../rust/vec5.json" fn 40 also 65, 90
-- `<I as IntoIterator>::into_iter(self)` of an iterator: the identity.
minirust_generic_library IterIntoIter from "../rust/vec5.json" fn 4 also 7, 28, 39
-- `<[T] as Index<..>>::index`, `<[T] as IndexMut<..>>::index_mut` by `a..b`, `..b`, `a..`.
minirust_generic_library SliceIndexRange from "../rust/vec5.json" fn 44 also 69, 94
minirust_generic_library SliceIndexRangeTo from "../rust/vec5.json" fn 45 also 70, 95
minirust_generic_library SliceIndexRangeFrom from "../rust/vec5.json" fn 46 also 71, 96
minirust_generic_library SliceIndexMutRange from "../rust/vec5.json" fn 47 also 72, 97
minirust_generic_library SliceIndexMutRangeTo from "../rust/vec5.json" fn 48 also 73, 98
minirust_generic_library SliceIndexMutRangeFrom from "../rust/vec5.json" fn 49 also 74, 99
-- `<Range<T> as Iterator>::next(&mut self)`.
minirust_library RangeNextI64 from "../rust/vec5.json" fn 13
minirust_library RangeNextU64 from "../rust/vec5.json" fn 21
minirust_library RangeNextI32 from "../rust/vec5.json" fn 29
-- `RangeInclusive::<T>::new(start, end)`, `<RangeInclusive<T> as Iterator>::next(&mut self)`.
minirust_generic_library RangeInclusiveNew from "../rust/vec5.json" fn 6 also 14, 22
minirust_library RangeInclusiveNext from "../rust/vec5.json" fn 8
minirust_library RangeInclusiveNextU64 from "../rust/vec5.json" fn 24

end MiniRust.Library
