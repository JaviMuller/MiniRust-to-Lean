import MiniRustStd.Bundles.Slice
import MiniRustStd.Bundles.VecGrow
import MiniRustStd.Bundles.Iter

/-!
# Bundles: `concat` of a slice of slices or `Vec`s

The bodies that the summaries in `MiniRustStd/Concat/` are about, cut out of `rust/concat.json` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `<[V] as Concat<T>>::concat(&self)`; the sum of the lengths, `V::borrow` and `Vec::extend_from_slice` are left open.
minirust_generic_library SliceConcat from "../rust/concat.json" fn 40 also 44, 48, 52, 59, 63, 67 uses SliceIter, IterMap, VecWithCapacity, SliceIntoIter, SliceIterNext leaving 71, 75, 76, 5

-- `<&[T] as Borrow<[T]>>::borrow(&self)`
minirust_generic_library SliceRefBorrow from "../rust/concat.json" fn 75 also 88, 101, 114

-- `<Vec<T> as Borrow<[T]>>::borrow(&self)`, with `Vec::index(..)` and `<[T]>::index(..)`
minirust_generic_library VecBorrow from "../rust/concat.json" fn 132 also 142, 152 uses VecDeref

-- the closure of `concat`'s sum: `|slice| slice.borrow().len()`; `V::borrow` is left open
minirust_generic_library ConcatLen from "../rust/concat.json" fn 579 also 604, 611, 618, 632, 635, 638 uses SliceLen leaving 75

end MiniRust.Library
