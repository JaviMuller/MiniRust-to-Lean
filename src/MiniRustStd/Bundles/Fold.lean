import MiniRustStd.Bundles.Slice
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.Closure
import MiniRustTools.Types.DecodeFields
import MiniRustTools.Types.Tuple

/-!
# The functions of `fold`, `sum`, `max` and `min` over slices, ranges and `Map`

Every function that calls a closure, or one that depends on the iterator, is a bundle of its own that leaves the callee open; its summary takes
what that callee does as a relation (`MiniRustTools/Closures/Closure.lean`). The reference program is `rust/fold.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `<slice::Iter<T> as Iterator>::fold` and `<Range<usize> as Iterator>::fold` (`Range::next` is left open: `usize` and `u64` have different ones),
-- for an accumulator and a closure without a drop
minirust_generic_library SliceFold from "../rust/fold.json" fn 22 also 24, 26, 179, 182, 184, 185, 193, 195, 228, 230, 221, 224 leaving 61
minirust_generic_library RangeFold from "../rust/fold.json" fn 154 also 156, 201, 205 leaving 198, 199
-- `map_fold`'s closure and `<Map<I, F> as Iterator>::fold`
minirust_generic_library MapFoldCall from "../rust/fold.json" fn 244 also 246, 225, 226, 251, 252, 232, 234 leaving 267, 268
minirust_generic_library MapFold from "../rust/fold.json" fn 148 also 149, 155, 157, 188, 191, 196, 197 leaving 193
-- `<int as Sum>::sum`'s closure (`a + b`, with the overflow check) and `Iterator::sum` of a range and of a `Map`
minirust_generic_library SumCall from "../rust/fold.json" fn 199 also 203, 248, 250, 256, 260, 272, 274
minirust_generic_library RangeSum from "../rust/fold.json" fn 46 also 49 leaving 154
minirust_generic_library MapSum from "../rust/fold.json" fn 39 also 41, 48, 51, 94, 100 leaving 148
-- the closures of `max_by` and `min_by` on references and of `max_by` on values, `slice::Iter::{max, min}`
minirust_generic_library MaxByValCall from "../rust/ints.json" fn 302 also 306
minirust_generic_library MaxByCall from "../rust/fold.json" fn 215 also 216
minirust_generic_library MinByCall from "../rust/fold.json" fn 217 also 218
minirust_generic_library SliceMax from "../rust/fold.json" fn 27 also 29 uses SliceIterNext leaving 179
minirust_generic_library SliceMin from "../rust/fold.json" fn 31 also 32 uses SliceIterNext leaving 184
-- `<Map<slice::Iter, F> as Iterator>::next`, and `max` of a `Map`, with `next` and `fold` left open
minirust_generic_library MapSliceNext from "../rust/ints.json" fn 138 also 142, 146 uses SliceIterNext leaving 301
minirust_generic_library MapMax from "../rust/ints.json" fn 28 also 31, 34 leaving 138, 140
-- `count` of a `Filter`: the closure that calls the predicate, and the call of `Map::sum` (which is left open)
minirust_generic_library ToUsizeCall from "../rust/fold.json" fn 271 also 273 leaving 281
minirust_generic_library FilterCount from "../rust/fold.json" fn 43 also 45 leaving 90, 94

end MiniRust.Library
