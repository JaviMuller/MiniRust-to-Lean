import MiniRustStd.Bundles.Fold
import MiniRustTools.Types.SliceRef

/-!
# The functions of `<[T]>::contains`

Chunks of 8 elements by `fold`, the others by `any`; `SliceFold` leaves its closure (`ContainsEq`) open. The reference program is `rust/filter.rs`.
`T` is `i64` or `u64` (`usize`): its sign is a parameter.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library SliceFromRawParts from "../rust/filter.json" fn 181 also 193 leaving 85
minirust_generic_library SplitAtUnchecked from "../rust/filter.json" fn 129 also 141 uses SliceLen, SliceFromRawParts leaving 85
minirust_generic_library ChunksExactNew from "../rust/filter.json" fn 54 also 60 uses SliceLen, SplitAtUnchecked leaving 85
minirust_generic_library ChunksExactNext from "../rust/filter.json" fn 56 also 62 uses SliceLen, SplitAtUnchecked
minirust_generic_library ContainsEq from "../rust/filter.json" fn 91 also 103
minirust_generic_library ContainsAny from "../rust/filter.json" fn 59 also 66 uses SliceIterNext
minirust_generic_library SliceContains from "../rust/filter.json" fn 15 also 16 uses ChunksExactNew, ChunksExactNext, SliceIter, SliceFold, ContainsAny

end MiniRust.Library
