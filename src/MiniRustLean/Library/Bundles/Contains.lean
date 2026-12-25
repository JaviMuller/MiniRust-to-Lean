import MiniRustLean.Library.Bundles.Fold
import MiniRustLean.Library.Bundles.Vec
import MiniRustLean.Library.Slice.IterNext
import MiniRustLean.Library.Slice.Basic

/-!
# The functions of `<[i64]>::contains`

Chunks of 8 elements by `fold`, the others by `any`; `SliceFold` leaves its closure (`ContainsEq`) open. The reference program is `rust/filter.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library SliceFromRawParts from "../rust/filter.json" fn 181 leaving 85
minirust_generic_library SplitAtUnchecked from "../rust/filter.json" fn 129 uses SliceLen, SliceFromRawParts leaving 85
minirust_generic_library ChunksExactNew from "../rust/filter.json" fn 54 uses SliceLen, SplitAtUnchecked leaving 85
minirust_generic_library ChunksExactNext from "../rust/filter.json" fn 56 uses SliceLen, SplitAtUnchecked
minirust_generic_library ContainsEq from "../rust/filter.json" fn 91
minirust_generic_library ContainsAny from "../rust/filter.json" fn 59 uses SliceIterNext
minirust_generic_library SliceContains from "../rust/filter.json" fn 15 uses ChunksExactNew, ChunksExactNext, SliceIter, SliceFold, ContainsAny

end MiniRust.Library
