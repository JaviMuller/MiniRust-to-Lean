import MiniRustLean.Library.Bundles.Iter
import MiniRustLean.Library.Bundles.Slice

/-!
# The functions of `s.iter().copied().filter(f)`

`next` of the filter runs through `find` and two `try_fold`s down to the loop over `slice::Iter::next`; only the predicate `f`
is left open. The reference program is `rust/copied.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `Iterator::copied` and `Iterator::filter`
minirust_generic_library IterCopied from "../rust/copied.json" fn 7
minirust_generic_library IterFilter from "../rust/copied.json" fn 8 also 10, 12
-- the loop of `next`: `<slice::Iter<i64> as Iterator>::try_fold` with the closures of `copied` and `find` around the predicate
minirust_generic_library FilterTryFold from "../rust/copied.json" fn 198 also 206, 208 uses SliceIterNext leaving 389
-- `<Filter<Copied<slice::Iter<i64>>, F> as Iterator>::{next, size_hint}`
minirust_generic_library FilterNext from "../rust/copied.json" fn 83 also 91, 93 uses FilterTryFold
minirust_generic_library FilterSizeHint from "../rust/copied.json" fn 19 also 25, 29 uses SliceSizeHint

end MiniRust.Library
