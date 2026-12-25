import MiniRustLean.Library.Bundles.Slice

/-!
# The functions of `for` loops over `(a..b).rev()` and `(a..b).step_by(k)`

The bundles of `RangeLoops.lean`, one per instance for `next` and `step_by` (`usize` and `u64` call different functions). The reference program is `rust/loops.rs`.
`into_iter` of these iterators is an instance of `IterIntoIter` (`Bundles/Slice.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `<Range<T> as Iterator>::rev` and `<Rev<Range<T>> as Iterator>::next`
minirust_generic_library RangeRev from "../rust/loops.json" fn 6 also 9, 12
minirust_generic_library RevNextU64 from "../rust/loops.json" fn 8
minirust_generic_library RevNextUsize from "../rust/loops.json" fn 11
minirust_generic_library RevNextI64 from "../rust/loops.json" fn 14
-- `<Range<T> as Iterator>::step_by` and `<StepBy<Range<T>> as Iterator>::next`
minirust_generic_library RangeStepByU64 from "../rust/loops.json" fn 18
minirust_generic_library RangeStepByUsize from "../rust/loops.json" fn 15
minirust_generic_library StepNextUsize from "../rust/loops.json" fn 17
minirust_generic_library StepNextU64 from "../rust/loops.json" fn 20

end MiniRust.Library
