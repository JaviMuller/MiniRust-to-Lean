import MiniRustLean.Library.Bundles.Iter
import MiniRustLean.Library.Bundles.Slice

/-!
# The functions of `(a..b).step_by(k).collect::<Vec<i64>>()` and `(a..=b).rev().step_by(k).collect::<Vec<i64>>()`

`StepBy<Range<i64>>` is collected by the same `Vec` functions as `Map` (bundle `Collect`); its own functions are the ones here. The reference
program is `rust/step.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `<Range<i64> as Iterator>::{nth, size_hint}` (`next`: `RangeNextI64` of `Bundles/Slice.lean`)
minirust_generic_library RangeNthI64 from "../rust/step.json" fn 499
minirust_generic_library RangeSizeHintI64 from "../rust/step.json" fn 44
-- the drop of `for_each`'s closure around the writer of `Vec::extend_trusted`
minirust_generic_library ForEachDrop from "../rust/step.json" fn 281
-- `<StepBy<Range<i64>> as Iterator>::{for_each, size_hint}`
minirust_generic_library StepSpecFold from "../rust/step.json" fn 233 uses RangeNextI64, RangeNthI64, ExtendCall, ForEachDrop
minirust_generic_library StepForEach from "../rust/step.json" fn 152 uses StepSpecFold
minirust_generic_library StepSizeHint from "../rust/step.json" fn 14 uses RangeSizeHintI64
-- `<Range<i64> as Iterator>::step_by`
minirust_generic_library RangeStepBy from "../rust/step.json" fn 5

end MiniRust.Library
