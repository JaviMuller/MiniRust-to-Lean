import MiniRustStd.Bundles.VecGrow
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.Closure
import MiniRustTools.Types.DecodeFields
import MiniRustTools.Types.Tuple

/-!
# The functions of `collect::<Vec<i64>>()` over an iterator without an exact length (`next` in a loop)

`SpecFromIterNested::from_iter` takes the first element with `next`, then `Vec::extend_desugared` the others, with a capacity check before each.
The iterator's `next` and `size_hint` are left open. The reference program is `rust/next.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library ExtendNext from "../rust/next.json" fn 212 also 216 uses VecLen, SetLen, VecReserve, VecAsMutPtr, MutPtrAdd, PtrWrite leaving 151, 33
minirust_generic_library FromIterNext from "../rust/next.json" fn 122 also 127 uses CmpMax, VecWithCapacity, VecAsMutPtr, PtrWrite, SetLen, VecNew, ExtendNext leaving 151, 33
minirust_generic_library CollectNext from "../rust/next.json" fn 14 also 18 uses FromIterNext leaving 33
-- `(a..=b).rev().step_by(k)`
minirust_generic_library RangeInclusiveRev from "../rust/next.json" fn 12
minirust_generic_library RevStepBy from "../rust/next.json" fn 13
minirust_generic_library RevStepNext from "../rust/next.json" fn 151
minirust_generic_library RevStepSizeHint from "../rust/next.json" fn 33

end MiniRust.Library
