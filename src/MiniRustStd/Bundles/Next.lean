import MiniRustStd.Bundles.VecGrow
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.Closure
import MiniRustTools.Types.DecodeFields
import MiniRustTools.Types.Tuple

/-!
# The functions of `collect::<Vec<T>>()`, `T` a 64-bit integer type, over an iterator without an exact length (`next` in a loop)

`SpecFromIterNested::from_iter` takes the first element with `next`, then `Vec::extend_desugared` the others, with a capacity check before each.
The iterator's `next` and `size_hint` are left open. The reference programs are `rust/ints.rs` (both signs) and `rust/next.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library ExtendNext from "../rust/ints.json" fn 222 also 226, 233 uses VecLen, SetLen, VecReserve, VecAsMutPtr, MutPtrAdd, PtrWrite leaving 158, 37
minirust_generic_library FromIterNext from "../rust/ints.json" fn 123 also 128, 133 uses CmpMax, VecWithCapacity, VecAsMutPtr, PtrWrite, SetLen, VecNew, ExtendNext leaving 158, 37
minirust_generic_library CollectNext from "../rust/ints.json" fn 14 also 18, 22 uses FromIterNext leaving 37
-- `(a..=b).rev().step_by(k)`
minirust_generic_library RangeInclusiveRev from "../rust/next.json" fn 12
minirust_generic_library RevStepBy from "../rust/next.json" fn 13
minirust_generic_library RevStepNext from "../rust/next.json" fn 151
minirust_generic_library RevStepSizeHint from "../rust/next.json" fn 33

end MiniRust.Library
