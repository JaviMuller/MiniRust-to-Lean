import MiniRustStd.Bundles.Basic

/-!
# The bundle of `Option::map`

`Option::<T>::map::<U, F>` for every closure `F` without a drop, the closure left open. The reference program is `rust/optmap.rs`: payloads,
results and environments of several layouts, with a tag and with a niche.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library OptionMap from "../rust/optmap.json" fn 27 also 29, 31, 33, 34, 36, 38, 40 leaving 50

end MiniRust.Library
