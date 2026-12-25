import MiniRustTools.Bundles.Command

/-!
# Bundles: arrays, slices, `mem::drop`

The bodies that the summaries in `MiniRustStd/` are about, cut out of the programs in `rust/` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `drop_in_place::<[T; N]>`, without `drop_in_place::<T>`.
minirust_generic_library DropArray from "../rust/drop.json" fn 19 also 20, 22, 24 leaving 12

-- `mem::drop::<T>(x)`, without the drop glue of `T`.
minirust_generic_library MemDrop from "../rust/box4.json" fn 3 also 4 leaving 6

-- `drop_in_place::<[T]>` of elements that need a drop, without `drop_in_place::<T>`.
minirust_generic_library DropSlice from "../rust/vec4.json" fn 106 also 109 leaving 25

end MiniRust.Library
