import MiniRustTools.Bundles.Command

/-!
# Bundles: `?` and `is_some_and` on `Option<Box<T>>`

The bodies that the summaries in `MiniRustStd/` are about, cut out of the programs in `rust/` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `<Option<Box<T>> as Try>::branch(self)`.
minirust_generic_library OptBoxBranch from "../rust/box3.json" fn 14 also 20

-- `<Option<Box<T>> as FromResidual<Option<Infallible>>>::from_residual(residual)`.
minirust_generic_library OptBoxFromResidual from "../rust/box3.json" fn 15 also 21

-- `Option::<&Box<T>>::is_some_and(self, f)`, `f` a closure that captures nothing; without `f`'s body.
minirust_generic_library OptRefIsSomeAnd from "../rust/box3.json" fn 4 also 5, 9 leaving 17

end MiniRust.Library
