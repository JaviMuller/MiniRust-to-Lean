import MiniRustLean.Library.Bundles.Iter
import MiniRustLean.Library.Bundles.Slice

/-!
# `<slice::Iter<T> as Iterator>::fold` with an accumulator that has a drop

`s.iter().fold(Vec::new(), f)`: the closure `f` is left open. The reference program is `rust/foldvec.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library SliceFoldDrop from "../rust/foldvec.json" fn 15 also 12, 18 leaving 41

end MiniRust.Library
