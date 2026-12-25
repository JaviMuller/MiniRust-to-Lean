import MiniRustStd.Bundles.VecGrow
import MiniRustStd.Bundles.Vec
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.Closure
import MiniRustTools.Types.DecodeFields
import MiniRustTools.Types.Tuple

/-!
# `<slice::Iter<T> as Iterator>::fold` with an accumulator that has a drop

`s.iter().fold(Vec::new(), f)`: the closure `f` is left open. The reference program is `rust/foldvec.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library SliceFoldDrop from "../rust/foldvec.json" fn 15 also 12, 18 leaving 41

-- `|mut acc, &x| if acc.contains(&x) { acc } else { acc.push(x); acc }`; `contains` is left open.
minirust_generic_library PushNew from "../rust/pushnew.json" fn 16 uses VecDeref, VecPush leaving 31, 3

end MiniRust.Library
