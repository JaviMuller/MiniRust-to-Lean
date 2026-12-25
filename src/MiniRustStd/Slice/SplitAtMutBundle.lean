import MiniRustStd.Bundles.Memory
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Types.Append
import MiniRustTools.Types.DecodeFields
import MiniRustTools.Types.SliceRef

/-!
# The body of `<[T]>::split_at_mut(m)`

The bundle of `MiniRustStd/Slice/SplitAtMut.lean`, and the lemma about a 32-byte return place.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

end MiniRust.Library
