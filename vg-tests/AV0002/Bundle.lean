import MiniRustStd.Iter.RangeNext
import MiniRustStd.Iter.RangeIntoIter
import MiniRustStd.Slice.IterNext
import MiniRustStd.Vec.Index
import MiniRustStd.Vec.Iter
import MiniRustStd.Vec.Deref
import MiniRustStd.Slice.Basic
import MiniRustStd.Vec.ScalarFns
import MiniRustStd.Drop.Owned
import MiniRustStd.Vec.FromElem
import MiniRustStd.Vec.DropAny
import MiniRustTools.Calls.Basic
import MiniRustTools.Calls.Walk
import MiniRustTools.Types.Append
import MiniRustTools.Types.Tuple
import MiniRustTools.Types.SliceRef
import MiniRustStd.Iter.MapForEach
import MiniRustStd.Iter.CollectRange
import MiniRustCore.Start.Program

/-! AV-0002: `bellman_ford` and what it calls, and the closure of its `map`, for any program that holds them. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library BF from "program.json" fn 3 uses SliceLen, SliceIter, IterIntoIter, RangeNext, VecIndex, VecIndexMut, VecDeref, SliceIterNext, VecIntoIter, FromElem, DropVec leaving 16, 17
minirust_generic_library CL from "program.json" fn 411

end MiniRust.VGTest.AV0002
