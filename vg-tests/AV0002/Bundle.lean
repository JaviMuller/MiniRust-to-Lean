import MiniRustLean.Library.Iter.RangeNext
import MiniRustLean.Library.Iter.RangeIntoIter
import MiniRustLean.Library.Slice.IterNext
import MiniRustLean.Library.Vec.Index
import MiniRustLean.Library.Vec.Iter
import MiniRustLean.Library.Vec.Deref
import MiniRustLean.Library.Slice.Basic
import MiniRustLean.Library.Vec.ScalarFns
import MiniRustLean.Library.Drop.Owned
import MiniRustLean.Library.Vec.FromElem
import MiniRustLean.Library.Vec.DropAny
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.TypedTuple
import MiniRustLean.Proof.SliceRef
import MiniRustLean.Library.Iter.MapForEach
import MiniRustLean.Library.Iter.CollectRange
import MiniRustLean.Frontend.Elab

/-! AV-0002: `bellman_ford` and what it calls, and the closure of its `map`, for any program that holds them. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library BF from "program.json" fn 3 uses SliceLen, SliceIter, IterIntoIter, RangeNext, VecIndex, VecIndexMut, VecDeref, SliceIterNext, VecIntoIter, FromElem, DropVec leaving 16, 17
minirust_generic_library CL from "program.json" fn 411

end MiniRust.VGTest.AV0002
