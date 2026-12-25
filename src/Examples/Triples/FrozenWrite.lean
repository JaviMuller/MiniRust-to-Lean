import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import MiniRustCore.Equations.TreeBorrows
import Examples.Programs

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0

/-- Under Tree Borrows (`--minirust-tree-borrows`), writing through a raw pointer made from a
shared reference is UB: the reference's node is `Frozen`, and the write is a local write to it.
(Under the basic model the same program stops normally.) -/
theorem frozenWrite_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term (.Ub "Tree Borrows: local write of Frozen reference") ∧
        m.stdout = "")
      (interp TreeBorrowsMemory {} fuel frozenWrite o) := by
  refine partialCorrect_of_init (M := TreeBorrowsMemory) ?_ fuel
  minirust_init
  repeat minirust_step

end MiniRust.Examples
