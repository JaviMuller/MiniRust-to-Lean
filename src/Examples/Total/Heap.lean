import MiniRustLean.Proof.Tactic
import Examples.Programs

/-!
# `heap_total`: total correctness of the heap round trip

The program of `Examples.Triples.Heap` (`allocate`, store, load, `deallocate`), for total
correctness: for every oracle, the run ends, prints `v` and stops normally (no UB, no leak).
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem heap_total (v : Int) (hv0 : -2147483648 ≤ v) (hv : v < 2147483648) :
    TotallyCorrect BasicMemory () (heapProg v)
      (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{v}\n") := by
  refine TotallyCorrect.of_init fun o => ?_
  minirust_init_total
  repeat' minirust_step

end MiniRust.Examples
