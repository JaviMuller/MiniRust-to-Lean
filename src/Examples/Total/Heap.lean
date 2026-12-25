import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs
import MiniRustCore.Values.IntRange

/-!
# `heap_total`: total correctness of the heap round trip

The program of `Examples.Triples.Heap` (`allocate`, store, load, `deallocate`), for total
correctness: for every oracle, the run ends, prints `v` and stops normally (no UB, no leak).
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem heap_total (v : Int) (hv : I32 v) :
    TotallyCorrect BasicMemory () (heapProg v)
      (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{v}\n") := by
  obtain ⟨hv0, hv⟩ := I32.bounds hv
  refine TotallyCorrect.of_init fun o => ?_
  minirust_init_total
  repeat' minirust_step

end MiniRust.Examples
