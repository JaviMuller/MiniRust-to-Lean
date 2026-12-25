import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Triples.Max3
import MiniRustCore.Values.IntRange

/-!
# `max3_total`: total correctness of `max_3` (no loop)

The program of `Examples.Triples.Max3`, stated for total correctness (`MiniRustCore/Logic/Total.lean`): for
every oracle, the run ends (within some fuel, and then with every larger fuel) and prints the
greatest of `a`, `b`, `c`. Straight-line code: the same symbolic execution as `max3_spec`, with
`Reaches` goals instead of `Leads` goals.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem max3_total (a b c : Int)
    (ha : I32 a) (hb : I32 b)
    (hc : I32 c) :
    TotallyCorrect BasicMemory () (max3Prog a b c)
      (fun r m => r = .term .MachineStop ∧ PrintsMax3 a b c m.stdout) := by
  obtain ⟨ha0, ha⟩ := I32.bounds ha
  obtain ⟨hb0, hb⟩ := I32.bounds hb
  obtain ⟨hc0, hc⟩ := I32.bounds hc
  refine TotallyCorrect.of_init fun o => ?_
  minirust_init_total
  repeat' minirust_step
  all_goals
    unfold PrintsMax3
    first
      | exact ⟨a, rfl, by omega, by omega, by omega, by omega⟩
      | exact ⟨b, rfl, by omega, by omega, by omega, by omega⟩
      | exact ⟨c, rfl, by omega, by omega, by omega, by omega⟩

end MiniRust.Examples
