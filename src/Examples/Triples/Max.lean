import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0

/-- `print(max(3, 7))`: a call, a comparison and a `Switch`; prints `7`. -/
theorem max_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = "7\n")
      (interp BasicMemory () fuel maxProg o) := by
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat minirust_step

end MiniRust.Examples
