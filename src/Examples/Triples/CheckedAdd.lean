import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `200u8 + 100` with overflow checks panics: the outcome is `Abort`, never UB. -/
theorem checkedAdd_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term .Abort ∧ m.stdout = "")
      (interp BasicMemory () fuel checkedAdd o) := by
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat minirust_step

end MiniRust.Examples
