import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0

/-- `unchecked_add(200u8, 100)` is UB with the spec's message: never an abort, never a stop. -/
theorem uncheckedAdd_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term (.Ub "overflow in unchecked add") ∧ m.stdout = "")
      (interp BasicMemory () fuel uncheckedAdd o) := by
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat minirust_step

end MiniRust.Examples
