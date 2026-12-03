import MiniRustLean.Proof.Tactic
import Examples.Programs

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0

/-- `print(42)` stops normally and prints `42`. -/
theorem print42_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = "42\n")
      (interp BasicMemory () fuel print42 o) := by
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat minirust_step

end MiniRust.Examples
