import MiniRustLean.Proof.Fuel
import Examples.Programs

/-!
# Step-1 example triples

Each theorem is stated for every fuel and every oracle (the oracle resolves allocation addresses
and thread choices): the run either has no result (`outOfFuel`, or `noBehavior` for an invalid
oracle answer) or satisfies the postcondition. The proofs symbolically execute the program with
`minirust_exec` for fuel `≥ N` (`N` = the number of steps of the program) and extend to all
fuel with fuel monotonicity (`PartialCorrect.of_add`).

These are proved by raw unfolding; plan step 2 re-proves them through the WP layer and adds
`max_spec` (25 steps) and `checkedAdd_spec` (17 steps), which are too slow this way.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0

/-- `print(42)` stops normally and prints `42`. -/
theorem print42_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = "42\n")
      (interp fuel print42 o) := by
  refine PartialCorrect.of_add 8 (fun fuel => ?_) fuel
  rw [partialCorrect_interp]
  minirust_exec

/-- `unchecked_add(200u8, 100)` is UB with the spec's message: never an abort, never a stop. -/
theorem uncheckedAdd_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term (.Ub "overflow in unchecked add") ∧ m.stdout = "")
      (interp fuel uncheckedAdd o) := by
  refine PartialCorrect.of_add 11 (fun fuel => ?_) fuel
  rw [partialCorrect_interp]
  minirust_exec

end MiniRust.Examples
