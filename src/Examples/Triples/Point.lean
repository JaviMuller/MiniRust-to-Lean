import MiniRustLean.Proof.Tactic
import Examples.Programs

/-!
# `point_spec`: a struct by value (step-4 benchmark: structs)

`rust/point.rs`: `fn transpose(p: Point) -> Point` with `struct Point { x: i32, y: i32 }`; `main`
transposes `Point { x, y }` and prints both fields. Exercises tuple (struct) values, field places
and in-place argument passing.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **`transpose` swaps the fields**: for all `i32` values `x`, `y`, the program prints `y`, then
`x`, and stops normally, for all fuel and all oracles. -/
theorem point_spec (fuel : Nat) (o : Oracle) (x y : Int)
    (hx0 : -2147483648 ≤ x) (hx : x < 2147483648) (hy0 : -2147483648 ≤ y) (hy : y < 2147483648) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{y}\n{x}\n")
      (interp BasicMemory () fuel (pointProg x y) o) := by
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat' minirust_step
  all_goals simp only [String.append_assoc]

end MiniRust.Examples
