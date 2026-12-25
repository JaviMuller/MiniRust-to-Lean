import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs
import MiniRustCore.Values.IntRange

/-!
# `max3_spec`: the largest of three numbers

`rust/max3.rs`: `fn max_3(a: i32, b: i32, c: i32) -> i32` with nested `if`s (`a >= b`, then
`a >= c` or `b >= c`), and `main` prints `max_3(a, b, c)`. `max3Prog a b c` is that program
with the three arguments abstracted (`Examples.Programs`).

The proof is symbolic execution only. Each comparison is stored in a `bool` local as
`Init (if b ≤ a then 1 else 0)` and read back by a `Switch`; `minirust_exec_split` splits the
proof on the condition there, so the three paths of `max_3` are executed separately.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `s` is the decimal output of the largest of `a`, `b`, `c`: one of them, and `≥` each. A
definition, so that symbolic execution leaves it alone. -/
@[irreducible] def PrintsMax3 (a b c : Int) (s : String) : Prop :=
  ∃ v : Int, s = s!"{v}\n" ∧ a ≤ v ∧ b ≤ v ∧ c ≤ v ∧ (v = a ∨ v = b ∨ v = c)

/-- **`max_3` returns the greatest of its parameters**: for all `i32` values `a`, `b`, `c`,
`print(max_3(a, b, c))` stops normally and prints a value that is `≥` each parameter and equal
to one of them, for all fuel and all oracles. -/
theorem max3_spec (fuel : Nat) (o : Oracle) (a b c : Int)
    (ha : I32 a) (hb : I32 b)
    (hc : I32 c) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ PrintsMax3 a b c m.stdout)
      (interp BasicMemory () fuel (max3Prog a b c) o) := by
  obtain ⟨ha0, ha⟩ := I32.bounds ha
  obtain ⟨hb0, hb⟩ := I32.bounds hb
  obtain ⟨hc0, hc⟩ := I32.bounds hc
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat' minirust_step
  -- one path per outcome of the two comparisons (`minirust_exec_split` splits on each stored
  -- comparison when the `Switch` reads it); the branch conditions are the hypotheses `hdata`
  all_goals
    unfold PrintsMax3
    first
      | exact ⟨a, rfl, by omega, by omega, by omega, by omega⟩
      | exact ⟨b, rfl, by omega, by omega, by omega, by omega⟩
      | exact ⟨c, rfl, by omega, by omega, by omega, by omega⟩

end MiniRust.Examples
