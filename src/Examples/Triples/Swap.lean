import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs
import MiniRustCore.Values.IntRange

/-!
# `swap_spec`: swapping through `&mut` references (step-4 benchmark: pointers)

`rust/swap.rs`: `fn swap(x: &mut i32, y: &mut i32)` exchanges the two values through the
references; `main` swaps two locals `a`, `b` and prints both. Exercises `AddrOf`, pointer
encoding/decoding (provenance of the pointer bytes), `Deref` places and retags.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **`swap` exchanges the values**: for all `i32` values `a`, `b`, the program prints `b`, then
`a`, and stops normally, for all fuel and all oracles. -/
theorem swap_spec (fuel : Nat) (o : Oracle) (a b : Int)
    (ha : I32 a) (hb : I32 b) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{b}\n{a}\n")
      (interp BasicMemory () fuel (swapProg a b) o) := by
  obtain ⟨ha0, ha⟩ := I32.bounds ha
  obtain ⟨hb0, hb⟩ := I32.bounds hb
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat' minirust_step
  simp only [String.append_assoc]

end MiniRust.Examples
