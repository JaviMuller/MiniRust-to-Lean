import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs
import MiniRustCore.Values.IntRange

/-!
# `heap_spec`: a heap allocation (step-4 benchmark: heap)

`rust/heap.rs`: `fn heap_roundtrip(v: i32) -> i32` allocates 4 bytes with the `allocate`
intrinsic, stores `v` through a raw pointer, reads it back and frees the allocation; `main`
prints the result. Exercises the allocation intrinsics, raw-pointer casts and the leak check.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **The heap round trip returns its argument**: for all `i32` values `v`, the program prints
`v` and stops normally (in particular: no UB and no memory leak), for all fuel and all
oracles. -/
theorem heap_spec (fuel : Nat) (o : Oracle) (v : Int)
    (hv : I32 v) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{v}\n")
      (interp BasicMemory () fuel (heapProg v) o) := by
  obtain ⟨hv0, hv⟩ := I32.bounds hv
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  repeat' minirust_step

end MiniRust.Examples
