import Examples.Total.Max3
import Examples.Total.Heap
import Examples.Total.SumTo
import Examples.Total.Factorial

/-!
# Total-correctness examples (`docs/PLAN-VG-SUPPORT.md`, part B)

Each theorem is a `TotallyCorrect` statement (`MiniRustLean.Proof.Total`): for every oracle, the
run ends within some fuel (and every larger fuel) with an outcome accepted by the postcondition,
or the oracle answered outside the spec (`noBehavior`, vacuous). The proofs are the same symbolic
execution as the partial-correctness ones, on `Reaches` goals:

* `max3_total`: straight-line code.
* `heap_total`: allocation, deallocation and the leak check.
* `sumTo_total`: recursion; the total summary is proved by induction on the argument.
* `factorial_total`: a loop; the invariant is indexed by the iteration count `j` and the variant
  `n - j` decreases (`Ends.cycleEx`).
-/
