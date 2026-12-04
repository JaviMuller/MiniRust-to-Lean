import Examples.Triples.Print42
import Examples.Triples.Max
import Examples.Triples.UncheckedAdd
import Examples.Triples.CheckedAdd
import Examples.Triples.Count
import Examples.Triples.Factorial
import Examples.Triples.Fibonacci
import Examples.Triples.Max3
import Examples.Triples.Swap
import Examples.Triples.Point
import Examples.Triples.Option
import Examples.Triples.Heap
import Examples.Triples.FrozenWrite
import Examples.Triples.SumTo
import Examples.Triples.MaxTwice
import Examples.Triples.Int2Ptr

/-!
# Example triples (plan steps 1–2)

Each theorem is stated for every fuel and every oracle (the oracle resolves allocation addresses
and thread choices): the run either has no result (`outOfFuel`, or `noBehavior` for an invalid
oracle answer) or satisfies the postcondition.

The proofs go through the program logic of `MiniRustLean.Proof.Exec`, never through the fuel:
`partialCorrect_of_init` runs `Machine.init`, then `minirust_step` takes one `Machine.step` at a
time (`Leads.step`), with every oracle answer generalised to a variable `a_k` whose validity
condition (range, alignment, no overlap) is a hypothesis.

`SumTo` and `MaxTwice` use function summaries (`MiniRustLean.Proof.Call`): a callee proved once
(`sumTo_summary` by induction, `max_summary`) and applied at each call by `minirust_call`.
-/

