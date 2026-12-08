import MiniRustLean.Frontend.Elab

/-!
# Example programs

Each program is a Rust file in `rust/`, translated by `scripts/minimize.sh --minimize-dump=json`
into the `.json` next to it, and embedded here with `minirust_program`.

**Lake does not track the `.json` files** (`minirust_program` reads them while elaborating): after
regenerating one, `touch src/Examples/Programs.lean`, or `lake build` keeps the old program.
-/

namespace MiniRust.Examples

-- `rust/print42.rs`: `print(42)`.
minirust_program print42 from "rust/print42.json"
-- `rust/max.rs`: `print(max(3, 7))` with `fn max(a, b) = if a > b { a } else { b }`.
minirust_program maxProg from "rust/max.json"
-- `rust/unchecked_add.rs`: `unchecked_add(200u8, 100)`, which overflows (UB).
minirust_program uncheckedAdd from "rust/unchecked_add.json"
-- `rust/checked_add.rs`: `200u8 + 100` with overflow checks, which panics (abort).
minirust_program checkedAdd from "rust/checked_add.json"
-- `rust/count.rs`: a `while` loop counting to 10.
minirust_program count from "rust/count.json"
-- `rust/factorial.rs`: `print(factorial(20))`, `n!` with a `while` loop. `factorialProg n` is
-- the same program with `main` calling `factorial(n)`; `factorialProg 20` is the file's.
minirust_program factorialProg from "rust/factorial.json" abstracting 20 as n
-- `rust/fibonacci.rs`: `print(fibonacci(50))`, dynamic programming keeping the last two values.
-- `fibonacciProg n` calls `fibonacci(n)`; `fibonacciProg 50` is the file's.
minirust_program fibonacciProg from "rust/fibonacci.json" abstracting 50 as n
-- `rust/max3.rs`: `print(max_3(a, b, c))`, the largest of three `i32` with `if` statements.
minirust_program max3Prog from "rust/max3.json" abstracting 1001 as a, 1002 as b, 1003 as c

-- Benchmarks for the proof layer (plan step 4): one construct each that the examples above do
-- not exercise. Every input the function under study receives is abstracted.
-- `rust/swap.rs`: swaps two `i32` locals of `main` through `&mut` references, prints both.
minirust_program swapProg from "rust/swap.json" abstracting 1001 as a, 1002 as b
-- `rust/point.rs`: a struct passed and returned by value (`transpose`), prints both fields.
minirust_program pointProg from "rust/point.json" abstracting 1001 as x, 1002 as y
-- `rust/option.rs`: `match` on an `Option<i32>` (`unwrap_or`), once with `Some`, once with `None`.
minirust_program optionProg from "rust/option.json" abstracting 1001 as v, 1002 as d₁, 1003 as d₂
-- `rust/heap.rs`: stores a value in a heap allocation, reads it back, frees it.
minirust_program heapProg from "rust/heap.json" abstracting 1001 as v
-- `rust/frozen_write.rs` (Tree Borrows): a write through a raw pointer made from `&x`.
minirust_program frozenWrite from "rust/frozen_write.json"

-- Function summaries (`MiniRustLean.Proof.Call`).
-- `rust/sum_to.rs`: `print(sum_to(n))`, `sum_to` recursive (`n + sum_to(n - 1)`).
minirust_program sumToProg from "rust/sum_to.json" abstracting 100 as n
-- `rust/max_twice.rs`: `print(max(max(a, b), c))`, `max` not inlined.
minirust_program maxTwiceProg from "rust/max_twice.json" abstracting 1001 as a, 1002 as b, 1003 as c

-- Integer-to-pointer casts (`MiniRustLean.Proof.Angelic`).
-- `rust/int2ptr.rs`: exposes `&x`, casts the address back to a pointer, prints `*p`.
minirust_program int2ptrProg from "rust/int2ptr.json" abstracting 1001 as v

-- Inputs of any size (`docs/PLAN-VG-SUPPORT.md`, part C; `MiniRustLean.Proof.Slice`).
-- `rust/sum_slice.rs`: the wrapping sum of `static INPUT: &[i64]` with an index loop.
-- `Examples.Slice.SumSlice` replaces its two globals (the slice reference and the elements) by
-- those of any list `xs`.
minirust_program sumSlice0 from "rust/sum_slice.json"
-- `rust/swap_slice.rs`: VE-0185 `swap` as its algorithm (both elements read, then both written)
-- on `static mut INPUT: &mut [i64]` with indices `static I`, `J`. `Examples.Slice.SwapSlice`
-- replaces its globals (slice reference, elements, `I`, `J`) by those of any `xs`, `i`, `j`.
minirust_program swapSlice0 from "rust/swap_slice.json"
-- `rust/kadane.rs`: AV-0046 `maximum_subarray_sum` as its algorithm (Kadane, with `std::cmp::max`)
-- on `static INPUT: &[i64]`. `Examples.Slice.KadaneMax` replaces its globals by those of any `xs`.
minirust_program kadane0 from "rust/kadane.json"

end MiniRust.Examples
