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

end MiniRust.Examples
