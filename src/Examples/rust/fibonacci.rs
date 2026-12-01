extern crate intrinsics;
use intrinsics::*;

/// The `n`-th Fibonacci number (`fib(0) = 0`, `fib(1) = 1`), by dynamic programming in constant
/// space: only the last two values are kept (`a = fib(i - 1)`, `b = fib(i)`). The loop never
/// computes past `fib(n)`, so it cannot overflow when the result fits in a `u64` (`n <= 93`).
fn fibonacci(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let mut a: u64 = 0;
    let mut b: u64 = 1;
    let mut i: u64 = 1;
    while i < n {
        let t = a + b;
        a = b;
        b = t;
        i += 1;
    }
    b
}

fn main() {
    print(fibonacci(50));
}
