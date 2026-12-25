//! `str::contains::<char>` as VerificationGym's translations call it (`"AEIOU".contains(c)`), for the bundles of
//! `src/MiniRustLean/Library/Str/Contains.lean`, as `int3.rs`. `main` only has to reach the function; what it computes does
//! not matter.
use std::hint::black_box;

fn main() {
    let c: char = black_box('a');
    black_box("aeiou".contains(c));
}
