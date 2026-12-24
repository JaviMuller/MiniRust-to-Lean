//! `s.chars().collect::<Vec<char>>()`: the decoding of a string's bytes, and the loop that pushes the characters into a growing `Vec`.

extern crate intrinsics;
use intrinsics::*;

fn main() {
    let v: Vec<char> = "placeholder".chars().collect();
    print(v.len() as i64);
}
