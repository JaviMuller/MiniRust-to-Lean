//! The drop of an array `[T; N]` by value, for element types that need a drop: a loop over its elements.

extern crate intrinsics;
use intrinsics::*;

struct Node {
    v: i64,
    c: Vec<Node>,
}

fn kept<const N: usize, T>(a: [T; N]) -> i64 {
    a.len() as i64
}

fn node(v: i64) -> Node {
    Node { v, c: Vec::new() }
}

fn main() {
    let x = node(1);
    let n = kept([vec![1i64], Vec::new()])
        + kept([vec![1i64], Vec::new(), Vec::new()])
        + kept([Box::new(1i64), Box::new(x.v)])
        + kept([node(1), node(2), node(3), x]);
    print(n);
}
