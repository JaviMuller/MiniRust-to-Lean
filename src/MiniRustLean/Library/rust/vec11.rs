//! `vec![a, ..]` and `Vec::<T>::clone` for element types that own memory: the drop code of a boxed array of them runs the drop of each
//! element, and `to_vec` calls `T::clone` in a loop (`vec3.rs`, `vec10.rs` have the types without drop, which are copied).

extern crate intrinsics;
use intrinsics::*;

#[derive(Clone)]
struct Node {
    v: i64,
    c: Vec<Node>,
}

fn made<T>(a: T, b: T, c: T, d: T, e: T, f: T) -> usize {
    let x = vec![a];
    let y = vec![b, c];
    let z = vec![d, e, f];
    x.len() + y.len() + z.len()
}

fn copies<T: Clone>(x: T, y: T) -> usize {
    let v = vec![x, y];
    let a = v[..].to_vec();
    let b = v.clone();
    a.len() + b.len()
}

fn node(v: i64) -> Node {
    Node { v, c: Vec::new() }
}

fn main() {
    let s = node(1).v;
    let n = made(node(1), node(2), node(3), node(4), node(5), node(6))
        + made(Box::new(s), Box::new(2i64), Box::new(3i64), Box::new(4i64), Box::new(5i64), Box::new(6i64))
        + made(vec![1i64], Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new())
        + copies(Node { v: 1, c: vec![node(2)] }, node(3))
        + copies(vec![1i64], Vec::new())
        + copies((vec![1i64], 1u64, 2u64), (Vec::new(), 3, 4))
        + copies(Some(vec![1i64]), None);
    print(n as i64);
}
