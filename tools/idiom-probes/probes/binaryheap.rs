#![allow(unused)]
fn main() {
use std::collections::BinaryHeap; let mut h=BinaryHeap::new(); h.push(3i64); h.push(5); h.push(1); assert!(h.pop()==Some(5));
}
