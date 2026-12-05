#![allow(unused)]
fn main() {
let mut v=Vec::with_capacity(4); v.push(1i64); assert!(v.pop()==Some(1)); assert!(v.is_empty()); assert!(v.first().is_none() && v.last().is_none());
}
