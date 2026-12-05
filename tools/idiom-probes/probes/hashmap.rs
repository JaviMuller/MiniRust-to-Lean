#![allow(unused)]
fn main() {
use std::collections::HashMap; let mut m=HashMap::new(); m.insert(3i64,1i64); assert!(m.get(&3)==Some(&1));
}
