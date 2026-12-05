#![allow(unused)]
fn main() {
use std::collections::BTreeSet; let mut m=BTreeSet::new(); m.insert(3i64); m.insert(1); assert!(m.contains(&1));
}
