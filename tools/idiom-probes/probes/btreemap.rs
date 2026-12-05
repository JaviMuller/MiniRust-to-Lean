#![allow(unused)]
fn main() {
use std::collections::BTreeMap; let mut m=BTreeMap::new(); m.insert(3i64,1i64); m.insert(1,2); assert!(m.get(&1)==Some(&2)); assert!(*m.keys().next().unwrap()==1);
}
