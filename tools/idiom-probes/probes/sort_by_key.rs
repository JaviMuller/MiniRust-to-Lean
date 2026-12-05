#![allow(unused)]
fn main() {
let mut v = vec![(3i64,1u8),(1,2)]; v.sort_by_key(|p| p.0); assert!(v[0].0==1);
}
