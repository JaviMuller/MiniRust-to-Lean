#![allow(unused)]
fn main() {
let mut v=vec![5i64,3,5,1]; v.sort_by(|a,b| b.cmp(a)); v.dedup(); assert!(v==vec![5,3,1]);
}
