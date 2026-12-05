#![allow(unused)]
fn main() {
let mut v=vec![1i64,1,2,3,3]; v.dedup(); v.retain(|x|*x!=2); v.reverse(); v.swap(0,1); v.insert(0,9); v.remove(1); v.truncate(2); assert!(v.contains(&9)); let c=v.clone(); assert!(c==v);
}
