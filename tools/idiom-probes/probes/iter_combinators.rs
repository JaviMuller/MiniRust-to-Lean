#![allow(unused)]
fn main() {
let v=vec![1i64,5,3]; assert!(*v.iter().max().unwrap()==5); assert!(v.iter().sum::<i64>()==9); let w:Vec<i64>=v.iter().rev().zip(v.iter()).map(|(a,b)|a*b).filter(|x|*x>0).collect(); assert!(w.len()==3); assert!(v.windows(2).count()==2); assert!(v.iter().position(|x|*x==3)==Some(2));
}
