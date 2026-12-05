#![allow(unused)]
fn main() {
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord,Hash,Default)] struct P{x:i64,y:i64} let a=P{x:1,y:2}; let b=a; assert!(a==b && a<=b && P::default().x==0);
}
