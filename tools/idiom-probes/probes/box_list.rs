#![allow(unused)]
fn main() {
struct N{v:i64,next:Option<Box<N>>} let mut l: Option<Box<N>> = None; for i in 0..3 { l = Some(Box::new(N{v:i,next:l.take()})); } let mut s=0; let mut c=&l; while let Some(n)=c { s+=n.v; c=&n.next; } assert!(s==3);
}
