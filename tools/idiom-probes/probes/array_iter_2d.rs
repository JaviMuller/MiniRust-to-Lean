#![allow(unused)]
fn main() {
let a=[[1i64,2],[3,4]]; let mut s=0; for r in a.iter(){ for x in r { s+=x; } } assert!(s==10);
}
