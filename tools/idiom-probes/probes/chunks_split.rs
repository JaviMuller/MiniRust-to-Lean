#![allow(unused)]
fn main() {
let v=[1i64,2,3,4,5]; assert!(v.chunks(2).count()==3); let p:Vec<&[i64]>=v.split(|x|*x==3).collect(); assert!(p.len()==2);
}
