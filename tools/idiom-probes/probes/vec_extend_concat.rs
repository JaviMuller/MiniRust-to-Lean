#![allow(unused)]
fn main() {
let mut v=vec![1i64]; v.extend_from_slice(&[2,3]); v.extend(vec![4]); let w=[v.clone(),vec![5]].concat(); assert!(w.len()==5); let s=v.split_at(1); assert!(s.0.len()==1);
}
