#![allow(unused)]
fn main() {
let mut a=1i64; let mut b=2i64; std::mem::swap(&mut a,&mut b); let c=std::mem::replace(&mut a,5); let mut o=Some(1i64); let d=o.take(); assert!(a==5&&b==1&&c==2&&d==Some(1));
}
