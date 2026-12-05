#![allow(unused)]
fn main() {
use std::cmp::{max,min,Ordering}; assert!(max(1i64,2)==2); assert!(min(1i64,2)==1); assert!(1i64.cmp(&2)==Ordering::Less); assert!(5i64.clamp(0,3)==3);
}
