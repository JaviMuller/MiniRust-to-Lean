#![allow(unused)]
fn main() {
let a=i64::MAX; assert!(a.checked_add(1).is_none()); assert!(a.saturating_add(1)==a); assert!(a.wrapping_add(1)==i64::MIN); assert!(3i64.pow(3)==27); assert!((-7i64).rem_euclid(3)==2); assert!((-7i64).abs()==7); assert!(7i64.div_euclid(2)==3);
}
