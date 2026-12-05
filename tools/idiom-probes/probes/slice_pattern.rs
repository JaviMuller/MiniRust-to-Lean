#![allow(unused)]
fn main() {
fn s(x:&[i64])->i64{ match x { [] => 0, [h, rest @ ..] => *h + s(rest) } } assert!(s(&[1,2,3])==6);
}
