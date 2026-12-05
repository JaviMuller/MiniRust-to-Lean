#![allow(unused)]
fn main() {
trait S{fn a(&self)->i64;} struct P(i64); impl S for P{fn a(&self)->i64{self.0}} fn t<T:S>(x:&T)->i64{x.a()} let v:Vec<Box<dyn S>>=vec![Box::new(P(1)),Box::new(P(2))]; assert!(v.iter().map(|b|b.a()).sum::<i64>()==3 && t(&P(3))==3);
}
