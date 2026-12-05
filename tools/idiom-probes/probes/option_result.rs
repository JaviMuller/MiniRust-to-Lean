#![allow(unused)]
fn main() {
fn f(x:i64)->Result<i64,String>{ if x>0 {Ok(x)} else {Err(String::from("neg"))} } let r=f(1).and_then(|x| f(x-1)); assert!(r.is_err()); let o:Option<i64>=Some(2).map(|x|x*2); assert!(o.unwrap_or(0)==4); assert!(f(3).expect("pos")==3);
}
