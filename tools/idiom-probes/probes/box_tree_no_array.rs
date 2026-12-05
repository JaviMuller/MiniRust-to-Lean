#![allow(unused)]
fn main() {
enum T{L,N(Box<T>,i64,Box<T>)} fn ins(t:T,x:i64)->T{match t{T::L=>T::N(Box::new(T::L),x,Box::new(T::L)),T::N(l,v,r)=> if x<v {T::N(Box::new(ins(*l,x)),v,r)} else {T::N(l,v,Box::new(ins(*r,x)))}}} fn sz(t:&T)->i64{match t{T::L=>0,T::N(l,_,r)=>1+sz(l)+sz(r)}} let mut t=T::L; let xs=vec![3i64,1,2]; for i in xs.iter(){t=ins(t,*i);} assert!(sz(&t)==3);
}
