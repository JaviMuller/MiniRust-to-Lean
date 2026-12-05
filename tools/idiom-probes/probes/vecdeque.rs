#![allow(unused)]
fn main() {
use std::collections::VecDeque; let mut q=VecDeque::new(); q.push_back(1i64); q.push_back(2); q.push_front(0); assert!(q.pop_front()==Some(0)); assert!(q.len()==2);
}
