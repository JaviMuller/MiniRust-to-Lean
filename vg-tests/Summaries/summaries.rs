//! One program with the library functions whose summaries take the code of several functions as separate conditions, at both 64-bit integer types.
//! The `.lean` files here apply each summary to it. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn contains_i64(s: &[i64], x: i64) -> bool {
    s.contains(&x)
}

fn contains_u64(s: &[u64], x: u64) -> bool {
    s.contains(&x)
}

fn largest_i64(s: &[i64]) -> i64 {
    *s.iter().max().unwrap()
}

fn largest_u64(s: &[u64]) -> u64 {
    *s.iter().max().unwrap()
}

fn smallest_i64(s: &[i64]) -> i64 {
    *s.iter().min().unwrap()
}

fn smallest_u64(s: &[u64]) -> u64 {
    *s.iter().min().unwrap()
}

fn largest_half_i64(s: &[i64]) -> i64 {
    s.iter().map(|&i| i / 2).max().unwrap()
}

fn largest_half_u64(s: &[u64]) -> u64 {
    s.iter().map(|&i| i / 2).max().unwrap()
}

fn count_even(s: &[i64]) -> usize {
    s.iter().filter(|&&x| x % 2 == 0).count()
}

fn sum_half_i64(s: &[i64]) -> i64 {
    s.iter().map(|&i| i / 2).sum()
}

fn sum_half_u64(s: &[u64]) -> u64 {
    s.iter().map(|&i| i / 2).sum()
}

fn sum_capped(n: usize, c: usize) -> usize {
    (0..n).map(|i| if i < c { i } else { c }).sum()
}

fn sum_to(n: u64) -> u64 {
    (1..n).sum()
}

fn squares(n: usize) -> Vec<usize> {
    (0..n).map(|i| i * i).collect()
}

fn halves(s: &[i64]) -> Vec<i64> {
    s.iter().map(|&i| i / 2).collect()
}

fn every(a: i64, b: i64, k: usize) -> Vec<i64> {
    (a..b).step_by(k).collect()
}

fn down(a: i64, b: i64, k: usize) -> Vec<i64> {
    (a..=b).rev().step_by(k).collect()
}

fn below(s: &[i64], c: i64) -> Vec<i64> {
    s.iter().copied().filter(|x| *x < c).collect()
}

fn main() {
    let (s, u) = ([1i64, -2, 3], [1u64, 2, 3]);
    print(contains_i64(&s, 3) as i64 + contains_u64(&u, 3) as i64);
    print(largest_i64(&s) + largest_u64(&u) as i64 + smallest_i64(&s) + smallest_u64(&u) as i64);
    print(largest_half_i64(&s) + largest_half_u64(&u) as i64 + count_even(&s) as i64);
    print(sum_half_i64(&s) + sum_half_u64(&u) as i64 + sum_capped(5, 3) as i64 + sum_to(4) as i64);
    print(squares(4).len() + halves(&s).len() + every(1, 9, 3).len() + down(1, 9, 3).len() + below(&s, 2).len());
}
