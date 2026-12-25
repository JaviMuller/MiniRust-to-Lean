//! Folds over slices and ranges, for the bundles of `src/MiniRustLean/Library/Bundles/Fold.lean`: `fold`, `max`, `min`, `sum`,
//! `filter().count()` and `position`, for closures that capture nothing, one reference and three, and elements of different kinds,
//! sizes and alignments. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn fold_none(s: &[i64]) -> i64 {
    s.iter().fold(0, |a, &b| if a >= b { a } else { b })
}

fn fold_one(s: &[u16], c: usize) -> usize {
    s.iter().fold(0, |a, &b| if b == 3 { a } else { c })
}

fn fold_three(s: &[Option<i64>], a: i64, b: i64, c: i64) -> i64 {
    s.iter().fold(0, |x, &y| if y == Some(a) { x } else if x == b { b } else { c })
}

fn max_i64(s: &[i64]) -> i64 {
    *s.iter().max().unwrap()
}

fn max_u16(s: &[u16]) -> u16 {
    *s.iter().max().unwrap()
}

fn min_i64(s: &[i64]) -> i64 {
    *s.iter().min().unwrap()
}

fn min_u16(s: &[u16]) -> u16 {
    *s.iter().min().unwrap()
}

fn map_max(s: &[i64]) -> i64 {
    s.iter().map(|&i| -i).max().unwrap()
}

fn map_max_one(s: &[u16], c: i64) -> i64 {
    s.iter().map(|&i| if i == 3 { c } else { 1 }).max().unwrap()
}

fn map_sum(s: &[i64]) -> i64 {
    s.iter().map(|i| i.abs()).sum::<i64>()
}

fn map_sum_one(s: &[u16], c: usize) -> usize {
    s.iter().map(|&i| if i == 3 { c } else { 1 }).sum::<usize>()
}

fn count_none(s: &[i64]) -> usize {
    s.iter().filter(|&&x| x < 0).count()
}

fn count_one(s: &[u16], c: u16) -> usize {
    s.iter().filter(|&&x| x < c).count()
}

fn sum_range(n: u64) -> u64 {
    (0..n + 1).sum()
}

fn sum_range_usize(n: usize) -> usize {
    (0..n + 1).sum()
}

fn map_sum_range(n: u64) -> u64 {
    (0..n + 1).map(|i| i % 3 + (n - i)).sum()
}

fn map_sum_range_usize(n: usize) -> usize {
    (0..n + 1).map(|i| i % 3).sum()
}

fn position_none(s: &[u16]) -> Option<usize> {
    s.iter().position(|&x| x == 2)
}

fn position_one(s: &[i64], c: i64) -> Option<usize> {
    s.iter().position(|&x| x == c)
}

fn main() {
    let v = [1i64, 2, 3];
    let w = [1u16, 2, 3];
    let mut n = fold_none(&v) + fold_three(&[None, Some(3)], 3, 4, 5);
    n += fold_one(&w, 4) as i64;
    n += max_i64(&v) + max_u16(&w) as i64;
    n += min_i64(&v) + min_u16(&w) as i64;
    n += map_max(&v) + map_max_one(&w, 4);
    n += map_sum(&v) + map_sum_one(&w, 4) as i64;
    n += (count_none(&v) + count_one(&w, 3)) as i64;
    n += (sum_range(3) + map_sum_range(3)) as i64;
    n += (sum_range_usize(3) + map_sum_range_usize(3)) as i64;
    n += (position_none(&w).unwrap() + position_one(&v, 3).unwrap()) as i64;
    print(n);
}
