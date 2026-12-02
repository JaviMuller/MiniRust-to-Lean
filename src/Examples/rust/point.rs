extern crate intrinsics;
use intrinsics::*;

struct Point {
    x: i32,
    y: i32,
}

/// Mirrors a point on the diagonal: a struct passed and returned by value.
fn transpose(p: Point) -> Point {
    Point { x: p.y, y: p.x }
}

fn main() {
    let p = transpose(Point { x: 1001, y: 1002 });
    print(p.x);
    print(p.y);
}
