/// The inputs: a mutable slice and two indices, all abstracted in the proof (`swapSliceProg`).
static mut INPUT: &mut [i64] = &mut [10, 20, 30];
static I: usize = 0;
static J: usize = 2;

/// VE-0185 `swap`, as its algorithm: set position `i` to the old `arr[j]` and position `j` to the
/// old `arr[i]` (both read before either is written).
fn swap(arr: &mut [i64], i: usize, j: usize) {
    let arr_j = arr[j];
    let arr_i = arr[i];
    arr[i] = arr_j;
    arr[j] = arr_i;
}

fn main() {
    let v: &mut [i64] = unsafe { &mut *INPUT };
    swap(v, I, J);
}
