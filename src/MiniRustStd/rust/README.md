# The programs the bundles are taken from

Each `X.rs` calls some functions of `std`. `X.json` is its translation, which holds the bodies of everything it calls, and `X.names` the
Rust name of each function number. A bundle names a function of a dump, or several instances of a generic one: `minirust_generic_library VecNew from "../rust/vec3.json" fn 7 also 27, 47` (`MiniRustStd/Bundles/`).
The same function has the same body in every program, so what is proved about a bundle holds for every program that contains it.

| Program | What it calls |
| --- | --- |
| `lib` | the allocator, `Box`, `Option<Box<_>>`, `Vec<i64>` with its growth, `Range::next` |
| `box2`, `box3`, `box4` | `Box<T>` and `Option<Box<T>>` for other payloads; `?` and `is_some_and`; `mem::drop::<T>` |
| `swap` | `mem::swap` |
| `drop`, `enum` | drops of arrays; of enums whose variants own memory |
| `vec2`, `vec3`, `vec6` | `vec![x; n]`; `Vec<T>` for elements of several sizes; `clone` and `is_zero` of scalars |
| `vec4`, `vec9`, `vec11` | `Vec`s whose elements own memory: drops; `insert` and `remove`; `vec![a, ..]` and `clone` |
| `vec7`, `vec8`, `vec10` | `insert`, `remove`, `pop`; the same for alignment 1; `to_vec` and `clone` for alignment 1 |
| `ext` | `extend`, `extend_from_slice` |
| `concat` | `[a, b].concat()` of slices and of `Vec`s |
| `vec5`, `slice2`, `position` | slices, their iterators and `for` loops; `split_first`, `==`; `iter().position(p)` |
| `iter`, `next`, `step`, `loops` | `map(f).collect()`; `collect` of iterators without an exact length; ranges with a step; `for` over `rev` and `step_by` |
| `fold`, `foldvec`, `pushnew` | `fold`, `max`, `min`, `sum`, `count`; folds into a `Vec`; the closure that appends new elements |
| `filter`, `copied` | `filter`, `contains`; `copied().filter(f).collect()` |
| `ints` | `map(f).max()` and `collect` of an iterator without an exact length, for `i64` and for `u64` |
| `int`, `int2`, `int3` | integer methods, comparisons, conversions, `Option`s of integers |
| `str`, `vec12` | `str::contains`; `chars().collect()` |
| `rc`, `rc2`, `rc3`, `rc4` | `Rc<RefCell<_>>` and `Weak`: one node type per layout in VerificationGym's translations; the small functions |

To regenerate one (from this folder; `MINIMIZE_FN_NAMES` writes the names):

```bash
MINIMIZE_FN_NAMES=$PWD/lib.names ../../../../scripts/minimize.sh --minimize-dump=json lib.rs > lib.json
```

A change of a program can renumber its functions, so new functions go into a new program. Lake does not see a changed `.json`: `touch` the
module that names it. The names of closures contain line numbers of the `.rs` file: keep the lines of an existing file where they are.
