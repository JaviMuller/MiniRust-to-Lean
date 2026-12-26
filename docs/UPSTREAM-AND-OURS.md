# What comes from upstream and what is ours

| Layer | From upstream, unchanged | Ours |
| --- | --- | --- |
| The semantics | MiniRust's specification (`upstream/minirust/spec`, commit `d55ab41`) | its port to Lean by hand, definition by definition (`src/MiniRustLean/{Prelude,Mem,Lang}`), and `interp` |
| Rust to MiniRust | `minimize`, which translates rustc's MIR | 24 patches (below) |
| Running a MiniRust program outside Lean | `minirun`, the oracle that `interp` is compared with | nothing |
| The compiler and `std` | the pinned nightly and its `rust-src` | nothing: programs use the real `std` |
| Tests | the six suites' sources (`tests/*/upstream`) | the exporters, manifests and the runner |
| Proofs | | the proof layer (`src/MiniRustCore`, `src/MiniRustEntry`, `src/MiniRustTools`), the summaries of `std` (`src/MiniRustStd`), the example proofs and `vg-tests/` |

`upstream/` and `tests/*/upstream/` are byte-exact copies at the commits of `PINS.toml`. Changes are patches, applied to a copy under
`build/`.

## What each tool supports

- **The specification** covers MiniRust's language: both memory models (basic and Tree Borrows), threads, locks, atomics, unwinding, trait
  objects, integer-pointer casts. It has no floats, thread-locals or coroutines. It makes formatting a run-time value UB (gap S1).
- **`interp`** runs the whole specification. `docs/DEVIATIONS.md` lists where the Lean code is written differently and why the
  results are the same.
- **`minirun`** also runs the whole specification, except integer-to-pointer casts: its library has no implementation of the angelic
  choice (`predict`) they need, so it crashes there.
- **Upstream's `minimize`** translates the core of MIR. It rejects what the specification lacks, and much that it could express: heap
  allocation through `std` (`Box`, `Vec`), `memcpy`-like and bit intrinsics, slice patterns, structs with an unsized last field, SIMD.
- **The patched `minimize`** adds those. `docs/FEATURES.md` lists what it still rejects, with the number of tests each feature blocks.
- **The proof layer** proves theorems about `interp` for every input: partial correctness, total correctness (every run ends, without UB,
  panic or leak), loops, recursion, heap structures of any size, calls through summaries that hold in every program. It covers the basic
  memory model and one thread. For Tree Borrows it has the step equations and one example, for several threads nothing yet.

## The patches of `minimize`

`patches/minimize/`, applied in the order of their numbers; `patches/minimize/README.md` describes each one. Upstream state on
2026-12-25: nothing merged, every issue and pull request open.

**Bug fixes** (`docs/UPSTREAM-BUGS.md` has each bug's evidence and cause):

| Patch | Bug | Upstream |
| --- | --- | --- |
| 01 | M1: `Drop` ignores its unwind action | issue #305, PR #306 |
| 02 | M2: `ptr_offset_from` without its bounds check | issue #307, PR #308 |
| 03 | M3: pointer-to-integer casts to types other than `usize` | issue #309, PR #310 |
| 04 | M4: vtables of traits with supertraits | issue #311, PR #312 |
| 05 | M5: `Box` derefs, `Box` with an allocator | comment on issue #202, no PR |
| 06 | M6: discriminant of a type that is not an enum | issue #313, PR #314 |
| 07 | M7: enums whose variants are all uninhabited | issue #315, PR #316 |
| 08 | M8: `main` that returns a value | issue #319, PR #322 |
| 09 | M9: `Drop` of a type without drop glue | issue #320, PR #321 |
| 10 | M11: a function item turned into a pointer | issue #317, PR #318 |
| 14 | M14: drop of an unsized place | not reported |
| 17 | M15: a wide pointer in a union loses its metadata | not reported |
| 22 | M16: drop of `Box<dyn Send>` | not reported |
| 23 | M17: enums with uninhabited variants read as the wrong variant | not reported |
| 24 | M18: `wrapping_offset` is UB when it wraps | not reported |

**Features** (not sent upstream):

| Patch | Feature |
| --- | --- |
| 11 | the global allocator's functions, so `Box`, `Vec`, `Rc` |
| 12 | `copy`, `copy_nonoverlapping`, `write_bytes`, `compare_bytes`, swaps |
| 13 | hints and bit intrinsics |
| 15 | saturating arithmetic, intrinsics with a fallback body |
| 16 | slice patterns |
| 18 | structs with an unsized last field (`Rc<[T]>`, `array::IntoIter`) |
| 21 | SIMD on integer vectors |

**Tools for this repository** (not for upstream):

| Patch | What |
| --- | --- |
| 19 | the same program gives the same JSON, and the functions' Rust names can be written out: needed for summaries that hold in every program |
| 20 | the types of a function's signature as JSON, for VerificationGym's Rust adapter |

The patches do not change the specification. A feature becomes MiniRust code built from existing operations, with the UB conditions that Miri
checks (`docs/DECISIONS.md`, "`minimize`"). When a fix is merged upstream and the pinned commit moves past it, its patch goes.

`patches/minitest-export.patch` is the one other patch: it makes MiniRust's spec-level tests write their programs as JSON.
