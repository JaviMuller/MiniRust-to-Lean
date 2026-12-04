# miri: Miri's test suite

- **Upstream:** `upstream/` = rust-lang/rust `src/tools/miri/tests` @ f53b654a8 (the commit of
  nightly-2026-05-01). `pass/` 356, `pass-dep/` 59, `fail/` 514, `fail-dep/` 84, `panic/` 13 `.rs`
  files, plus `utils/` (helpers imported by tests), `deps/` (crates.io dependencies for `*-dep`),
  `many-seeds/`, `genmc/`, `native-lib/` (out of scope), and Miri's harness `ui.rs`.
- **Export:** `python3 -I scripts/export_miri_tests.py [--jobs 6] [--resume] [--filter pass/]`
  (about an hour; translations are checkpointed in `build/miri-export-checkpoint.jsonl`, and
  `--resume` reuses them). `--reference-only` re-runs only `minirun`. Writes `manifest.json`
  (schema: `../README.md`) and `json/` (6 MB, committed).
- **Cases:** one per file and `//@revisions` entry: 1196 (pass 458, fail 574, panic 13, pass-dep
  65, fail-dep 86). `//@only-target`/`ignore-target`/`*-host`/`*-bitwidth` are evaluated for
  x86_64-unknown-linux-gnu; excluded cases are `skipped` with the directive as `reason`.
  `pass-dep/` and `fail-dep/` are `skipped` (they need Miri's crates.io dependencies).

## Expected results and how they are compared

- `expected` comes from the directory and Miri's files: `pass/` stops normally; `panic/` panics,
  which is `abort` in MiniRust (as in `tests/minirust/upstream/panic`); for `fail/`, the first
  `error:` line of Miri's `.stderr` (Undefined Behavior → `ub`, memory leaked → `memory_leak`,
  deadlock, abnormal termination → `abort`, unsupported operation → `miri_unsupported`, the
  message in `miri_message`). `stdout` is Miri's `.stdout`.
- Miri words UB differently from MiniRust, so `expected` has no `ub_message`: the suite's result
  is compared on outcome and stdout only. `interp` is compared with `minirun` (the `reference`)
  on outcome, UB message and stdout as in every suite.
- `minirun` runs 10 times per test (it picks addresses at random). Distinct results are in
  `reference_alternatives` and the test is marked `nondeterministic`; a result equal to any of
  them is `agree` (`docs/DECISIONS.md`, 2026-12-02). Example: `fail/validity/dangling_ref3`.

## Flags

`//@compile-flags` are split by `split_flags`:
- `-Zmiri-tree-borrows*` → machine flag `--minirust-tree-borrows`;
- every other `-Zmiri-*` flag is dropped and recorded in `dropped_flags`. Most have no effect on
  the outcome (scheduling, isolation, GC, output). Some change which UB Miri reports
  (`-Zmiri-disable-validation`, `-Zmiri-disable-alignment-check`, `-Zmiri-ignore-leaks`, the
  provenance modes, …): for those tests Miri's expectation is for a differently configured
  checker, and a `minirun` mismatch is classified as such;
- other flags (`-C…`, `--cfg`, `-Zunstable-options`, …) go to `minimize`.

## minirun against Miri (`mismatch_class`)

`minirun` matches Miri's expectation on 180 of 298 translated cases. Every mismatch is classified:

| Class | Cases | Meaning |
| --- | --- | --- |
| aliasing model (Stacked/Tree Borrows) | 47 | `fail/` tests of Miri's aliasing models; `minirun` runs the basic model (or its own Tree Borrows) |
| `minirun` crash: libspecr `predict` not implemented | 44 | integer-to-pointer casts: `minirun` panics; `interp` runs them with the angelic `predict` (2026-12-04), `no-reference`: 38/44 = Miri (the 6 others: 5 Stacked Borrows, 1 unsupported by Miri) |
| MiniRust semantics differ from Miri | 15 | e.g. `ptr_offset_from` across allocations, overlapping assignment, writes to statics, `char`/`NonZero` validity without a typed copy, `main` returning `Result` |
| Miri flag (disables a check) | 8 | `-Zmiri-disable-alignment-check`, `-Zmiri-disable-validation` |
| `minimize` bug: program not well-formed | 4 | `minirun` (and `interp`) report `ill_formed` |

## minimize

734 of 1045 non-skipped cases are not translated. `translation_cause` gives a normalised cause
(the ranking is in `docs/COVERAGE.md`). The largest groups: unsized types; intrinsics
(`cttz_nonzero`, `float_to_int_unchecked`, atomics, `compare_bytes`, `typed_swap_nonoverlapping`);
foreign functions (`__rust_alloc`/`__rust_dealloc`, so `Box`/`Vec` from `std`; Miri's own
`miri_*` extern functions; `pthread_*`); `CopyNonOverlapping`; floats; coroutines. Each
`minimize` run has a 120 s timeout and an 8 GiB address-space limit (`fail/type-too-large` used
all the machine's memory).

## Status (2026-12-02)

`interp` = `minirun` on **217 of 298** translated cases, **0 disagree**, 81 `unsupported`
(67 Tree Borrows, 14 int2ptr), 0 import errors. See `docs/COVERAGE.md`. (2026-12-04: 254 agree,
44 `no-reference` (int2ptr, `minirun` crashes); the `unsupported` category no longer exists.)
