# miri: Miri's test suite

- **Upstream:** `upstream/` = rust-lang/rust `src/tools/miri/tests` @ f53b654a8 (the commit of
  nightly-2026-05-01). `pass/` 356, `pass-dep/` 59, `fail/` 514, `fail-dep/` 84, `panic/` 13 `.rs`
  files, plus `utils/` (helpers imported by tests), `deps/` (crates.io dependencies for `*-dep`),
  `many-seeds/`, `genmc/`, `native-lib/` (out of scope), and Miri's harness `ui.rs`.
- **Export:** `python3 -I scripts/export_miri_tests.py [--jobs 6] [--resume] [--filter pass/]`
  (translations are checkpointed in `build/miri-export-checkpoint.jsonl`, and `--resume` reuses
  them). `--reference-only` re-runs only `minirun`. Writes `manifest.json` (schema:
  `../README.md`) and `json/` (0.7 GB, not in git: see "Programs that are not in git" in
  `../README.md`).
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
- `minirun` picks addresses at random, so it runs 10 times on every test that takes less than a
  second. Distinct results are in `reference_alternatives` and the test is marked
  `nondeterministic`; a result equal to any of them is `agree` (`docs/DECISIONS.md`,
  2026-12-02). Example: `fail/validity/dangling_ref3`. Tests whose result depends on an address
  too rarely, or that are too slow, for 10 runs to show it are listed in the exporter's
  `ADDRESS_DEPENDENT`, with the reason.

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

`minirun` matches Miri's expectation on 390 of 573 translated cases. Every mismatch is classified:

| Class | Cases | Meaning |
| --- | --- | --- |
| aliasing model (Stacked/Tree Borrows) | 74 | `fail/` tests of Miri's aliasing models; `minirun` runs the basic model (or its own Tree Borrows) |
| `minirun` crash: libspecr `predict` not implemented | 64 | integer-to-pointer casts: `minirun` panics; `interp` runs them with the angelic `predict` and is compared with Miri only (`no-reference`) |
| MiniRust semantics differ from Miri | 24 | e.g. `ptr_offset_from` across allocations, overlapping assignment, writes to statics, `char`/`NonZero` validity without a typed copy, spec gap S1 (formatting a value, `docs/UPSTREAM-BUGS.md`) |
| Miri flag | 20 | a flag without a MiniRust counterpart: disabled checks (alignment, validation, leaks), provenance modes, symbolic alignment |
| Miri unsupported operation | 1 | Miri stops at an operation MiniRust supports |

Six `pass/` tests with integer-to-pointer casts end in UB in `interp` and pass in Miri. In
`tree_borrows/wildcard/` the angelic `predict` picks one provenance for a pointer, where Miri's
wildcard provenance accepts any exposed one (the tests' own comments say that some of this is UB
Miri misses); `intptrcast` formats a value (S1).

## minimize

459 of 1032 non-skipped cases are not translated. `translation_cause` gives a normalised cause
(the ranking is in `docs/COVERAGE.md`, the features behind them in `docs/FEATURES.md`). The
largest groups: constants `minimize` does not support, `pthread_*` and Miri's own `miri_*` extern
functions, `Box` with a custom allocator, coroutines, floats, std's atomics (`atomic_*`),
thread-locals. Each `minimize` run has a 120 s timeout and an address-space limit
(`--minimize-memory`, 8 GiB by default; `fail/type-too-large` needs more than any limit).

## Status

`interp` = `minirun` on **504 of 573** translated cases, **0 disagree**, 67 `no-reference`
(`minirun` crashes in `predict` or times out), 2 `nondeterministic` (`fail/provenance/mix-ptrs2`,
`pass/intptrcast`: the result depends on the addresses), 0 import errors.
