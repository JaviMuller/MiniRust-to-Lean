# rustc-ui: rustc's UI tests

- **Upstream:** `upstream/` = rust-lang/rust `tests/ui` @ f53b654a8. 20,292 `.rs` files. Useful
  for us: the tests that run a program, `//@ run-pass` (3,697 files), `//@ run-fail` (173),
  `run-crash`, `run-fail-or-crash`. The rest are compile-time tests. `auxiliary/` subdirectories
  hold `//@ aux-build` crates. rustc's shared `tests/auxiliary` (minicore) is not vendored; only
  cross-target `//@ add-minicore` tests use it, and none of them runs.
- **Export:** `python3 -I scripts/export_rustc_ui_tests.py [--jobs 6] [--resume] [--filter X]`
  (about half an hour; `--list-only` prints the selection and skip reasons, `--reference-only`
  re-runs `minirun`). Writes `manifest.json` (schema: `../README.md`) and `json/` (committed).

## Adaptation (Javier: remove implementation-specific details)

No test source is changed (no `adapted/`); the adaptation is in what is compared and what is
skipped (`docs/DECISIONS.md`, 2026-12-02):

- **Expected result = the native binary's observable behaviour**, built with the pinned nightly
  and run twice: outcome (exit 0 → `stop`; panic, exit 101 → `abort` as in MiniRust; `SIGABRT`
  or `SIGILL` from `abort()` → `abort`; other signals → `crash`) and stdout. compiletest's own
  checks are not compared: panic messages, `.stderr`, `error-pattern`, `.run.stdout`
  normalisation (their formatting belongs to the implementation). `native_matches_directive`
  records whether the native run is what the test's mode asks for; `native_runs_differ` marks
  output that changes between runs.
- **Skipped, with the reason in `reason`:** target gates that exclude x86_64-unknown-linux-gnu
  (`only-*`, `ignore-*`, `ignore-backends: llvm`); facilities MiniRust has no model of
  (`needs-subprocess`, sanitizers, `needs-asm-support`, dynamic linking, FFI `extern` blocks,
  `#[link]` and `libc`, `std::process::Command`, `std::env`, `std::fs`, `std::net`, `std::os`,
  the clock, SIMD and target intrinsics, proc macros, `//@ run-flags`, `//@ exec-env`, the
  `#[test]` harness, linker flags); output that prints addresses (`{:p}`); and tests that do not
  build natively as exported. Filters match the source text (and the aux crates'), so they are
  coarse; every skip is listed with its reason.
- compiletest conventions followed: `compile-flags` split on whitespace without unquoting,
  revisions as `--cfg <rev>` with `-` → `_`, default edition 2015, directories with
  `compiletest-ignore-dir` are not tests, aux crates built in order (a later one can use an
  earlier one). Aux crates are built twice: as rlibs with rustc for the native binary, and with
  `minimize` as rustc (`MINIMIZE_BE_RUSTC=1`, which encodes their MIR) for the translation.

## Status (2026-12-02)

4177 cases (run-pass 3865, run-fail 192, run-crash 114, run-fail-or-crash 6), 602 skipped, **1021 of 3575
translated** (28.6%). The largest `minimize` gaps (`translation_cause`, ranked in
`docs/COVERAGE.md`): `cttz_nonzero` (reached from `core::fmt`, so `println!`/`assert_eq!`),
Miri's `miri_promise_symbolic_alignment`, constants (`constant.rs: unsupported!`),
`compare_bytes`, `__rust_dealloc`/`__rust_alloc` (so `Box`/`Vec`), `is_val_statically_known`,
coroutines, floats.

`minirun` = native binary on 946/1021. Mismatches (`mismatch_class`): 52 tests whose program has
UB that rustc's run-time checks turn into a panic (`precondition-checks/`, `mir/alignment/`,
`mir/null/`, `mir/enum/*_break`: MiniRust reports the UB itself); 8 `minirun` crashes (int2ptr);
5 `main` returning a value (Termination trait, unsupported by `minimize`); 5 ill-formed
programs (`minimize` bugs); 2 + 2 real differences; 1 `minirun` timeout
(`for-loop-while/long-while`, a 10⁶-iteration loop: over an hour in `minirun`, 30 s in
`interp`).

**`interp` = `minirun` on 1012/1021**, 0 real disagreements (the one listed is `long-while`'s
missing reference: `minirun` gives up after an hour), 8 `no-reference` (int2ptr, ported
2026-12-04; `minirun` crashes on it): `interp` = native binary on 4, the other 4 are rustc
precondition checks that MiniRust reports as UB (as their `.null` siblings).
