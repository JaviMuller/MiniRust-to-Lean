# rustc-ui: rustc's UI tests

- **Upstream:** `upstream/` = rust-lang/rust `tests/ui` @ f53b654a8. 20,292 `.rs` files. Useful
  for us: the tests that run a program, `//@ run-pass` (3,697 files), `//@ run-fail` (173),
  `run-crash`, `run-fail-or-crash`. The rest are compile-time tests. `auxiliary/` subdirectories
  hold `//@ aux-build` crates. rustc's shared `tests/auxiliary` (minicore) is not vendored; only
  cross-target `//@ add-minicore` tests use it, and none of them runs.
- **Export:** `python3 -I scripts/export_rustc_ui_tests.py [--jobs 6] [--resume] [--filter X]`
  (hours; `--list-only` prints the selection and skip reasons, `--reference-only` re-runs
  `minirun`). Writes `manifest.json` (schema: `../README.md`) and `json/` (5 GB, not in git: see
  "Programs that are not in git" in `../README.md`).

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

## Status

4177 cases (run-pass 3865, run-fail 192, run-crash 114, run-fail-or-crash 6), 602 skipped, **2379 of 3575
translated** (66.5%). The largest `minimize` gaps (`translation_cause`, ranked in
`docs/COVERAGE.md`; the features behind them in `docs/FEATURES.md`): constants (`constant.rs:
unsupported!`), `caller_location`, coroutines, floats, threads from `std` (`pthread_*`), contract
checks, unwinding (`terminate(abi)`), std's atomics.

`minirun` = native binary on 2221/2379. Mismatches (`mismatch_class`):

| Class | Cases |
| --- | --- |
| UB that rustc's run-time checks turn into a panic (`precondition-checks/`, `mir/alignment/`, `mir/null/`, `mir/enum/*_break`): MiniRust reports the UB itself | 77 |
| MiniRust reports UB the native binary does not show: 47 of them spec gap S1 (formatting a value, `docs/UPSTREAM-BUGS.md`) | 49 |
| `minirun` crashes on int2ptr (`predict` is not implemented) | 10 |
| a different result: all but one (`statics/const_generics.opt`) are tests of run-time checks that flags switch on or off (`*-overflow-ndebug`, `precondition-checks/`), and the translated program has other checks than the native one | 9 |
| `minirun` times out (300 s) | 7 |
| program not well-formed (`minimize` bugs, spec gap S2) | 4 |
| `main` returning a value (Termination trait, unsupported by `minimize`) | 2 |

**`interp` = `minirun` on 2362/2379**, 0 disagree, 14 `no-reference` (`minirun` crashes or times
out; `interp` = native binary on 10, the other 4 are rustc precondition checks that MiniRust
reports as UB, as their `.null` siblings), 3 `out-of-fuel` (`minirun` times out on them too):
`iterators/iter-count-overflow-ndebug` and `iter-position-overflow-ndebug` loop `usize::MAX` times
(the native compiler removes the loop), `generics/issue-94923` runs 256,000 iterations. The
slowest tests need `--timeout 600` on a busy machine (`for-loop-while/long-while`: 10⁶
iterations, 30 to 80 s).
