# minitest: MiniRust's spec-level tests

- **Upstream:** `upstream/` → `../../upstream/minirust/tooling/minitest` (symlink; MiniRust @ d55ab41).
  Tests are in `src/tests/*.rs` (50 test modules plus `main.rs`/`mod.rs`). They build MiniRust
  ASTs directly in Rust with `miniutil`'s builder API, then use assertions like `assert_stop`,
  `assert_ub`, `assert_ill_formed`, `assert_ub_eventually`, `assert_stop_always`.
- **Export: done** (`scripts/export_minitest_tests.py`, 2026-12-02). `patches/minitest-export.patch`
  is applied to a copy of `upstream/minirust` under `build/minitest-src`: with
  `MINITEST_EXPORT_DIR` set, every assertion (and `get_stdout`, which shadows miniutil's) writes
  its program as JSON (same format as `minimize --minimize-dump=json`) and what it expects. The
  script runs `cargo test` on the copy, writes `json/<module>/<test>.<n>.json` (`<n>` counts the
  assertions within one test) and `manifest.json`, and stores `minirun`'s result on each program
  as `reference`. 335 tests (all pass), 345 exported programs, `minirun` agrees with every
  deterministic assertion.
- Expectations: `assert_*` give the outcome (and the UB or ill-formed message); they do not check
  stdout, so the manifest's `expected` has no `stdout` and the harness does not compare it with the
  suite. `get_stdout`: the test checks the lines itself; `expected` is minitest's own run (valid,
  since every test passes). `has_data_race`: `expected` is null (only the test's code knows).
- Nondeterminism: `assert_ub_eventually`, `assert_stop_always` and `has_data_race` are marked
  `repeated` (the number of runs). A program that one test exports several times is exported once;
  if minitest's runs of it differed (thread scheduling, `concurrency/arbitrary_order`), it is
  marked `nondeterministic` and `expected` keeps only the outcome. On these programs the exporter
  runs `minirun` as often as minitest does (`repeated`, else 32 times) and records its other
  results as `reference_alternatives`; interp agrees if it matches any of them. A remaining
  difference is reported as `nondeterministic`, not `disagree`.
