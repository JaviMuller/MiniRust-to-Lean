# miri: Miri's test suite

- **Upstream:** `upstream/` = rust-lang/rust `src/tools/miri/tests` @ f53b654a8 (the commit of
  nightly-2026-05-01). `pass/` 356, `pass-dep/` 59, `fail/` 514, `fail-dep/` 84, `panic/` 13 `.rs`
  files, plus `utils/` (helpers imported by tests), `deps/` (crates.io dependencies for `*-dep`),
  `many-seeds/`, `genmc/`, `native-lib/` (out of scope), and Miri's harness `ui.rs`.
- **Expected results:** Miri's own `.stdout`/`.stderr` files. Run through `minimize` + `minirun`
  as an oracle for MiniRust semantics. Native rustc runs give a third oracle for `pass/`.
  Miri is installed with the pinned nightly by `scripts/setup_toolchain.py`.
- **Export: to do** (`scripts/export_miri_tests.py`, plan step 5). Honour `//@compile-flags`,
  `//@revisions`, `//@only-*`/`ignore-*`. Miri-specific flags (`-Zmiri-*`) have no MiniRust
  equivalent: record and skip them, with a reason.
- `fail/` tests use Stacked Borrows. When Miri and `minirun` disagree, that is a model difference,
  not an interpreter bug. Log it separately.
