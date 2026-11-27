# rustc-ui: rustc's UI tests

- **Upstream:** `upstream/` = rust-lang/rust `tests/ui` @ f53b654a8. 20,292 `.rs` files. Useful
  for us: 3,697 `//@ run-pass` (expected: stop; 50 have `.run.stdout`) and 173 `//@ run-fail`
  (expected: a panic, which is abort in MiniRust). The rest are compile-time tests.
  `auxiliary/` subdirectories hold `//@ aux-build` crates. rustc's shared `tests/auxiliary`
  (minicore) is not vendored; only cross-target `//@ add-minicore` tests use it, and none of them
  is run-pass.
- **Adaptation needed** (Javier): remove implementation-specific details. Write
  `scripts/export_rustc_ui_tests.py`. It selects run-pass/run-fail tests, honours
  `//@ compile-flags`, `edition`, `revisions` and `aux-build`, and produces the expected result
  by running the native binary built with nightly-2026-05-01. Filter out, recording a reason:
  FFI and native code, proc macros, `std::process`/env/fs/net, threads beyond MiniRust's support,
  inline asm, SIMD and target intrinsics, `only-*`/`ignore-*`/`needs-*` gates that exclude
  x86_64-linux, `#[test]` harness tests, and output that depends on addresses, layout or
  panic-message formatting. When a test only needs a small change, write it to `adapted/`
  with the reason, never by editing `upstream/`.
