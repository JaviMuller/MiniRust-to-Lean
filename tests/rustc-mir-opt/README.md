# rustc-mir-opt: rustc's MIR tests

- **Upstream:** `upstream/` = rust-lang/rust `tests/mir-opt` @ f53b654a8. 390 `.rs` files
  (1,623 files including the expected MIR dumps `*.mir` / `*.diff`).
- These tests check rustc's MIR optimisation output, which we don't need. For us they are only
  programs: export the 270 with a `fn main` and run them (oracle: native binary; also Miri and
  `minirun`). The 65 tests using `#![feature(custom_mir)]` hand-write MIR and so exercise MIR
  constructs directly. They are especially valuable for MiniRust coverage.
- Ignore the dump files and `// EMIT_MIR` lines. minimize compiles with `-Zmir-opt-level=0`.
- **Export: to do** (`scripts/export_mir_opt_tests.py`).
