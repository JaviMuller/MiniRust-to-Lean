# rustc-mir-opt: rustc's MIR tests

- **Upstream:** `upstream/` = rust-lang/rust `tests/mir-opt` @ f53b654a8. 390 `.rs` files
  (1,623 files including the expected MIR dumps `*.mir` / `*.diff`).
- These tests check rustc's MIR optimisation output, which we don't need. For us they are only
  programs: the 270 files with a `fn main` (273 cases with revisions) are run like the rustc UI
  tests, with the native binary as the expectation and `minirun` as the reference. The 37 that
  use `#![feature(custom_mir)]` hand-write MIR (`custom_mir: true` in the manifest) and so
  exercise MIR constructs directly.
- **Export:** `python3 -I scripts/export_mir_opt_tests.py [--jobs 6] [--resume]`; it reuses the
  rustc UI exporter's machinery (native oracle, skip filters, aux crates; see
  `../rustc-ui/README.md`). The dump files, `// EMIT_MIR` lines and `//@ test-mir-pass` are
  ignored.
- **Flags:** only the `compile-flags` that change what the program does are kept, for both the
  native build and `minimize`: `-O`/`-C opt-level`, `-C overflow-checks`, `-C debug-assertions`,
  `-C panic`, `--cfg`, `--edition`. MIR-pass, dump, debuginfo and coverage flags are dropped and
  recorded in `dropped_flags`: `minimize` keeps its own MIR settings (Miri's, which preserve UB),
  `-Zmir-opt-level=0` (`docs/DECISIONS.md`, 2026-12-02).

`json/` (81 MB) is not in git: see "Programs that are not in git" in `../README.md`.

## Status

273 cases, 5 skipped (3 inline asm, 1 FFI, 1 library crate), **224 of 268 translated** (83.6%).
`minirun` = native binary on 212/224. **`interp` = `minirun` on 218/224**, 0 disagree, 1
`no-reference` (int2ptr: `minirun` crashes; `interp` = native binary), 5 `out-of-fuel` or
`timeout`: those 5 do not terminate under MiniRust (`inline/cycle`, `inline_cycle`,
`inline_cycle_generic`: unbounded recursion, a stack overflow natively, but MiniRust has no stack
limit; `early_otherwise_branch`, `inline/issue_106141`: loops that also time out natively), and
`minirun` times out on them.
