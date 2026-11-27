# minitest: MiniRust's spec-level tests

- **Upstream:** `upstream/` → `../../upstream/minirust/tooling/minitest` (symlink; MiniRust @ d55ab41).
  Tests are in `src/tests/*.rs` (50 test modules plus `main.rs`/`mod.rs`). They build MiniRust
  ASTs directly in Rust with `miniutil`'s builder API, then use assertions like `assert_stop`,
  `assert_ub`, `assert_ill_formed`, `assert_ub_eventually`, `assert_stop_always`.
- **Export: to do.** This needs a small patch so that each assertion also dumps its program as
  JSON with the expected outcome. Keep the patch in `patches/`, apply it to a copy under
  `build/`, and write `scripts/export_minitest_tests.py`, which produces `json/` and
  `manifest.json` here.
- Cases that rely on repeated runs (`assert_ub_eventually`, `assert_stop_always`) must be marked
  in the manifest instead of being expected to match in a single run.
