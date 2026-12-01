# minirust: MiniRust's Rust-level tests

- **Upstream:** `upstream/` → `../../upstream/minirust/tooling/minimize/tests` (symlink; MiniRust @ d55ab41).
  `pass/` (77 files), `ub/` (54), `panic/` (6). Some files have `//@revisions`, giving 141 cases.
  `deps/` is the `intrinsics` helper crate every test may use.
- **Expected results:** `<name>[.<rev>].stdout` / `.stderr` next to each test (missing file = empty).
  `pass/` must exit 0; `ub/` and `panic/` exit 101 and print `fatal error: UB: …` or
  `fatal error: program aborted`.
- **Export:** `python3 -I scripts/export_minirust_tests.py --verify` builds minimize and minirun,
  writes `json/` and `manifest.json`, runs `minirun` on every case and stores its result and wall
  time as `reference`, and fails if it differs from the expected result. `--reference-only`
  refreshes `reference` without re-exporting.
- **Status:** 141/141 translated; `minirun` agrees on 141/141 (80 stop, 55 ub, 6 abort).
  52 cases run with `--minirust-tree-borrows` (7 of them also with `--minirust-tree-borrows-implicit-writes`).
  These belong to plan step 7.
- **Primary target** for the first milestone (brief, "Definition of done").
