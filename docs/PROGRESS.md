# Progress

_Keep this file current. A fresh session resumes from `CLAUDE.md` plus this file._

## Current state (2026-11-27, repository set up; no Lean code yet)

- MiniRust vendored in `upstream/minirust/`; six test suites in `tests/` (pinned in `PINS.toml`).
- `tests/minirust/` exported and verified: 141/141 translated, `minirun` agrees on 141/141.
- Other suites vendored but not exported yet: minitest, miri, rustc-ui, rustc-mir-opt, miri-test-libstd.
- `lean-toolchain` pinned to `leanprover/lean4:v4.36.0`; no Lake project yet.

## Plan step: 1 (thin slice, end to end): not started

## Next

- Write the step-1 plan here (see PROMPT.md) and get Javier's go.

## Open questions for Javier

- (none yet)

## Pass rates

_Generated from `docs/COVERAGE.md` once the runner exists._

| Suite | Translated by minimize | minirun = suite expectation | interp = minirun (agreement) | interp = suite expectation |
| --- | --- | --- | --- | --- |
| minirust | 141/141 | 141/141 | — | — |
| minitest | — | — | — | — |
| miri | — | — | — | — |
| rustc-ui | — | — | — | — |
| rustc-mir-opt | — | — | — | — |
| miri-test-libstd | — | — | — | — |
