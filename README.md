# MiniRust-to-Lean

A Lean 4 port of the [MiniRust](https://github.com/minirust/minirust) reference interpreter. It is
an executable interpreter, faithful to the MiniRust spec, that AI agents use to prove Rust programs
correct by proving theorems about it. It is the Rust semantics of the **VerificationGym** benchmark.

```
Rust ──rustc──► MIR ──minimize──► MiniRust JSON ──importer──► s : Program ──► interp (Lean) ◄── hand port ── MiniRust spec
                                                                                  │
                                         tests vs. minirun / Miri / native ◄──────┴──────► proofs of {P} s {Q}
```

**Status:** repository and test corpora set up; Lean implementation not started. See
[`docs/PROGRESS.md`](docs/PROGRESS.md).

## Layout

| Path | What |
| --- | --- |
| [`docs/BRIEF.md`](docs/BRIEF.md) | Implementation brief: goals, design requirements, plan, definition of done |
| [`CLAUDE.md`](CLAUDE.md) | Operational instructions for the coding agent |
| [`PROMPT.md`](PROMPT.md) | Kickoff and resume prompts for a new agent session |
| [`upstream/`](upstream/README.md) | Read-only vendored snapshots: MiniRust (spec + tooling), rustc `tests/ui` and `tests/mir-opt`, Miri's tests |
| [`upstream/PINS.toml`](upstream/PINS.toml) | Exact upstream commits and toolchain versions |
| [`corpus/`](corpus/README.md) | Exported test corpora (MiniRust JSON + expected results) |
| `scripts/` | `vendor_upstream.sh` (re-vendor from pins), `export_minirust_tests.py` (build minimize/minirun, export + verify corpus) |
| `docs/DECISIONS.md`, `docs/DEVIATIONS.md` | Design decision log; deviations from the spec |

## Pins

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`) |
| Mathlib | tag `v4.36.0` |
| MiniRust | `d55ab41f2988e481ccbd331cd187544f1c9b60ef` (2026-11-26) |
| Rust nightly (for `minimize`) | `nightly-2026-05-01` with `rustc-dev`, `rust-src`, `llvm-tools-preview` |
| rust-lang/rust (test suites) | `f53b654a8882fd5fc036c4ca7a4ff41ce32497a6`, the commit of that nightly |
| specr-transpile | `0.1.41` |

## Test corpora

| Corpus | Source | Status |
| --- | --- | --- |
| MiniRust Rust-level tests | `upstream/minirust/tooling/minimize/tests/` | exported: 141 cases, verified against `minirun` |
| MiniRust spec-level tests (minitest) | `upstream/minirust/tooling/minitest/src/tests/` | to export |
| Miri tests | `upstream/rust/src/tools/miri/tests/` | to export |
| rustc UI tests (run-pass / run-fail subset, adapted) | `upstream/rust/tests/ui/` | to export |
| rustc MIR tests | `upstream/rust/tests/mir-opt/` | to export |

## Getting started

```bash
# Requires rustup (the pinned nightly installs on first use), python3 >= 3.11, elan.
python3 -I scripts/export_minirust_tests.py --verify   # build minimize + minirun, re-export, check
```

Dependencies of the Lean project will be listed here with a one-line reason each, as they are
added.

## Licenses

Vendored code keeps its upstream licenses (MiniRust and Rust: MIT / Apache-2.0); see
`upstream/README.md`.
