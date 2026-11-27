# MiniRust-to-Lean

A Lean 4 port of the [MiniRust](https://github.com/minirust/minirust) reference interpreter. It is
an executable interpreter, faithful to the MiniRust spec, that AI agents use to prove Rust programs
correct by proving theorems about it. It is the Rust semantics of the **VerificationGym** benchmark.

```
Rust ──rustc──► MIR ──minimize──► MiniRust JSON ──importer──► s : Program ──► interp (Lean) ◄── hand port ── MiniRust spec
                                                                                  │
                                         tests vs. minirun / Miri / native ◄──────┴──────► proofs of {P} s {Q}
```

**Status:** repository and test suites set up; Lean implementation not started. See
[`docs/PROGRESS.md`](docs/PROGRESS.md).

## Layout

| Path | What |
| --- | --- |
| [`docs/BRIEF.md`](docs/BRIEF.md) | Implementation brief: goals, design requirements, plan, definition of done |
| [`CLAUDE.md`](CLAUDE.md) | Operational instructions for the coding agent |
| [`PROMPT.md`](PROMPT.md) | Kickoff and resume prompts for a new agent session |
| [`PINS.toml`](PINS.toml) | Exact upstream commits and toolchain versions |
| [`upstream/minirust/`](upstream/README.md) | MiniRust (spec + tooling), vendored read-only |
| [`tests/`](tests/README.md) | One directory per test suite: vendored sources (`upstream/`), exported MiniRust programs (`json/`), expected results (`manifest.json`) |
| `scripts/` | `setup_toolchain.py` (install + verify the pinned nightly), `vendor_upstream.py` (re-vendor from pins), `export_minirust_tests.py` (build minimize/minirun, export + verify), `minimize.sh` (run minimize on any file) |
| `docs/DECISIONS.md`, `docs/DEVIATIONS.md` | Design decision log; deviations from the spec |
| `LICENSES/` | Upstream license files not already inside a vendored tree |

## Test suites

| Suite | Source | Status |
| --- | --- | --- |
| [`tests/minirust`](tests/minirust/README.md) | MiniRust's Rust-level tests | exported: 141 cases, verified against `minirun` |
| [`tests/minitest`](tests/minitest/README.md) | MiniRust's spec-level tests | to export |
| [`tests/miri`](tests/miri/README.md) | Miri's test suite | to export |
| [`tests/rustc-ui`](tests/rustc-ui/README.md) | rustc UI tests (run-pass / run-fail subset, adapted) | to export |
| [`tests/rustc-mir-opt`](tests/rustc-mir-opt/README.md) | rustc MIR tests | to export |
| [`tests/miri-test-libstd`](tests/miri-test-libstd/README.md) | std/core/alloc tests as run by miri-test-libstd | to export (last) |

## Pins

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`) |
| Mathlib | tag `v4.36.0` |
| MiniRust | `d55ab41f2988e481ccbd331cd187544f1c9b60ef` (2026-11-26) |
| Rust nightly (produces the MIR; runs native tests and Miri) | `nightly-2026-05-01` = rustc `1.97.0-nightly (f53b654a8 2026-04-30)`, with `rustc-dev`, `rust-src`, `llvm-tools-preview`, `rustfmt`, `miri`. Installed by rustup, not vendored; verified by `scripts/setup_toolchain.py` |
| rust-lang/rust (rustc, Miri and library tests) | `f53b654a8882fd5fc036c4ca7a4ff41ce32497a6`, the commit of that nightly |
| rust-lang/miri-test-libstd | `b19123a56e3e3703f91eaf1537bda8d6f4775c16` (on `nightly-2026-05-01`) |
| specr-transpile | `0.1.41` |

## Getting started

```bash
# Requires rustup (the pinned nightly installs on first use), python3 >= 3.11, elan.
python3 -I scripts/setup_toolchain.py                  # install + verify the pinned Rust nightly
python3 -I scripts/export_minirust_tests.py --verify   # build minimize + minirun, re-export, check
scripts/minimize.sh tests/minirust/upstream/pass/calls.rs   # run any Rust file through MiniRust
```

Dependencies of the Lean project will be listed here with a one-line reason each, as they are
added.

## Licenses

Vendored code keeps its upstream licenses (MiniRust, Rust, miri-test-libstd, backtrace-rs: MIT /
Apache-2.0). MiniRust's are in `upstream/minirust/`, rust-lang/rust's in
`LICENSES/rust-lang-rust/`, and the others inside their vendored trees.
