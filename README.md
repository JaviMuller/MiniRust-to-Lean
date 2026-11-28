# MiniRust-to-Lean

A Lean 4 port of the [MiniRust](https://github.com/minirust/minirust) reference interpreter. It is
an executable interpreter, faithful to the MiniRust spec, that AI agents use to prove Rust programs
correct by proving theorems about it. It is the Rust semantics of the **VerificationGym** benchmark.

```
Rust ──rustc──► MIR ──minimize──► MiniRust JSON ──importer──► s : Program ──► interp (Lean) ◄── hand port ── MiniRust spec
                                                                                  │
                                         tests vs. minirun / Miri / native ◄──────┴──────► proofs of {P} s {Q}
```

**Status:** plan step 1 (thin slice) done and more: the single-thread spec with the basic memory
model is ported to `src/`; on `tests/minirust` the interpreter agrees with `minirun` on 86/141
tests and disagrees on none (the other 55 use Tree Borrows or threads, not ported yet). Four
triples are proved about `interp`. See [`docs/PROGRESS.md`](docs/PROGRESS.md).

## Layout

| Path | What |
| --- | --- |
| [`docs/BRIEF.md`](docs/BRIEF.md) | Implementation brief: goals, design requirements, plan, definition of done |
| [`CLAUDE.md`](CLAUDE.md) | Operational instructions for the coding agent |
| [`PROMPT.md`](PROMPT.md) | Kickoff and resume prompts for a new agent session |
| [`PINS.toml`](PINS.toml) | Exact upstream commits and toolchain versions |
| [`upstream/minirust/`](upstream/README.md) | MiniRust (spec + tooling), vendored read-only |
| [`tests/`](tests/README.md) | One directory per test suite: vendored sources (`upstream/`), exported MiniRust programs (`json/`), expected results (`manifest.json`) |
| [`src/`](src/) | The Lean implementation: `MiniRustLean/` (spec port, `interp`, JSON importer, proof layer), `Examples/` (programs and proofs), `Harness/` (`lake exe minirust-lean`) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The Lake project (Mathlib pinned to `v4.36.0`) |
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

# Lean (elan picks up lean-toolchain)
lake exe cache get                                      # Mathlib build cache
lake build                                              # interpreter, examples, runner
lake exe minirust-lean test tests/minirust/manifest.json  # compare with minirun
scripts/check_trusted.sh                                # trusted-base check
```

Lean dependencies:

| Package | Why |
| --- | --- |
| Mathlib `v4.36.0` (brings Batteries) | Required by the brief for the proof layer; the executable core does not import it |

## Lean modules and the spec

| Lean module (`src/MiniRustLean/`) | Spec file (`upstream/minirust/spec/`) |
| --- | --- |
| `Prelude/Main.lean` | `prelude/main.md` (+ the libspecr items the spec uses) |
| `Prelude/Target.lean` | `prelude/target.md` |
| `Mem/Interface.lean`, `Mem/Pointer.lean` | `mem/interface.md`, `mem/pointer.md` |
| `Mem/Basic.lean`, `Mem/Concurrent.lean`, `Mem/IntPtrCast.lean` | `mem/basic.md`, `mem/concurrent.md`, `mem/intptrcast.md` |
| `Lang/Types.lean`, `Lang/Syntax.lean`, `Lang/Values.lean` | `lang/types.md`, `lang/syntax.md`, `lang/values.md` |
| `Lang/Representation.lean` | `lang/representation.md` |
| `Lang/Machine.lean`, `Lang/Run.lean` | `lang/machine.md` (state and helpers; `new` and `step`) |
| `Lang/Step/{Operators,Expressions,Statements,Intrinsics,Terminators}.lean` | `lang/step/*.md` |
| not yet | `lang/well-formed.md`, `lang/step/locks.md`, `mem/tree_borrows/` |

Every deviation from the spec is listed in [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md).

## Licenses

Vendored code keeps its upstream licenses (MiniRust, Rust, miri-test-libstd, backtrace-rs: MIT /
Apache-2.0). MiniRust's are in `upstream/minirust/`, rust-lang/rust's in
`LICENSES/rust-lang-rust/`, and the others inside their vendored trees.
