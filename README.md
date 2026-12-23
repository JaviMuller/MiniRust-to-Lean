# MiniRust-to-Lean

A Lean 4 port of the [MiniRust](https://github.com/minirust/minirust) reference interpreter. It is
an executable interpreter, faithful to the MiniRust spec, that AI agents use to prove Rust programs
correct by proving theorems about it. It is the Rust semantics of the **VerificationGym** benchmark.

```
Rust ──rustc──► MIR ──minimize──► MiniRust JSON ──importer──► s : Program ──► interp (Lean) ◄── hand port ── MiniRust spec
                                                                                  │
                                         tests vs. minirun / Miri / native ◄──────┴──────► proofs of {P} s {Q}
```

**Status (2026-12-04):** plan steps 1–7 of [`docs/BRIEF.md`](docs/BRIEF.md) are done. The
whole spec is ported (both memory models, threads, locks and atomics, well-formedness,
`int2ptr`); [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md) lists where the Lean code differs from it,
and no semantic gap is left. On every suite the interpreter disagrees with `minirun` nowhere (the
one exception, `long-while`, has no `minirun` result: it ran for more than an hour). 16 example
programs are proved correct about the same `interp` the tests run. Details:
[`docs/PROGRESS.md`](docs/PROGRESS.md) and [`docs/COVERAGE.md`](docs/COVERAGE.md).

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
| `scripts/` | `setup_toolchain.py` (install + verify the pinned nightly), `vendor_upstream.py` (re-vendor from pins), `export_*_tests.py` (one exporter per suite, shared code in `exportlib.py`), `coverage_report.py` (run every suite, write `docs/COVERAGE.md`), `check_trusted.sh` (trusted base), `check_constructs.sh` (every construct has its equation), `proof_probe.py`, `bench_proofs.py`, `compare_results.py`, `construct_census.py`, `minimize.sh` (run minimize on any file) |
| `patches/` | Patches applied to copies of upstream tools under `build/` (the minitest exporter) |
| `docs/DECISIONS.md`, `docs/DEVIATIONS.md` | Design decision log; deviations from the spec |
| `docs/COVERAGE.md`, `docs/coverage.json` | Per-suite results of the last run (generated) |
| [`docs/COMPARISON.md`](docs/COMPARISON.md) | How this project compares with Anneal and lean-miri |
| `docs/PERFORMANCE.md`, `docs/perf/` | Plan step 4: profiles, run-time and proof-time benchmarks and their history |
| `LICENSES/` | Upstream license files not already inside a vendored tree |

## Test suites

All six suites are exported and run by `lake exe minirust-lean test` (numbers from
[`docs/COVERAGE.md`](docs/COVERAGE.md); *agreement* is `interp` = `minirun` on outcome, UB message
and stdout, among the programs `minimize` translates).

| Suite | Source | Translated by `minimize` | `minirun` = suite | `interp` = `minirun` | `interp` = suite |
| --- | --- | --- | --- | --- | --- |
| [`tests/minirust`](tests/minirust/README.md) | MiniRust's Rust-level tests | 141/141 | 141/141 | 141/141 | 141/141 |
| [`tests/minitest`](tests/minitest/README.md) | MiniRust's spec-level tests | 344/344 | 333/333 | 343/344 (1 skipped) | 333/344 |
| [`tests/miri`](tests/miri/README.md) | Miri's test suite | 298/1032 | 180/298 | 254/298 (44 without a `minirun` result: `int2ptr`) | 218/298 |
| [`tests/rustc-ui`](tests/rustc-ui/README.md) | rustc UI tests (run-pass / run-fail subset, adapted) | 1021/3575 | 946/1021 | 1012/1021 (8 `int2ptr`, `long-while`) | 951/1021 |
| [`tests/rustc-mir-opt`](tests/rustc-mir-opt/README.md) | rustc MIR tests | 183/268 | 172/183 | 177/183 (1 `int2ptr`, 5 non-terminating) | 173/183 |
| [`tests/miri-test-libstd`](tests/miri-test-libstd/README.md) | coretests/alloctests, one program per `#[test]` | 369/3369 | 369/369 | 369/369 | 369/369 |

`minirun` cannot run `int2ptr` (libspecr's `predict` is unimplemented); those tests are compared
with the suite's expectation only. Where `minirun` differs from a suite (Stacked Borrows tests,
`rustc` run-time checks that MiniRust reports as UB, `minimize` gaps), the suite's README
classifies the difference.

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
python3 -I scripts/coverage_report.py                   # run every suite, write docs/COVERAGE.md
scripts/check_trusted.sh                                # trusted-base check
scripts/check_constructs.sh                             # every construct has its equation
```

Lean dependencies:

| Package | Why |
| --- | --- |
| Mathlib `v4.36.0` (brings Batteries) | Required by the brief for the proof layer; the executable core does not import it |

## Lean modules and the spec

One Lean module per spec file (`spec/lang/prelude.md` and `spec/mem/prelude.md` only bring names
into scope). Every definition cites its spec file and item in its docstring.

| Lean module (`src/MiniRustLean/`) | Spec file (`upstream/minirust/spec/`) |
| --- | --- |
| `Prelude/Main.lean` | `prelude/main.md` (+ the libspecr items the spec uses) |
| `Prelude/Target.lean` | `prelude/target.md` |
| `Mem/Interface.lean`, `Mem/Memory.lean`, `Mem/Pointer.lean` | `mem/interface.md` (`Memory.lean`: the `Memory` trait), `mem/pointer.md` |
| `Mem/Basic.lean`, `Mem/Concurrent.lean`, `Mem/IntPtrCast.lean` | `mem/basic.md`, `mem/concurrent.md`, `mem/intptrcast.md` |
| `Mem/TreeBorrows/{Memory,ReborrowSettings,StateMachine,Tree}.lean` | `mem/tree_borrows/{memory,reborrow_settings,state_machine*,tree}.md` |
| `Lang/Types.lean`, `Lang/Syntax.lean`, `Lang/Values.lean` | `lang/types.md`, `lang/syntax.md`, `lang/values.md` |
| `Lang/Representation.lean` | `lang/representation.md` |
| `Lang/WellFormed.lean` | `lang/well-formed.md` |
| `Lang/Machine.lean`, `Lang/Run.lean` | `lang/machine.md` (state and helpers; `new` and `step`) |
| `Lang/Step/{Operators,Expressions,Statements,Terminators}.lean` | `lang/step/{operators,expressions,statements,terminators}.md` |
| `Lang/Step/Intrinsics.lean` | `lang/step/intrinsics.md`, `lang/step/locks.md` |
| `Interp.lean` | `interp`: `Machine::new`, then `Machine::step` at most `fuel` times (the loop of `tooling/miniutil/src/run.rs`) |

Outside the spec:

| Module | What |
| --- | --- |
| `Frontend/Json.lean`, `Frontend/Elab.lean` | JSON importer (mirrors `miniutil`'s serde format); `minirust_program s from "f.json"` |
| `Proof/Monad.lean`, `Proof/Unfold.lean`, `Proof/SimpSet.lean`, `Proof/Bytes.lean` | `run'` equations, the `minirust_unfold` set (one equation per construct, checked by `scripts/check_constructs.sh`), the curated `minirust_simps` |
| `Proof/Exec.lean`, `Proof/Triple.lean`, `Proof/Step.lean`, `Proof/Tactic.lean` | Step logic (`Exec`, `Leads`, loop rule `Exec.of_cycle`), per-step lemmas, symbolic-execution tactics |
| `Proof/WP.lean` | The `Std.WP` instance of the interpreter's monad, proved adequate; `Leads.of_triple` (`vcgen` is not used) |
| `Proof/Call.lean` | Function summaries (`minirust_call`, `minirust_return`) |
| `Proof/Fuel.lean`, `Proof/Angelic.lean`, `Proof/TreeBorrows.lean` | Fuel monotonicity; the angelic meaning of `predict`; Tree Borrows equations |
| `src/Examples/` | Example programs (`rust/*.rs` + JSON) and their proofs (`Triples/`) |
| `src/Harness/Main.lean` | `lake exe minirust-lean` (run one program, or a suite against its manifest) |

Every deviation from the spec is listed in [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md).

## Licenses

Vendored code keeps its upstream licenses (MiniRust, Rust, miri-test-libstd, backtrace-rs: MIT /
Apache-2.0). MiniRust's are in `upstream/minirust/`, rust-lang/rust's in
`LICENSES/rust-lang-rust/`, and the others inside their vendored trees.
