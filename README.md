# MiniRust-to-Lean

A Lean 4 port of the [MiniRust](https://github.com/minirust/minirust) reference interpreter. It is
an executable interpreter, faithful to the MiniRust spec, that AI agents use to prove Rust programs
correct by proving theorems about it. It is the Rust semantics of the **VerificationGym** benchmark.

```
Rust ──rustc──► MIR ──minimize──► MiniRust JSON ──importer──► s : Program ──► interp (Lean) ◄── hand port ── MiniRust spec
                                                                                  │
                                         tests vs. minirun / Miri / native ◄──────┴──────► proofs of {P} s {Q}
```

- **The interpreter is complete:** the whole specification is ported (both memory models, threads, locks, atomics, well-formedness).
  [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md) lists where the Lean code is written differently.
- **It is tested against `minirun`**, MiniRust's own interpreter, on six test suites: 6,217 programs, no disagreement
  ([`docs/COVERAGE.md`](docs/COVERAGE.md)).
- **It is made for proofs:** a proof layer for partial and total correctness, summaries of the functions of `std` that VerificationGym's
  programs call ([`docs/LIBRARY.md`](docs/LIBRARY.md)), and the lemma that reduces a VerificationGym problem to a summary of its entry
  function. 18 problems are proved from end to end ([`vg-tests/`](vg-tests/README.md)).

Where the work stands and what comes next: [`docs/PROGRESS.md`](docs/PROGRESS.md).

## Layout

| Path | What |
| --- | --- |
| [`src/MiniRustLean/`](src/MiniRustLean) | the port of the spec, `interp`, the JSON importer, the proof layer (`Proof/`), the library of `std` summaries (`Library/`) |
| [`src/Examples/`](src/Examples), [`src/Harness/`](src/Harness) | example programs with their proofs; the test runner `lake exe minirust-lean` |
| [`vg-tests/`](vg-tests/README.md) | proofs of whole VerificationGym problems, as tests of the proof layer |
| [`tests/`](tests/README.md) | the test suites: upstream sources, exported MiniRust programs, expected results |
| [`upstream/minirust/`](upstream/README.md) | MiniRust (spec and tooling), vendored read-only |
| [`patches/`](patches/minimize/README.md) | our changes to upstream's tools, applied to copies under `build/` |
| `scripts/`, `tools/` | see [Scripts](#scripts) and [`tools/mir-census`](tools/mir-census/README.md), [`tools/idiom-probes`](tools/idiom-probes/README.md) |
| [`PINS.toml`](PINS.toml), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | upstream commits and toolchain versions; the Lake project |
| `LICENSES/` | upstream licenses that are not inside a vendored tree |

Documents:

| Document | What |
| --- | --- |
| [`docs/UPSTREAM-AND-OURS.md`](docs/UPSTREAM-AND-OURS.md) | what comes from MiniRust and what is ours, what each tool supports, the patches and their upstream status |
| [`docs/PROOF-TACTICS.md`](docs/PROOF-TACTICS.md) | how to write a proof: which tactic when |
| [`docs/LIBRARY.md`](docs/LIBRARY.md) | the functions of `std` with a proved summary |
| [`docs/PERFORMANCE.md`](docs/PERFORMANCE.md), `docs/perf/` | how to write proofs that check fast, how to measure; the log of measurements |
| [`docs/COVERAGE.md`](docs/COVERAGE.md), [`docs/FEATURES.md`](docs/FEATURES.md) | generated: results per suite, Rust features and the tests they block |
| [`docs/PROGRESS.md`](docs/PROGRESS.md), [`docs/PLAN-VG-SUPPORT.md`](docs/PLAN-VG-SUPPORT.md) | the state of the work, the plan |
| [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md), [`docs/DECISIONS.md`](docs/DECISIONS.md), [`docs/UPSTREAM-BUGS.md`](docs/UPSTREAM-BUGS.md) | logs: differences from the spec, design decisions, bugs found upstream |
| [`docs/COMPARISON.md`](docs/COMPARISON.md) | this project beside Anneal and lean-miri |
| [`docs/BRIEF.md`](docs/BRIEF.md), [`CLAUDE.md`](CLAUDE.md), [`PROMPT.md`](PROMPT.md) | the brief, and the instructions for coding agents |

## Test suites

*Translated* is the share of the tests that `minimize` accepts, which measures MiniRust and not this project. The other columns count
among the translated tests.

| Suite | Translated by `minimize` | `minirun` = suite | `interp` = `minirun` | `interp` = suite |
| --- | --- | --- | --- | --- |
| [MiniRust's Rust-level tests](tests/minirust/README.md) | 141/141 | 141/141 | 141/141 | 141/141 |
| [MiniRust's spec-level tests](tests/minitest/README.md) | 344/344 | 333/333 | 343/344 | 333/344 |
| [Miri](tests/miri/README.md) | 573/1032 | 390/573 | 504/573 | 448/573 |
| [rustc UI](tests/rustc-ui/README.md) | 2379/3575 | 2221/2379 | 2362/2379 | 2231/2379 |
| [rustc MIR](tests/rustc-mir-opt/README.md) | 224/268 | 212/224 | 218/224 | 213/224 |
| [`core` and `alloc`](tests/miri-test-libstd/README.md) | 2556/3368 | 2391/2556 | 2508/2556 | 2435/2556 |

`interp` and `minirun` disagree on no test. Where the third column is below the number translated, `minirun` has no result (it crashes on
integer-to-pointer casts, or runs out of time), the program does not end, or its result depends on random choices. Where `minirun`
differs from a suite, the suite's README says why.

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

Needed: rustup, Python 3.11 or later, elan. Heavy commands go through `scripts/capped.sh`, which gives a run a memory cap (`MEM`) and a time
limit (`SECS`) and waits until the machine has room for it.

```bash
# The interpreter and the proofs (elan installs the pinned Lean)
lake exe cache get                                          # Mathlib's build
MEM=10G SECS=7200 scripts/capped.sh lake build minirust-lean   # interpreter and runner only
python3 -I scripts/parallel_build.py                        # everything, proofs included: several hours the first time
lake exe minirust-lean test tests/minirust/manifest.json    # run a suite, compare with minirun
lake exe minirust-lean run tests/minirust/json/pass/bool.json

# Rust programs to MiniRust
python3 -I scripts/setup_toolchain.py                       # install and verify the pinned Rust nightly
SECS=7200 scripts/capped.sh python3 -I scripts/export_minirust_tests.py --verify --out build/trial   # build minimize and minirun, try them
scripts/minimize.sh file.rs                                 # run any Rust file through MiniRust
```

## Scripts

Every script has `--help`.

| Script | What |
| --- | --- |
| `capped.sh` | run a command with a memory cap and a time limit |
| `parallel_build.py`, `rebuild_impact.py`, `take_build.py` | build what is stale in parallel; what a change makes stale; copy the build of identical modules from another worktree |
| `check_trusted.sh`, `check_constructs.sh`, `check_imports.py` | no `sorry`, no extra axioms; an equation for every construct; every module in the build |
| `setup_toolchain.py`, `vendor_upstream.py` | the pinned nightly; the vendored sources |
| `minimize.sh` | the patched `minimize` on any file |
| `export_*_tests.py`, `exportlib.py` | one exporter per suite, and what they share |
| `feature_filter.py`, `coverage_report.py` | write `docs/FEATURES.md`; run every suite and write `docs/COVERAGE.md` |
| `compare_results.py`, `bench_proofs.py` | compare two runs of a suite; time the example proofs |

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
| `Frontend/Function.lean`, `Frontend/Types*.lean` | Bundles of functions (`minirust_library`, `minirust_generic_library`); type tables (`minirust_types`) |
| `Proof/Monad.lean`, `Proof/Unfold.lean`, `Proof/SimpSet.lean`, `Proof/Bytes.lean` | `run'` equations, the `minirust_unfold` set (one equation per construct, checked by `scripts/check_constructs.sh`), the curated `minirust_simps` |
| `Proof/Exec.lean`, `Proof/Triple.lean`, `Proof/Step.lean`, `Proof/Tactic.lean` | Step logic (`Exec`, `Leads`, loop rule `Exec.of_cycle`), per-step lemmas, symbolic-execution tactics |
| `Proof/WP.lean` | The `Std.WP` instance of the interpreter's monad, proved adequate; `Leads.of_triple` |
| `Proof/Total.lean`, `Proof/Recursive.lean` | Total correctness (`Reaches`, `TotallyCorrect`), loops with a variant, recursion |
| `Proof/Call*.lean`, `Proof/Compose.lean` | Function summaries (`minirust_call`, `minirust_return`), with new heap allocations (`CallExitH`) |
| `Proof/Layout*.lean`, `Proof/Heap.lean`, `Proof/Slice.lean` | How slices, `Vec`s, lists, trees and shared nodes of any size lie in memory |
| `Proof/Drop*.lean` | What drops do to the memory |
| `Entry.lean`, `Proof/Init.lean`, `Proof/Entry*.lean` | `Entry.call`, which runs one function on given arguments, and the lemma that derives a statement about it from the function's summary |
| `Proof/Constants.lean` | Names of the integer bounds in statements (`U64_MOD`, `I64_MAX`, …) |
| `Library/<Topic>/` | Summaries of the functions of `std` ([`docs/LIBRARY.md`](docs/LIBRARY.md)); `Library/<Topic>.lean` imports a whole topic |
| `Proof.lean`, `Library.lean` | Import the whole proof layer, the whole library |
| `Proof/Fuel.lean`, `Proof/Angelic.lean`, `Proof/TreeBorrows.lean` | Fuel monotonicity; the angelic meaning of `predict`; Tree Borrows equations |
| `src/Examples/` | Example programs (`rust/*.rs` and JSON) and their proofs: `Triples/` (partial correctness), `Total/`, `Slice/`, `Heap/` |
| `src/Harness/Main.lean` | `lake exe minirust-lean` (run one program, or a suite against its manifest) |

Every deviation from the spec is listed in [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md).

## Licenses

Vendored code keeps its upstream licenses (MiniRust, Rust, miri-test-libstd, backtrace-rs: MIT /
Apache-2.0). MiniRust's are in `upstream/minirust/`, rust-lang/rust's in
`LICENSES/rust-lang-rust/`, and the others inside their vendored trees.
