# Implementation Brief: A Lean 4 MiniRust Interpreter for Agent-Written Proofs

Nov 27, 2026 · Javier

> Repository note: this is the brief as written by Javier. The "Repository addendum" at the end
> maps it onto this repo (where things live, which corpora are vendored) and adds the rustc MIR
> test suite, which Javier added to the corpora after writing the brief.

## Your task

Build an executable interpreter for MiniRust in Lean 4, faithful to the official MiniRust specification, so that AI agents can later prove Rust programs correct by proving theorems about this interpreter. The interpreter is the trusted semantics of Rust in this project: if it is wrong, every proof built on it is about the wrong language. Faithfulness and provability therefore matter more than speed.

How to read this brief:

- **Decided** means Javier has fixed it: the interpreter-based method, MiniRust as the source semantics, Lean 4, validation against test suites.
- **Recommended** means a design choice from the planning discussion. Follow it unless you find a concrete reason not to, and record the reason.
- **Final** decisions are listed at the end and override anything else in this brief. For a question they do not cover, ask Javier, or make the smallest choice that keeps both options possible.

## Why this interpreter exists

The goal is to verify Hoare triples `{P} s {Q}` for programs in real languages, starting with Rust, without building a dedicated verifier for each language.

Dedicated verifiers (Verus, Prusti, Creusot, Gillian-Rust, RefinedRust and others) share three problems:

- They are very hard to implement.
- They usually cover a small subset of the language, because real semantics are huge and full of corner cases.
- Their soundness is rarely well established, because it is hard to reason about the real semantics of the language.

AI agents can now produce long, difficult proofs in Lean. That opens a different route: write the language's semantics once, as an interpreter in Lean (a deep embedding), and let agents prove properties of that interpreter running the program. Instead of reasoning about a Rust program directly, the agent reasons about `interp_Rust` executing it.

This method is already folklore in industry and research groups, but nobody has characterized how well it works on real languages and state-of-the-art verification problems. Javier's project, **VerificationGym**, fills that gap with two contributions:

1. A benchmark of software-verification problems at 3 difficulty levels, in 4 or 5 languages, each with a tested Lean interpreter of its language.
2. An empirical study of how different AI agents perform on those problems.

**You are building the Rust interpreter for that benchmark.** The other languages' interpreters will share the same infrastructure, so the general parts of your design (monad, outcome type, fuel, proof rules) should not be Rust-specific.

## How the interpreter will be used

Every benchmark problem becomes one Lean theorem about your interpreter. An agent, not a human, writes the proof. The theorem is built from four pieces:

- `s : AST_Rust`, the program, imported automatically from the Rust source (see Pipeline).
- `P : State → Prop`, the precondition, about the input state only.
- `Q : State → Outcome → Prop`, the postcondition, about the final state and the outcome.
- `interp : Nat → AST_Rust → State → (State × Outcome)`, your interpreter, with a fuel argument.

The theorem states partial correctness:

```lean
theorem spec : ∀ (n : Nat) (σ σ' : State) (o : Outcome),
    P σ → interp n s σ = (σ', o) → o ≠ .outOfFuel → Q σ' o
```

The exact signature is yours to refine; nondeterminism adds an oracle argument, for example. What follows from this use:

- **Proofs unfold your definitions.** Every design choice that makes `interp` easier to unfold, simplify and reason about directly lowers what agents can prove. Prefer clarity of structure over cleverness.
- **The same definition is proved about and tested.** There must be exactly one `interp`. No separate "fast" or "reference" version.
- **Outcomes are part of specifications.** Postconditions will say things like "no UB" or "panics only if the index is out of range", so the outcome type must distinguish these cases precisely.
- **Agents need proof rules, not only definitions.** Raw unfolding works for tiny programs and blows up quickly. You will also provide per-construct lemmas and a weakest-precondition layer, all proved sound inside Lean (see Design requirements).

In reasoning terms this is the first Futamura projection: the interpreter specialized to a fixed program `s` is what the agent ends up reasoning about.

## Pipeline

```
 PROGRAM PATH
   Rust source ──rustc (nightly-2026-05-01)──► MIR ──minimize──► MiniRust JSON ──importer──► s : Program (Lean)
                                                                                                │
 SEMANTICS PATH                                                                                 ▼
   MiniRust spec (spec/*.md, specr lang, pinned commit) ──hand port──────────────────────►  interp (Lean)
                                                                                                │
                                              ┌─────────────────────────────────────────────────┴───────────┐
                                              ▼                                                             ▼
 TESTING   compare outcome / stdout / UB message with                       PROOFS   agents prove {P} s {Q} about interp,
           minirun (primary), Miri, native rustc binaries                            via step lemmas and the WP layer
```

The program enters through rustc and `minimize`; the semantics enters through the MiniRust spec. Both meet in one Lean `interp`, whose results are compared with the oracles and which agents reason about.

## Scope and deliverables

The source semantics is **MiniRust** (github.com/minirust/minirust), Ralf Jung's reference interpreter for a core of Rust, written in specr lang, a restricted Rust dialect. MiniRust is a candidate for becoming the official source of truth for Rust's runtime semantics. Real Rust reaches it through `minimize`, a tool in the same repo that hooks into rustc and translates rustc's MIR into MiniRust programs. Desugaring, type and trait resolution, monomorphization and borrow checking are all done by the real compiler.

Deliverables, as one Lake project:

1. **Lean AST** mirroring MiniRust's program representation: `Program`, functions, blocks, statements, terminators, places, value expressions, types, layouts.
2. **JSON importer**: a decoder from the JSON that `minimize --minimize-dump=json` emits into the Lean AST, plus an elaborator or command that turns a JSON file into a Lean term `s : Program` usable in theorems.
3. **Interpreter** faithful to the MiniRust spec at a pinned commit: memory model, values and their byte representation, operators, intrinsics, statements, terminators, function calls, unwinding, and UB checks with their messages. Start with the basic memory model; Tree Borrows comes later.
4. **Proof layer**: per-construct step lemmas, a WP or Hoare layer proved sound against `interp`, and worked example proofs.
5. **Test harness**: a `lake exe` runner that executes the interpreter on an exported test corpus and compares results with the expected ones.
6. **Coverage report**: which spec features are implemented, and pass rates per test corpus.

Out of scope for now: concurrency beyond what MiniRust's single-thread tests need, the full `std` (see Pitfalls), FFI and OS calls, and anything `minimize` cannot translate.

## Design requirements

**Faithfulness**

- Follow the MiniRust spec at a pinned commit, construct by construct. Keep Lean names close to the spec's names and cite the spec file in each definition's docstring, so a reviewer can compare them side by side.
- Port the spec to Lean by hand (an agent-assisted port is fine), one Lean module per spec file, every definition reviewed against its specr source. A specr-to-Lean transpiler is out of scope: it would be a separate project.

**Termination and outcomes**

- No `partial def` in anything a theorem mentions. Use a fuel argument, and return `outOfFuel` when it runs out. Prove fuel monotonicity once: a result reached with fuel `n` is reached with any larger fuel.
- An outcome type with separate cases for normal termination, abort (MiniRust's panics end as "program aborted"), UB with its message, ill-formed program, deadlock, memory leak, and out of fuel. Mirror MiniRust's `TerminationInfo`. Never merge UB and abort.

**Nondeterminism**

- MiniRust is nondeterministic, for example in allocation addresses. Make the interpreter take an explicit oracle or seed. Tests fix it; theorems quantify over it. Do not hide it in a fixed choice that theorems cannot see.

**Structure for proofs**

- Write `interp` in a standard monad stack (state, exceptions for UB and abort, the oracle) and give that monad a `WP` instance for Lean's built-in `Std.WP` framework, so `vcgen` can generate verification conditions (`Std.WP`/`vcgen` replace `Std.Do`/`mvcgen`, which Lean deprecated in 2026; changed 2026-12-01). Default to `Std.WP`; switch to Loom only if non-determinism or divergence is clearly cleaner there, and record why.
- Provide one `@[simp]` equation or `@[spec]` lemma per statement, terminator and expression form, so agents can step through programs symbolically.
- Provide a loop or back-edge rule with an invariant, proved once. `vcgen`'s built-in `for` support does not apply, because MiniRust control flow is a CFG of basic blocks, not `for` loops.
- The interpreter shares no code with the other VerificationGym interpreters. Dependencies: Lean core and `Std`, Mathlib pinned to `v4.36.0` (which brings Batteries), and any other Lake package that makes the code or proofs cleaner, pinned in `lake-manifest.json` and listed with a one-line reason in the README.

  Mathlib rules, to keep the interpreter fast and stable:
  - The executable core of `interp` (values, memory, the step function) uses core and `Std` data structures: `Array`, `ByteArray`, `Std.HashMap`, `Std.TreeMap`, `Int`, `BitVec`. Never `Finset`, `Multiset`, `Finmap`, `Set` or anything `noncomputable` in code that runs.
  - Use Mathlib for lemmas and tactics in the proof layer and in specifications (`ring`, `linarith`, `positivity`, `List`, `Int` and `BitVec` lemma libraries).
  - Import specific modules, never `import Mathlib`, to keep elaboration and build times down.
  - Prefer `simp only [...]` with named lemma sets in the step lemmas, so proofs do not depend on Mathlib's global `simp` set.

**Executability**

- `interp` must compile and run natively (`lake build`, then a `lake exe`), fast enough to run every test in the corpora below.
- Do not use `native_decide` in proofs or rely on it in the proof layer. It extends the trusted base to the compiler.

## Implementation plan

1. **Thin slice, end to end.** Hand-write a Lean interpreter for a MiniRust core: integers, booleans, locals, assignments, `goto` and `switch`, calls, return. Get the JSON importer working on a few `minimize` outputs. Prove two or three small triples, ideally with an agent, to check that the proof story works before scaling up.
2. **Proof layer for the slice.** Add the `WP` instance, the per-construct spec lemmas and the loop rule. Re-prove the step-1 examples through them instead of raw unfolding.
3. **Test harness.** Build the `lake exe` runner and the comparison against expected outcomes on MiniRust's own test corpus (see Testing). From here on, every change is measured by pass rate.
4. **Performance.** Make symbolic execution in proofs and the interpreter at run time fast, guided by profiling, without changing semantics: proof-side changes (simp sets, step lemmas, tactics) leave `interp` alone, and run-time changes go through proved `@[csimp]` equations. No test that agrees with `minirun` may stop agreeing, and no example theorem may change its statement. Plan, profile and bar: `docs/PERFORMANCE.md`.
5. **Faithful spec coverage.** Grow towards the full spec: memory model and pointers, places, ADTs and enums, casts, unsized types and wide pointers, intrinsics, unwinding. Keep porting by hand against the spec, one spec file at a time.
6. **Wider corpora.** Run Miri's test suite and the rustc `run-pass` subset through `minimize`, and report coverage.
7. **Tree Borrows.** Add MiniRust's aliasing model behind the same flag MiniRust uses, `--minirust-tree-borrows`.

Keep the proof layer passing at every step. A new construct is not done until it has its spec lemma.

## Testing and validation

Rust has no official, implementation-independent conformance suite comparable to JavaScript's Test262. Validation is therefore differential: your interpreter must agree with three oracles on the same programs.

- `minirun`, MiniRust's own reference interpreter, run on the same JSON. This is the primary oracle.
- Miri, the Rust project's MIR interpreter.
- Native binaries compiled by rustc, for programs without UB.

Corpora, in the order to use them:

| Corpus | Where | What it checks |
| --- | --- | --- |
| MiniRust Rust-level tests | `tooling/minimize/tests/` in the MiniRust repo: `pass/` (77), `ub/` (54), `panic/` (6) | Real Rust through rustc and `minimize`; expected stdout in `.stdout`, expected error in `.stderr` |
| MiniRust spec-level tests | `tooling/minitest/` (53 files) | MiniRust ASTs built directly in Rust; need a small patch to export them |
| Miri tests | `src/tools/miri/tests/` in rust-lang/rust: `pass/`, `pass-dep/`, `fail/` | Run-pass behaviour and the largest external set of UB tests |
| Standard library tests under Miri | rust-lang/miri-test-libstd: `core`, `alloc` | Real library code; heavy, use last |
| rustc UI tests, run-pass subset | `tests/ui` in rust-lang/rust, files marked `//@ run-pass` | Broad feature coverage; filter out FFI, proc macros, processes, networking, inline asm |

MiniRust test counts are from the repo at commit d55ab41 (26 Nov 2026).

Exporting the MiniRust corpus: `scripts/export_minirust_tests.py` builds `minimize` and `minirun`, dumps every test to JSON with `--minimize-dump=json`, and writes a `manifest.json` with each test's expected outcome (`stop`, `abort` or `ub`), stdout, UB message and machine flags. Run it with `--verify` to check the corpus against `minirun` first. Note that MiniRust exits with code 101 for both UB and abort, so compare outcomes, not exit codes.

Report two numbers per corpus:

- **Translation coverage**: the share of tests `minimize` accepts. This measures MiniRust, not your work.
- **Agreement**: among translated tests, the share where your interpreter matches the oracle on outcome, stdout and UB message.

A disagreement between `minirun` and Miri (common in Miri's `fail/` tests, which use Stacked Borrows) is a semantic difference between the two models, not a bug in your interpreter. Log it separately.

## Definition of done

First milestone (end of plan step 3):

- [ ] JSON importer accepts every program `minimize` emits for MiniRust's `pass/`, `ub/` and `panic/` tests.
- [ ] Interpreter matches `minirun` on outcome and stdout for every test that uses only implemented features; every other test is reported as unsupported with the missing feature named.
- [ ] At least three example triples proved through the WP layer, one of them with a loop.
- [ ] No `sorry`, no `partial def` under `interp`, no `native_decide`, no axioms beyond Lean's standard ones.

Full deliverable:

- [ ] 100% agreement with `minirun` on MiniRust's whole test suite, both the Rust-level tests and the exported `minitest` ASTs.
- [ ] Coverage and agreement numbers reported for Miri's tests, the rustc `run-pass` subset and the rustc MIR tests.
- [ ] Every spec construct has a spec lemma, and the WP layer is proved sound against `interp`.
- [ ] A README mapping each Lean module to the MiniRust spec file it implements, and listing every deviation from the spec.

## Pitfalls and rules of thumb

- **Pin everything.** MiniRust changes often. Pin Lean to v4.36.0 (lean-toolchain: leanprover/lean4:v4.36.0, the latest stable release, 16 Nov 2026). Pin the MiniRust commit, the `specr-transpile` version (0.1.41 at the time of writing) and the nightly in its `rust-toolchain.toml` (`nightly-2026-05-01`, with `rustc-dev`, `rust-src` and `llvm-tools-preview`). `minimize` links against rustc internals and will not build on another nightly.
- **The standard library is the hard part.** Real programs pull in `core` and `alloc` MIR, which is large and slow to execute symbolically. Interpret library MIR where possible, implement intrinsics natively, and keep any hand-written library model small, explicit and listed as trusted.
- **Do not trade faithfulness for provability silently.** If a proof-friendly formulation differs from the spec, prove the two equivalent or record the deviation.
- **Keep proof terms small.** Avoid definitions that `simp` unfolds into huge terms; use `@[irreducible]` and explicit equation lemmas where the spec's helpers are large.
- **Integers and bytes.** MiniRust represents values as abstract bytes with provenance. Model that representation as the spec does; do not shortcut it to Lean `Int` values, or UB tests about uninitialized memory and provenance will pass for the wrong reason.
- **Tests use a fixed seed.** MiniRust's own tests run one execution per seed. Match its choice in tests, and mark the minitest cases that rely on repeated runs (`assert_ub_eventually`, `assert_stop_always`) instead of expecting a single-run match.
- **Don't over-engineer the frontend.** The JSON produced by `minimize` already has the right structure. Mirror it; don't redesign it.

## Decisions and references

Decisions (these replace earlier "Recommended" wording where they differ):

- **Input:** rustc produces the MIR; MiniRust's `minimize` translates it to MiniRust JSON; the Lean interpreter models MiniRust's interpreter and runs that. `minimize` stays MiniRust's own Rust tool; only the interpreter is reimplemented in Lean. The interpreter never reads Rust source.
- **Lean version:** v4.36.0, pinned in `lean-toolchain`.
- **Self-contained:** no code shared with the other VerificationGym language interpreters. Other Lake dependencies are allowed when they make the implementation or the proofs cleaner.
- **Mathlib:** allowed, pinned to Mathlib's `v4.36.0` tag in `lakefile` and `lake-manifest.json`. Use it with the rules in Design requirements so it does not cost runtime performance.
- **Spec port:** by hand, mirroring the spec file by file. No transpiler.
- **WP layer:** Lean's built-in `Std.WP` and `vcgen` by default (was `Std.Do`/`mvcgen`, deprecated by Lean; changed 2026-12-01).
- **Memory model:** the basic model first; Tree Borrows in phase 7, behind `--minirust-tree-borrows`.
- **Other languages:** out of scope for this agent.

References:

- [MiniRust repository](https://github.com/minirust/minirust): the spec (`spec/`), `minimize`, `minirun`, `minitest`.
- [Announcing MiniRust](https://www.ralfj.de/blog/2022/08/08/minirust.html), Ralf Jung.
- [Lean `vcgen` reference](https://lean-lang.org/doc/reference/latest/The--vcgen--tactic/) for `Std.WP`, WP instances and `@[spec]` lemmas (the `mvcgen`/`Std.Do` pages are deprecated).
- [Loom](https://github.com/verse-lab/loom): monad-transformer WP generation with non-determinism (POPL 2026).
- [lean-miri](https://github.com/proofs-rs/lean-miri): an early Lean port of Miri; useful for its MIR exporter and differential tests.
- [Aeneas](https://github.com/AeneasVerif/aeneas) and [hax](https://github.com/cryspen/hax): shallow Rust-to-Lean translations. This project's baseline and contrast, not a dependency.
- [Miri](https://github.com/rust-lang/miri) and [miri-test-libstd](https://github.com/rust-lang/miri-test-libstd): oracle and test corpora.

---

## Repository addendum

Where the brief's pieces live in this repository. Everything upstream is vendored read-only and
pinned in `PINS.toml`; the test suites are in `tests/`, one directory per suite (see
`tests/README.md`).

| Brief item | In this repo |
| --- | --- |
| MiniRust spec at d55ab41 | `upstream/minirust/spec/` |
| `minimize`, `minirun`, `minitest`, `miniutil` | `upstream/minirust/tooling/` |
| MiniRust Rust-level tests | `tests/minirust/` (exported and verified: 141 cases incl. revisions, `minirun` agrees 141/141) |
| MiniRust spec-level tests | `tests/minitest/` (50 test modules; the brief's "53 files" counts helper files) |
| Miri tests | `tests/miri/`, rust-lang/rust @ f53b654a8, the commit of `nightly-2026-05-01` |
| rustc UI tests, run-pass subset | `tests/rustc-ui/` (same commit) |
| **rustc MIR tests** (added by Javier) | `tests/rustc-mir-opt/` (same commit): run the tests with a `fn main` as programs; the `custom_mir` tests exercise MIR constructs directly |
| Standard library tests under Miri | `tests/miri-test-libstd/`: the harness (miri-test-libstd @ b19123a, on the same nightly) and rust-lang/rust `library/` @ f53b654a8 |
| `export_minirust_tests.py` | `scripts/export_minirust_tests.py` (has been run; see `tests/minirust/manifest.json`) |

Javier's guidance on the rustc UI suite: it may need adaptation to remove implementation-specific
details. Do that adaptation in an exporter script that writes to `tests/rustc-ui/`, never by
editing `tests/rustc-ui/upstream/`. Record a reason for every test you exclude or adapt.

The full deliverable's coverage and agreement numbers cover all six suites in `tests/`. Every
suite must be runnable by the Lean runner. Agreement is measured against `minirun` on the
programs `minimize` translates, and reported next to how `minirun` itself does against the
suite's expectations. How to normalise the suites is the agent's decision (see CLAUDE.md).
