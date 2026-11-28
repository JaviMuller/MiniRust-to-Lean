# Progress

_Keep this file current. A fresh session resumes from `CLAUDE.md` plus this file._

## Current state (2026-11-28: step-1 plan written, waiting for go; no Lean code yet)

- MiniRust vendored in `upstream/minirust/`; six test suites in `tests/` (pinned in `PINS.toml`).
- `tests/minirust/` exported and verified: 141/141 translated, `minirun` agrees on 141/141.
- Other suites vendored but not exported yet: minitest, miri, rustc-ui, rustc-mir-opt, miri-test-libstd.
- `lean-toolchain` pinned to `leanprover/lean4:v4.36.0` (installed; `Std.Do` + `mvcgen` present).
- **All Lean sources go under `src/`** (José's instruction, 2026-11-28; see `docs/DECISIONS.md`).
- Environment check on this machine (arm64 macOS): see "Environment" below.

## Plan step: 1 (thin slice, end to end): planned, not started

### 1. Lake project skeleton

Lake files stay at the repo root (next to `lean-toolchain`); every Lean source lives in `src/`.

```
lakefile.toml            package MiniRustLean; Mathlib pinned to tag v4.36.0; srcDir = "src" on every target
lake-manifest.json       committed
src/
  MiniRustLean.lean      root import file of the library
  MiniRustLean/
    Prelude/{Main,Target}.lean                ← spec/prelude/{main,target}.md + the libspecr types the spec uses
    Mem/{Interface,Pointer,Basic,Concurrent,IntPtrCast}.lean   ← spec/mem/*.md
    Lang/{Syntax,Types,Values,Representation,Machine}.lean     ← spec/lang/*.md
    Lang/Step/{Expressions,Statements,Terminators,Operators,Intrinsics}.lean ← spec/lang/step/*.md
    Interp.lean                               the one `interp` (fuel loop over `Machine.step`)
    Frontend/Json.lean                        decoder for miniutil's serde JSON
    Frontend/Elab.lean                        `minirust_program name from "file.json"` → `name : Program`
    Proof/...                                 step equations for the slice (the WP layer is step 2)
  Examples/              .rs sources, their minimize JSON, and the step-1 triples
  Harness/Main.lean      `lake exe minirust-lean <program.json> [machine flags]`; becomes the suite runner in step 3
scripts/check_axioms.sh  greps for sorry/partial/native_decide and runs `#print axioms` on the main theorems
```

Targets: `lean_lib MiniRustLean` (executable core: imports core/`Std` only, plus `Lean.Data.Json`
in `Frontend/`), `lean_lib Examples` (may import Mathlib modules), `lean_exe minirust-lean`.

### 2. Core types

- **Outcome** (`Prelude/Main.lean`): `TerminationInfo` exactly as the spec (`Ub msg`, `MachineStop`,
  `Abort`, `IllFormed msg`, `Deadlock`, `MemoryLeak`). `Outcome` adds what the spec has no value
  for: `outOfFuel`, `noBehavior` (the oracle's answer to a `pick`/`predict` fails the spec's
  predicate, so no such execution exists; see question 2) and, only while the port is incomplete,
  `unsupported feature`.
- **Monad**: `ExceptT TerminationInfo (StateM σ)`, state under exceptions, because the spec
  mutates `&mut self` and then throws: the machine (and its stdout) must survive UB, abort and
  `Exit` so postconditions can talk about it. `Std.Do` already has `WP` instances for this stack.
- **Nondeterminism**: an explicit `Oracle` argument of `interp`, consulted through one function
  that ports libspecr's `pick(distr, pred)` / `predict(pred)`: the oracle proposes, the
  interpreter checks the spec's predicate. A choice counter lives in the state. Tests use one
  fixed deterministic oracle (first-fit addresses, lowest enabled thread); theorems quantify over it.
- **Fuel**: `Machine.step` is total and fuel-free (expression evaluation is structural recursion
  on the AST). `interp fuel prog oracle : Machine × Outcome` runs `Machine.new` and then at most
  `fuel` steps. Fuel monotonicity is proved once in step 1.
- **Memory**: abstract bytes with provenance and `BasicMemory`, ported as in the spec
  (`AbstractByte`, `Allocation`, `check_ptr`, `load`, `store`, `allocate`, `deallocate`,
  `leak_check`), behind the spec's `Memory` interface so Tree Borrows can be added in step 6
  without touching the machine. `Machine` keeps the spec's shape (threads, `ConcurrentMemory`
  access list, `intptrcast`, `global_ptrs`/`fn_ptrs`/`vtable_ptrs`, stdout/stderr as byte buffers).
- **Maps**: libspecr's `Map`/`Set`/`List` get thin wrappers in `Prelude` with a small lemma API
  (first choice: association lists/arrays that `simp` can compute through), so the
  representation can change later without touching the spec port.

### 3. AST and JSON importer

- **AST: all of `syntax.md`, `types.md` and `mem/pointer.md` now**, not just the slice. It is
  about 600 lines of data types, and it lets the importer be complete from the start.
- **Importer: the whole format**, mirroring the serde derives (maps as `[[k, v], …]`, names as
  integers, externally tagged enums, arbitrary-precision `Int`). Target for step 1: **import
  141/141** of `tests/minirust/json`, checked by the harness.
- `minirust_program` command: parses the JSON at elaboration time and defines `s : Program` as a
  Lean term (derived `ToExpr`), for use in theorems.

### 4. Interpreter slice

Census of the 141 exported programs: every one uses tuples, raw and fn pointers, `Deref`,
`StorageLive/Dead`, `Call`, `Return` and the `Exit`/`Abort` intrinsics (the `start` wrapper that
`minimize` emits). So the brief's "integers, booleans, locals, assignments, goto, switch, calls,
return" needs this much around it to run any real program:

- Types/values/representation: `Int`, `Bool`, `Ptr` (thin), sized `Tuple`; `encode`/`decode`
  with the spec's validity checks.
- Value expressions: `Constant` (`Int`, `Bool`, `FnPointer`, `PointerWithoutProvenance`),
  `Tuple`, `Load`, `AddrOf`, `UnOp` (`Int`, `Cast IntToInt`/`Transmute`), `BinOp` (`Int`,
  `IntWithOverflow`, `Rel`). Place expressions: `Local`, `Deref`, `Field`.
- Statements: `Assign`, `PlaceMention`, `Validate`, `Deinit`, `StorageLive`, `StorageDead`.
- Terminators: `Goto`, `Switch`, `Unreachable`, `Call`, `Return`, `Intrinsic`
  (`Exit`, `Abort`, `Assume`, `PrintStdout`, `PrintStderr`), and the unwinding ones
  (`StartUnwind`, `StopUnwind`, `ResumeUnwind`, `GetUnwindPayload`): panics need them and they
  are a few lines each.
- Everything else ends as `unsupported <feature>`. So do `--minirust-tree-borrows` runs (step 6).
- Not ported in step 1: `check_wf` (`well-formed.md`, 935 lines). Logged as a temporary
  deviation; `minimize` output is well-formed. Ported in step 4.

Expected reach: about 40 of the 141 programs use only these constructs, about 25 of them without
Tree Borrows flags. Bar for step 1: those agree with `minirun` when run by hand through
`lake exe minirust-lean`; the systematic comparison is step 3.

### 5. Triples to prove in step 1 (raw unfolding + step equations; re-proved through WP in step 2)

Each is a tiny Rust file in `src/Examples/`, translated by `scripts/minimize.sh`, imported with
`minirust_program`, and stated for every oracle and every fuel, in the brief's partial-correctness
form:

1. **Straight line**: `print(40 + 2)`: the outcome is `MachineStop` and stdout is `"42\n"`.
2. **Call + switch**: `fn max(a, b)` called from `main`, result printed: `MachineStop`, stdout is
   the maximum. Exercises call, return, `Switch` and the comparison operators.
3. **UB is not abort**: `unchecked_add` overflowing: the outcome is `Ub` with the spec's exact
   message, never `Abort`; and the checked `+` variant ends in `Abort`, never `Ub`.

Plus: fuel monotonicity of `interp`, and one `@[simp]` step equation per construct in the slice.
The loop example waits for the loop rule in step 2.

### 6. Docs updated in the same step

`CLAUDE.md` and `README.md` layout sections (paths gain the `src/` prefix), `docs/DECISIONS.md`,
`docs/DEVIATIONS.md`, README dependency list.

## Environment (checked 2026-11-28, arm64 macOS)

- `elan` 4.2.3, Lean 4.36.0 installed. `Std.Do` is in the toolchain.
- `PINS.toml` pins hashes for `x86_64-unknown-linux-gnu`; `setup_toolchain.py` skips the hash
  check on other hosts and only checks the commit.
- `setup_toolchain.py`: ok (`nightly-2026-05-01` = rustc 1.97.0-nightly f53b654a8, all components).
- `export_minirust_tests.py --verify`: ok, translated 141/141, `minirun` agrees on 141/141,
  after one workaround: the script installs `specr-transpile` with the `stable` toolchain, and
  this machine's `stable` is rustc 1.74.1, too old for its dependencies (`toml_parser` needs
  1.76). I installed it once with the pinned nightly into `build/tools`
  (`RUSTUP_TOOLCHAIN=nightly-2026-05-01 cargo install --locked specr-transpile@0.1.41 --root build/tools`);
  the script then skips the install. Not changed in the script yet (question 6).
- Re-exporting changes the JSON even as values: `minimize` numbers locals and blocks in hash
  order, so exports are equal only up to renaming. The committed exports were kept; the docs that
  said "compare as values" were corrected (`tests/README.md`, `CLAUDE.md`).

## Open questions for Javier

1. **`src/` layout.** Lean sources are in `src/` (Lake `srcDir`), Lake files at the root. This
   differs from the layout recommended in `CLAUDE.md`; I will update `CLAUDE.md` to match. OK?
2. **Invalid oracle answers.** The spec's `pick` has "no behavior" when no choice satisfies the
   predicate. With an explicit oracle, an answer that fails the predicate needs an outcome. I
   propose `Outcome.noBehavior`, excluded in theorems like `outOfFuel`. The alternative, repairing
   the answer inside the interpreter, would hide a choice from theorems. OK?
3. **`unsupported` outcome** while the port is incomplete: acceptable as a temporary extra case
   of `Outcome` (removed when step 4 is complete)?
4. **Well-formedness** (`check_wf`) deferred to step 4: OK, or do you want it before the first
   milestone?
5. **Thread scheduling and addresses in tests.** `minirun` picks randomly (libspecr); the Lean
   test oracle will be deterministic. Results that depend on the choice (e.g. a data race found
   only under some schedules) will be marked in the manifest instead of counted as disagreements.
6. **specr-transpile install.** `export_minirust_tests.py` builds it with `stable`, which fails
   on an old `stable` (1.74 here). Should the script use the pinned nightly instead (no new pin,
   already installed), or require `stable` ≥ 1.76?

## Next

- Get the go on this plan, then implement step 1 in the order: lakefile → Prelude/AST → JSON
  importer (141/141) → memory + slice interpreter → hand-run slice tests → triples.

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
