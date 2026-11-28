# Progress

_Keep this file current. A fresh session resumes from `CLAUDE.md` plus this file._

## Current state (2026-11-28, end of session 1)

**Plan step 1 (thin slice, end to end): done, and the port goes well beyond the slice.**
José asked for the implementation in `src/` and gave the go to implement (the step-1 plan was
written first; see git history `2b39dbe5`).

- Lake project at the root, Lean sources in `src/` (`docs/DECISIONS.md`). Mathlib pinned to
  `v4.36.0` (`fc4f59e`), not imported by the executable core.
- **Spec port** (`src/MiniRustLean/`), one module per spec file, with the basic memory model:
  prelude + libspecr helpers, `mem/{interface,pointer,basic,concurrent,intptrcast}`,
  `lang/{types,syntax,values,representation,machine}`, `lang/step/{operators,expressions,
  statements,intrinsics,terminators}`. Everything single-threaded is ported, including enums,
  unions, wide pointers/slices/trait objects, unwinding and the heap intrinsics.
  Not ported: `check_wf` (well-formed.md), threads/locks/atomics, `int2ptr`, Tree Borrows.
  All in `docs/DEVIATIONS.md`.
- **One `interp`** (`Interp.lean`): `interp fuel prog oracle : Outcome × Machine`, monad
  `ReaderT Oracle (ExceptT Outcome (StateM Machine))`, explicit oracle for every `pick`,
  `Outcome` = spec `TerminationInfo` + `outOfFuel` / `noBehavior` / `unsupported` / `specPanic`.
- **JSON importer** (`Frontend/Json.lean`): imports 141/141 of `tests/minirust/json`.
  **`minirust_program s from "f.json"`** (`Frontend/Elab.lean`) embeds a program as a Lean term,
  one constant per function and per block, with field lemmas for proofs.
- **Runner** (`lake exe minirust-lean run|test`) and `scripts/coverage_report.py` →
  `docs/COVERAGE.md`. On `tests/minirust`: **86 agree, 0 disagree, 55 unsupported**
  (52 Tree Borrows, 3 threads/locks/atomics), 0.6 s for the whole suite.
- **Proof layer (first version)** (`Proof/`): `MachineM.run'` equations, the simp set
  `minirust_unfold` (every interpreter definition), `PartialCorrect` triples, **fuel
  monotonicity** (`interp_mono`, `PartialCorrect.of_add`), the `minirust_exec` tactic.
- **Triples proved** (`src/Examples/Triples.lean`, for all fuel and all oracles):
  `print42_spec` (straight line, 8 steps) and `uncheckedAdd_spec` (UB with the spec's message,
  never abort, 11 steps). `max_spec` (call + `Switch`, 25 steps) and `checkedAdd_spec` (abort,
  17 steps) are written but too slow by raw unfolding: a build with all four ran 78 min without
  finishing. They move to step 2. _Build times: see "Proof performance" below._
- `scripts/check_trusted.sh`: `interp` and all theorems use only `propext`, `Quot.sound`,
  `Classical.choice`, and reach no opaque `MiniRust` constant; no `sorry`/`native_decide`.

## Plan step: 2 (proof layer for the slice) — next

### Proof performance (what step 2 must fix)

The step-1 proofs are raw symbolic execution with `simp`: about 2 s per program step on these
examples, superlinear in the number of steps (the machine state and the oracle terms grow).
Measured: `lake build Examples` with `print42_spec` + `uncheckedAdd_spec` takes about 1 min of
CPU; with `max_spec` and `checkedAdd_spec` added it did not finish in 78 min.
The loop example `rust/count.rs` (151 steps) is not attempted this way. Step 2 replaces this by:

1. a `WP` instance for `MachineM` (`Std.Do`, it is `ReaderT`/`ExceptT`/`StateM`),
2. one named `@[spec]` lemma per statement / terminator / expression form, stated on an
   abstract machine state (not on `interp` of a whole program),
3. a back-edge rule with an invariant for CFG loops, proved once,
4. re-proving `print42_spec`/`uncheckedAdd_spec`, proving `max_spec`, `checkedAdd_spec` and
   `count_spec` (the loop example) through them. Bar: each example builds in under a minute.

Ideas recorded from step 1: generalise oracle answers to variables after each `pick`
(they are nested in later hints/predicates); keep thread picks literal (`run'_pick_zero`).

## Next (in order)

1. Step 2 as above.
2. Step 3 (harness) is mostly in place already: add `minirun` reference results with wall time
   to the exporters (`reference` field), and a timeout category.
3. Step 4: `check_wf`, threads/locks/atomics (3 tests), `int2ptr` (after question 2 below).
4. Export the other suites (minitest first).

## Open questions for Javier

1. **`src/` layout.** All Lean sources are in `src/` (Lake `srcDir`), Lake files at the root
   (José's request). `CLAUDE.md` has been updated to match. OK?
2. **Invalid oracle answers and `int2ptr`.** An oracle answer outside the spec's predicate ends
   the run with `Outcome.noBehavior`, which theorems exclude like `outOfFuel`. The spec's
   `int2ptr` uses the *angelic* `predict` (choose the provenance that makes the program
   defined); a quantified oracle is *daemonic*. Options: (a) a second, existentially quantified
   oracle for `predict`; (b) compute the angelic choice in the interpreter where it is
   decidable. Which do you prefer?
3. **`unsupported` outcome** while the port is incomplete: acceptable as a temporary extra case
   of `Outcome`?
4. **Well-formedness** (`check_wf`) deferred to step 4: OK?
5. **Thread scheduling and addresses in tests.** `minirun` picks randomly; the Lean test oracle is
   deterministic. Results that depend on the choice would be marked in the manifest instead of
   counted as disagreements (none so far).
6. **specr-transpile install.** `export_minirust_tests.py` builds it with `stable`, which fails
   on an old `stable` (1.74 on José's machine). Use the pinned nightly instead (no new pin)?
   (Worked around by installing it once with the nightly into `build/tools`.)

## Environment (checked 2026-11-28, arm64 macOS)

- `elan` 4.2.3, Lean 4.36.0; Mathlib cache from `lake exe cache get`.
- `setup_toolchain.py`: ok. `PINS.toml` hashes are for x86_64 Linux; on other hosts the
  script checks only the commit.
- `export_minirust_tests.py --verify`: ok (141/141, `minirun` agrees 141/141) after installing
  specr-transpile with the nightly (question 6).
- `scripts/minimize.sh` now also sets `DYLD_LIBRARY_PATH` (it did not work on macOS).
- Re-exporting changes the JSON even as values (minimize numbers locals/blocks in hash order);
  the committed exports were kept; docs corrected.

## Pass rates

_From `docs/COVERAGE.md` (regenerate with `python3 -I scripts/coverage_report.py`)._

| Suite | Translated by minimize | minirun = suite expectation | interp = minirun (agreement) | interp = suite expectation |
| --- | --- | --- | --- | --- |
| minirust | 141/141 | 141/141 | 86/141 (0 disagree, 55 unsupported) | 86/141 |
| minitest | — | — | — | — |
| miri | — | — | — | — |
| rustc-ui | — | — | — | — |
| rustc-mir-opt | — | — | — | — |
| miri-test-libstd | — | — | — | — |
