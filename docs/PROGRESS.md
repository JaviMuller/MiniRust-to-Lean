# Progress

_Keep this file current. A fresh session resumes from `CLAUDE.md` plus this file._

## Current state (2026-11-30, session 2)

**Plan step 1: done. Plan step 2 (proof layer): done**, except speed (below).

Step 1 in brief (unchanged): spec port in `src/MiniRustLean/` (everything single-threaded with the
basic memory model; not ported: `check_wf`, threads/locks/atomics, `int2ptr`, Tree Borrows, see
`docs/DEVIATIONS.md`); one `interp` (fuel, explicit oracle, `Outcome` = `TerminationInfo` +
`outOfFuel`/`noBehavior`/`unsupported`/`specPanic`); JSON importer (141/141) and the
`minirust_program` elaborator; runner + `docs/COVERAGE.md`: on `tests/minirust` **86 agree,
0 disagree, 55 unsupported** (52 Tree Borrows, 3 threads/locks/atomics).

### Step 2 (design in `docs/DECISIONS.md`, 2026-11-29 and 2026-11-30)

- `Proof/Exec.lean`: a program logic over machine steps. `Exec o P Q`, `Leads o I Q m`, the
  **loop rule `Exec.of_cycle`** (proved once, strong induction on fuel), `Exec.step`,
  `Exec.of_leads`, `partialCorrect_of_init`. User proofs never mention the fuel.
- `Proof/WP.lean`: the `Std.Do` `WP` instance of `MachineM` (inferred from the transformers) is
  proved adequate (`MachineM.wp_apply`, `triple_iff`); `Leads.of_triple` is the step rule with a
  `Std.Do` triple as premise.
- Lazy symbolic execution (`Proof/Tactic.lean`, `Proof/Unfold.lean`): `↓` unfolding and
  `@[congr]` lemmas so that `simp` never enters a continuation, the loop invariant or the
  postcondition; oracle answers become variables (`minirust_gen_picks`); arithmetic on them is
  decided by `omega`-backed simprocs. Tactics: `minirust_init`, `minirust_init_exec`,
  `minirust_step` (`Leads`), `minirust_xstep` (`Exec`).
- Per-construct equations: the definitional equations of `eval_statement`, `eval_terminator`,
  `eval_value`, `eval_place`, … (constructor-guarded) in `minirust_unfold`.
- **Five triples, all through the step logic** (`src/Examples/Triples/`, for all fuel and all
  oracles), CPU time of `lake build`:

  | Theorem | Program | Steps | CPU |
  | --- | --- | --- | --- |
  | `print42_spec` | `print(42)`: stop, prints `42` | 8 | 107 s |
  | `uncheckedAdd_spec` | UB `"overflow in unchecked add"`, never abort | 11 | 173 s |
  | `checkedAdd_spec` | overflow check panics: `Abort`, never UB | 17 | 289 s |
  | `max_spec` | call + `Switch`: prints `7` | 25 | 456 s |
  | `count_spec` | **`while i < 10 { i += 1 }`**: loop rule, prints `10` | loop | 790 s |

- `scripts/check_trusted.sh`: 778 roots (every theorem in `Examples` and `MiniRustLean.Proof`),
  only `propext`, `Quot.sound`, `Classical.choice`; no `sorry`, `native_decide`, opaque constants.

Open (step 2 leftovers, not blocking step 3):

1. **Speed**: 10–20 s of CPU per step; `count_spec` takes 13 min. Too slow for agents on bigger
   programs. Levers: a proved lemma for the fixed part of `Machine.step` in single-threaded
   states; fewer re-simplifications of the unchanged machine state; profiling `simp`.
2. Named `@[spec]` triples per construct on abstract states (today: definitional equations).
3. Loop invariants are written by hand as a full machine template (`CountInv`). A tactic could
   build the template from two symbolic iterations (anti-unification).

Environment note: José's Mac suspends while builds run (lid closed?), even under `caffeinate`;
CPU time is the reliable measure.

## Next (in order)

1. Step 3 (harness) is mostly in place already: add `minirun` reference results with wall time
   to the exporters (`reference` field), and a timeout category. Then the first milestone
   checklist (`docs/BRIEF.md`, Definition of done). Step-2 speed work in parallel.
2. Step 4: `check_wf`, threads/locks/atomics (3 tests), `int2ptr` (after question 2 below).
3. Export the other suites (minitest first).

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
