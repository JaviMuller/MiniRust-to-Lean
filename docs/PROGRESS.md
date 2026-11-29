# Progress

_Keep this file current. A fresh session resumes from `CLAUDE.md` plus this file._

## Current state (2026-11-29, session 2)

**Plan step 1: done** (session 1, see git history). **Plan step 2 (proof layer): in progress.**

Step 1 in brief (unchanged): spec port in `src/MiniRustLean/` (everything single-threaded with the
basic memory model; not ported: `check_wf`, threads/locks/atomics, `int2ptr`, Tree Borrows, see
`docs/DEVIATIONS.md`); one `interp` (fuel, explicit oracle, `Outcome` = `TerminationInfo` +
`outOfFuel`/`noBehavior`/`unsupported`/`specPanic`); JSON importer (141/141) and the
`minirust_program` elaborator; runner + `docs/COVERAGE.md`: on `tests/minirust` **86 agree,
0 disagree, 55 unsupported** (52 Tree Borrows, 3 threads/locks/atomics).

### Step 2 status

Done and committed (design in `docs/DECISIONS.md`, 2026-11-29):

- `Proof/Exec.lean`: a program logic over machine steps. `Exec o P Q`, `Leads o I Q m`, the
  **loop rule `Exec.of_cycle`** (proved once, strong induction on fuel),
  `partialCorrect_of_init`. User proofs never mention the fuel.
- `Proof/WP.lean`: the `Std.Do` `WP` instance of `MachineM` (inferred from the transformers) is
  proved adequate (`MachineM.wp_apply`, `triple_iff`); `Leads.of_triple` is the step rule with a
  `Std.Do` triple as premise.
- Lazy symbolic execution: `↓` unfolding + `@[congr] bindK_congr`/`catchK_congr` (simp never
  enters a continuation), `minirust_gen_picks` (oracle answers become variables `a_k` with their
  validity conditions as hypotheses), tactics `minirust_init` / `minirust_step` /
  `minirust_branches` (`Proof/Tactic.lean`).
- **Triples through the step logic** (`src/Examples/Triples/`): `print42_spec`, `max_spec`
  (25 steps; never finished by raw unfolding), `uncheckedAdd_spec`.
- `scripts/check_trusted.sh`: roots chosen by module; 765 roots, only the three standard axioms.

Open:

1. `checkedAdd_spec` (`src/Examples/Triples/CheckedAdd.lean`, not imported yet): step 13, a
   `Switch` on `transmute<u8>(transmute<bool>(1u8 - transmute<u8>(local5.1)))`, makes `simp` hit
   the recursion limit. `count` has the same `Switch` in its loop body. Being diagnosed.
2. `count_spec` (the loop example, needed for the step-3 milestone): the loop header (block 1,
   statement 0) is reached after 10 steps. Plan: invariant `∃ k …, k ≤ 10 ∧ m = T k …`, where the
   template `T` abstracts what changes between iterations: the bytes of `i` and of local 6, the
   `choices` counter, the access list, and the tail of the allocation array (each iteration
   allocates and kills locals 4 and 5). Needs `getElem?` lemmas on `prefix ++ tail` with symbolic
   indices and `decode (encode k) = k` for `u32`.
3. Speed: about 10–16 s of CPU per step (`max_spec`: 416 s). Too slow for agents. Next lever: a
   proved lemma for the fixed part of `Machine.step` in single-threaded states (deadlock check,
   thread pick, race check).
4. Per-construct lemmas: currently the definitional equations of `eval_statement`,
   `eval_terminator`, `eval_value`, `eval_place` (constructor-guarded, in `minirust_unfold`).
   Named `@[spec]` triples per construct on abstract states are still to do.

Environment note: José's Mac suspends while builds run (lid closed?), even under `caffeinate`;
a 7-minute CPU build took 3.5 h of wall time. Measure proofs by CPU time.

## Next (in order)

1. Step 2: the open items above (checkedAdd, count_spec, speed).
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
