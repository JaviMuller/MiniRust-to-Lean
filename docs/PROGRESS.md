# Progress

_Keep this file current. A fresh session resumes from `CLAUDE.md` plus this file._

## Current state (2026-12-01, session 3)

**Plan steps 1–3: done** (first milestone below). **Next: plan step 4, performance**
(`docs/PERFORMANCE.md`), inserted into `docs/BRIEF.md` on 2026-12-01; the old steps 4–6 are now 5–7.

Step 1 (unchanged): spec port in `src/MiniRustLean/` (single-threaded, basic memory model; not
ported: `check_wf`, threads/locks/atomics, `int2ptr`, Tree Borrows, see `docs/DEVIATIONS.md`);
one `interp` (fuel, explicit oracle, `Outcome` = `TerminationInfo` +
`outOfFuel`/`noBehavior`/`unsupported`/`specPanic`); JSON importer; `minirust_program` elaborator.

Step 2 (unchanged; design in `docs/DECISIONS.md` 2026-11-29/30): step logic `Exec`/`Leads` with the
loop rule `Exec.of_cycle`; `Std.Do` `WP` instance proved adequate (`Proof/WP.lean`); lazy symbolic
execution tactics. Five triples (`src/Examples/Triples/`), CPU time of `lake build` on an idle
machine: `print42_spec` 107 s, `uncheckedAdd_spec` 173 s, `checkedAdd_spec` 289 s, `max_spec`
456 s, `count_spec` (loop) 790 s.

Step 3 (closed 2026-12-01; `docs/DECISIONS.md` 2026-12-01):
- The exporter stores `minirun`'s result and wall time per test as `reference`
  (`--reference-only` refreshes it without re-exporting).
- `lake exe minirust-lean test` runs each test in a child process with `--timeout`/`--jobs`
  (category `timeout`), and imports even the tests with unsupported machine flags.
- `scripts/coverage_report.py` adds interp vs minirun wall time.
- `tests/minirust`: **86 agree, 0 disagree, 55 unsupported (52 Tree Borrows, 3 threads/locks/
  atomics), 0 import errors**. interp import + run 0.8 s vs minirun 3.6 s (89 tests, 16 jobs);
  interp's process wall time is 5.2 s because of a ~20 ms start-up per test.

### First milestone (`docs/BRIEF.md`, Definition of done)

- [x] The importer accepts all 141 programs (the runner imports every one, 0 `import-error`).
- [x] `interp` = `minirun` on outcome and stdout on all 86 tests with implemented features; the
  other 55 are `unsupported` with the feature named.
- [~] Three triples, one with a loop: seven, three with a loop (`count_spec`, `factorial_spec`,
  `fibonacci_spec`). They are proved with
  the step logic (`Exec`/`Leads`), which is proved sound against `interp`. The `Std.Do` WP
  instance is proved adequate and `Leads.of_triple` connects it, but **no example uses a
  `Std.Do` triple or `mvcgen`** (see open question 7).
- [x] Trusted base: `scripts/check_trusted.sh` ok (961 roots; `propext`, `Quot.sound`,
  `Classical.choice` only; no `sorry`/`native_decide`; no `partial def` under `interp`).

### Step 3 addendum: proofs over a program's input (2026-12-01)

Two new examples, proved for **every input whose result fits in a `u64`** (Javier's request):
- `factorial_spec` (`src/Examples/Triples/Factorial.lean`, `rust/factorial.rs`, iterative): for
  all `0 ≤ n ≤ 20`, `print(factorial(n))` stops normally and prints `n!`. `lake build`: 3156 s CPU.
- `fibonacci_spec` (`Fibonacci.lean`, `rust/fibonacci.rs`, dynamic programming keeping the last
  two values): for all `0 ≤ n ≤ 93`, it prints `fib n` (`lake build`: 7178 s CPU). The bound is exact: the loop never
  computes past `fib n` (`fibonacci(94)` aborts on overflow; `minirun` and `interp` agree).
Both quantify over `n` via `minirust_program … abstracting k as x` (the program with `main`'s
constant replaced by `n`), use the loop rule with invariants stated through `u64Bytes`, and need
the new `reduceIntByteRecompose` simproc (decoding an arbitrary `u64`). Both set
`Elab.async false` until the proof layer's lock lands (step 4): the `omega` simprocs' global
state broke under parallel elaboration. Decisions of 2026-12-01 in `docs/DECISIONS.md`.

### Step 4 (performance): first half merged (2026-12-01)

Diagnosis and plan: `docs/PERFORMANCE.md`; decisions of 2026-12-01 in `docs/DECISIONS.md`. Done:
- 4.0: regression gate (`scripts/compare_results.py`, `docs/perf/baseline-minirust.json`),
  `minirust.profileSteps`/`collectSimp`/`fullSimp`, run-time benchmarks (`tests/bench`,
  `docs/perf/RUNTIME.md`).
- `Std.Do` → `Std.WP` port of the WP bridge (`vcgen` evaluated: not competitive as the symbolic
  executor, it does not reduce on concrete program data).
- 4.1: curated simp set `minirust_simps` (~280 lemmas), `simp only`.
- 4.2 (first part): `step_run'_single`, the fixed part of `Machine.step` for one thread.
- A lock around `minirust_exec` (parallel elaboration no longer breaks proofs; `Elab.async false`
  removed); `omega`-decided `=` simprocs.

`lake build` per proof (s; both on a loaded machine), old tactics → step 4: `print42` 163 → 46,
`uncheckedAdd` 254 → 105, `checkedAdd` 411 → 148, `max` 630 → 209, `count` 1062 → 376,
`factorial` 3156 → 749, `fibonacci` 7178 → 1936 (2.4–4.2×). One `print42` step: 18.5 s → 1.5 s.
`check_trusted.sh` ok (964 roots); per-test gate unchanged (86 agree).

Run time: `interp` is faster than `minirun` on every benchmark, but both are **quadratic in the
run length** (dead allocations are kept and every allocation scans them; `docs/perf/RUNTIME.md`).

## Next (in order)

1. Step 4, second half: per-statement step lemmas (4.2; steps on the large loop states of
   factorial/fibonacci still average 14–22 s), the memory refinement for the quadratic run time
   (4.4), a `perf` profile (needs `linux-tools`).
2. Step 5: `check_wf`, threads/locks/atomics (3 tests), `int2ptr` (after question 2 below).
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
4. **Well-formedness** (`check_wf`) deferred to step 5: OK?
5. **Thread scheduling and addresses in tests.** `minirun` picks randomly; the Lean test oracle is
   deterministic. Results that depend on the choice would be marked in the manifest instead of
   counted as disagreements (none so far).
6. **specr-transpile install.** `export_minirust_tests.py` builds it with `stable`, which fails
   on an old `stable` (1.74 on José's machine). Use the pinned nightly instead (no new pin)?
   (Worked around by installing it once with the nightly into `build/tools`.)
7. **WP layer in the milestone.** The brief asks for triples "through the WP layer" (now
   `Std.WP`/`vcgen`). The examples use the step logic instead (raw `Std.Do` triples
   about `Machine.step` did not scale; `docs/DECISIONS.md` 2026-11-29); `Std.Do` is connected
   by the adequacy theorem and `Leads.of_triple`. Does that meet the bar, or should at least one
   example go through `Leads.of_triple` with a `Std.Do` triple proved by `mvcgen`?

## Environment (2026-12-01: x86_64 Linux under WSL, 16 cores; 2026-11-28: arm64 macOS)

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
| minirust | 141/141 | 141/141 | 86/141 (0 disagree, 55 unsupported, 0 import errors) | 86/141 |
| minitest | — | — | — | — |
| miri | — | — | — | — |
| rustc-ui | — | — | — | — |
| rustc-mir-opt | — | — | — | — |
| miri-test-libstd | — | — | — | — |
