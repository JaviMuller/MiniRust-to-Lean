# Performance history (plan step 4)

Before/after numbers of every step-4 change, as recorded when the change was made (details and
method in `docs/PERFORMANCE.md` and `docs/perf/RUNTIME.md`). Proof times are `lake build` seconds
per example file, x86_64, 16 cores; builds ran in parallel with other jobs, so differences under
~10% are noise. Every change kept the per-test gate (`scripts/compare_results.py`) and
`scripts/check_trusted.sh` green.

## Proofs (`lake build` per file, s)

| Change (date) | print42 | uncheckedAdd | checkedAdd | max | count | factorial | fibonacci |
| --- | --- | --- | --- | --- | --- | --- | --- |
| End of step 3 (2026-12-01) | 163 | 254 | 411 | 630 | 1062 | 3156 | 7178 |
| 4.1 curated simp set, `step_run'_single`, lock, omega fact selection (2026-12-01/02) | 45 | 96 | 135 | 179 | 327 | 524 | 954 |
| Measured again before B1/B2 (2026-12-02) | | | | | | 749 | 1936 |
| B1/B2: in-place memory, O(1) allocation hint (2026-12-02) | | | | | | 666 | 1272 |
| Storage step lemmas (2026-12-02) | 40 | 80 | 125 | 142 | 212 | 364 | 609 |
| `stepBody_stmt`, `stepBody_terminator` (2026-12-02) | 19 | 46 | 76 | 79 | 112 | 229 | 410 |
| Steps 4 + 5 integrated (`check_wf` in `init`, concurrency) (2026-12-02) | 25 | 49 | 80 | 83 | 120 | 221 | 376 |
| Lazy unfolding under `run'` (`lazyRun'`) (2026-12-02) | 19 | 31 | 45 | 53 | 66 | 120 | 216 |

Benchmark set added (2026-12-02; `max3`, `swap`, `point`, `option`, `heap`), all 12 files
built in parallel (611% CPU, not comparable with the rows above): `print42` 32, `uncheckedAdd`
50, `checkedAdd` 68, `max` 79, `count` 97, `factorial` 162, `fibonacci` 265, `max3` 218, `swap`
193, `point` 110, `option` 151, `heap` 133; whole build 4:29.

Total `lake build` of all examples (whole project, cached library): 10:13 (storage lemmas),
6:54 (general step lemmas), 6:35 (integration), 3:40 (lazy unfolding).

Symbolic execution of `factorial` (`minirust.profileSteps`, sum over its 64 steps): 267 s (storage
lemmas) → 171 s (`stepBody_stmt`) → 160 s (`stepBody_terminator`) → 125 s (`lazyRun'`, head
steps) → 89 s (`lazyRun'` also simplifying the head's data arguments; mean 1.39 s, slowest
9.5 s).

Measured without effect (kept or reverted as noted in `docs/PERFORMANCE.md`): comparison
hypotheses as `simp` rewrite rules (1%, reverted), `IsEmpty.forall_iff` (removed, no effect),
`decide := true` (no effect), lazy `Except` binds (no effect).

## Interpreter run time (`interp` import + run)

| Change (date) | 8000-iteration loop | `loop_1e6` | `fib_iter_1e5` | `alloc_1e4` | `recursion_1e4` | `array_1e4` |
| --- | --- | --- | --- | --- | --- | --- |
| Spec as written (2026-12-01) | 65 s | > 600 s | > 600 s | 106 s | 135 s | 35 s |
| B1: memory updated in place | 43.5 s | | | | | |
| B1 + B2: O(1) allocation hint | 9.6 s | | | | | |
| B3: cached top address, O(1) overlap check for fresh addresses | 0.64 s | 85 s | 10.0 s | 0.96 s | 0.73 s | 1.0 s |
| `minirun` (reference) | 103.8 s | > 600 s | > 600 s | 165 s | > 600 s | 65 s |

Test suites (import + run, sum over tests): `tests/minirust` 837 ms (baseline) → 710 ms;
`minirun` 3.6 s. `tests/minitest` 0.1 s; `minirun` 2.3 s.
