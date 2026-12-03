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

All 12 example proofs, `scripts/bench_proofs.py --jobs 4` (sum of per-file wall times, 2026-12-02):
1145 s (benchmark set) → 1086 s (`forIn`/`mapM` equations) → 576 s (`lazyBindK`) → 497 s
(`omega` memo) → 486–491 s (hypothesis selection). Per file after all four: `fibonacci` 110 s,
`max3` 75 s, `factorial` 61 s, `swap` 58 s, `option` 43 s, `heap` 36 s, `count` 29 s, `point`
28 s, `max` 17 s, `checkedAdd` 12 s, `uncheckedAdd` 9 s, `print42` 5 s.

Step 6 proof fixes (2026-12-02, `minirust_init` branching, `minirust_contra`, the `Int.land'`
mask simproc, 15 lemmas in `minirust_simps`): A/B on the same machine at the same time,
`count` + `factorial` + `max3` with `--jobs 3`: 190.5 s before, 195.1 s after (+2.4%). The
whole set measured 639 s that evening against 481.7 s earlier the same day; the three files
alone took 164 s then and 190.5 s (unchanged code) now, so the host (WSL) was ~16% slower.
Compare benchmark runs only with an A/B made at the same time.

Larger programs (2026-12-03; `rustc-ui/mir/alignment/two_pointers`, 121 steps, the largest
probed proof; same-time A/Bs):

| Change | 69 steps (`build/exp`) | whole proof | 12 examples |
| --- | --- | --- | --- |
| Start | 78.7 s (`omega` 25.4 s) | 326 s | 668 s |
| `omega` facts by shared atoms, facts' atoms cached, shape memo, recomposition by lemmas | 55.5 s (`omega` 5.4 s) | 236 s | 587 s |
| list-literal dsimprocs, step lemma chosen by statement kind | 51.0 s | 213 s | 549.5 → 479.6 s |
| `minirust_run` (checkpoints), close attempts only around new hypotheses | | 142 s | 467.3 → 448.6 s |

Profile of the whole proof after both (`-Dprofiler=true`): interpretation (the `simp` calls of
`minirust_exec`) 108 s, kernel type checking 49 s, tactic execution 21 s, `simp` 13 s,
typeclass inference 7.6 s. `minirust/pass/trait_object` (324 steps, the probe's timeout) proves without a limit:
2038 s wall, of which 529 s in the 342 `minirust_exec` calls; peak RSS 9.5 GB. With
checkpoints every 24 steps 1354 s (kernel 130 s), and with close attempts only around new
hypotheses 763 s (`simp` 466 s, kernel 129 s, other tactic work 116 s instead of 683 s). Not helpful: clearing the `noOverlap` facts (−5%), list indexing as
dsimprocs (2× slower steps).

Generic memory model (2026-12-03, the `Memory` class of `mem/interface.md`, the basic model
through it; same-time A/B with `main` checked out in a second worktree, `--jobs 4`, all 12
examples): 433.6 s on `main`; 496.7 s generic as first written (+14.5%: goals 11–15% larger with
the spec's `extra` fields and `(AllocId, ())` provenance, and each memory operation went through
`withMem`, the `ConcurrentMemory` method, `onMemory`, the class method and the instance); 454.7 s
with one equation per machine-level memory operation (`Machine.run'_memStore`, …); 444.4 s with
the basic `allocate` in one equation; 436.7 s (+0.7%) with the basic `deallocate` as one
`if`/`else` chain. StorageLive 32.4 → 33.8 s, StorageDead 21.7 → 23.0 s, loads 64.5 → 59.8 s.
Probe sample (`scripts/proof_probe.py --per-suite 10 --jobs 3`, the same 40 suite programs,
same-time A/B): 40/40 proved on both; 385.9 s on `main`, 406.4 s generic (+5.3%), of which the
symbolic steps 215.5 → 217.0 s (+0.7%): the rest (≈ 1–2 s per program) is outside the steps,
presumably checking the larger terms (`extra` fields, the `M` and instance arguments).

Tree Borrows on top (2026-12-03, `--jobs 4`, against the generic run above, not same-time): the
12 basic-model examples 426.2 s (436.7 s; −2.4%, within noise), so the Tree Borrows lemmas added
to `minirust_simps` and the arity guards of the list dsimprocs cost nothing measurable;
`frozenWrite_spec` (Tree Borrows, 15 steps) 16.6 s. Suites (import + run): minirust 834 ms with
its 52 Tree Borrows tests now running (769 ms before them), Miri 400 ms (359 ms).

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
| `@[csimp]` integer bounds (2026-12-02) | | 72 s | 8.2 s | 0.78 s | 0.58 s | 0.84 s |
| `minirun` (reference) | 103.8 s | > 600 s | > 600 s | 165 s | > 600 s | 65 s |

Test suites (import + run, sum over tests): `tests/minirust` 837 ms (baseline) → 710 ms;
`minirun` 3.6 s. `tests/minitest` 0.1 s; `minirun` 2.3 s.
