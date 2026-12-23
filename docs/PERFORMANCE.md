# Performance (plan step 4)

Plan step 4 makes the two things agents depend on fast: **symbolic execution in proofs** (today
10–20 s of CPU per machine step) and the **interpreter at run time** (today fine on
`tests/minirust`, not yet measured on large programs). It comes after the harness (step 3), so
every change is measured, and before the spec coverage work (step 5), which adds many constructs:
each new construct should get the fast proof path from the start.

## Status (2026-12-01)

Done: 4.0 (gate, baselines, profiling options, run-time benchmarks), 4.1 (curated simp set), the
first part of 4.2 (`step_run'_single`), the lock and the `=` simprocs, the `Std.WP` port. Proofs
are 2.4–4.2× faster (`docs/PROGRESS.md`). Open: per-statement lemmas (4.2), 4.3 as measured, and
the run-time refinement (4.4; `docs/perf/RUNTIME.md`: the interpreter is quadratic in the run
length, like `minirun`).

## Diagnosis: the way proofs are written, or the implementation and tactics?

**The implementation and the tactics.** The straight-line proofs are three lines
(`refine partialCorrect_of_init ?_ fuel; minirust_init; repeat minirust_step`); there is nothing
to write differently. All the CPU time is spent inside one `minirust_step`:

| Where the time of one symbolic step goes (profile below) | Share | Whose |
| --- | --- | --- |
| `simp` searching the default `@[simp]` set (all of Mathlib) at every subterm | ~75% | tactic configuration (`minirust_simp`) |
| unfolding the whole `Machine.step` (deadlock check, thread pick, data-race reset, dispatch through `eval_terminator`/`eval_statement`/`eval_intrinsic`) | ~20% | interpreter structure + the absence of per-construct lemmas |
| `omega` simprocs | ~9% (overlaps the above) | tactic |
| kernel checking of the final proof term | < 1% | — |

A proof writer can only influence two things, and neither is the main cost:

- **How much is re-executed per development iteration**: every edit of a proof re-runs all
  steps before it. Split long proofs into lemmas (prefix up to a loop header, one loop
  iteration, exit), so that an edit re-runs one piece. This costs nothing at check time.
- **Loop invariants:** today an invariant spells out the whole machine (`CountInv`, about 50 lines).
  That is costly to write, not to check. Plan item 4.2 adds lemmas so that an invariant can
  name only what the loop changes.

Instructions for proof writers, valid today and after this step:

1. Use the tactics (`minirust_init`, `minirust_step`, `minirust_xstep`, `minirust_exec` +
   `minirust_branches`). Never call `simp`/`simp [*]` with the default set on a machine goal, and
   never `unfold`/`decide` the interpreter by hand: that is exactly the 75%. To run to the
   end, use `minirust_run` rather than `repeat' minirust_step`: same steps, with a checkpoint
   (a separate theorem) every 24 steps, which keeps long proofs linear (2026-12-03).
2. Write loop invariants as named `def`s (so `simp` does not rewrite them), and split on the loop
   guard (`by_cases`) before stepping into the body (`docs/DECISIONS.md`, 2026-11-30).
3. Split a proof with loops into lemmas: prefix to the loop header, invariant preserved by one
   iteration, exit. Each is checked separately and re-run only when it changes.
4. When `simp` gets stuck on arithmetic about oracle answers or loop counters, add the facts as
   hypotheses (the `omega` simprocs use them). Do not add `simp` lemmas locally; report the
   missing lemma so that it goes into the shared set.

## Rules

1. **Semantics are preserved, by proof wherever the definition changes.** There is still exactly one
   `interp` (CLAUDE.md rule 4), and it keeps the spec's structure (rule 5). Proof-side speed-ups
   (simp sets, lemmas, tactics) do not touch it. A run-time speed-up that changes what the
   compiled code does goes through `@[csimp]`: a faster definition `f_fast` plus a proved
   theorem `f = f_fast`. The compiler then uses `f_fast`, while proofs and the kernel still see
   the spec-shaped `f`. Never use `@[implemented_by]` or `@[extern]`: their equality is
   unchecked, so they would add to the trusted base. If a data structure itself has to change
   (e.g. `Map` from `List` to `Std.TreeMap`), that is a refinement: prove it equivalent to the
   old definition, and log it in `docs/DEVIATIONS.md` if the spec-shaped version goes away.
2. **No test regresses.** Before the step starts, the runner's per-test results for every
   exported suite are saved as a baseline (`docs/perf/baseline-<suite>.json`).
   `scripts/compare_results.py` fails if a test that was `agree` is anything else, or if a test
   becomes `disagree`, `timeout` or `import-error`. That is a set inclusion test per test id, not
   only a comparison of totals. Every change in this step runs it.
3. **No proof regresses.** The statements of all example theorems stay as they are; only proof
   scripts may change. `lake build` and `scripts/check_trusted.sh` pass at every commit.
4. **Measure before and after every change.** Use the benchmarks below, on an otherwise idle
   machine (concurrent builds distort CPU times by 1.5–2×). Each commit records its numbers in
   `docs/perf/HISTORY.md`.

## Profile today (2026-12-01, x86_64, Lean 4.36.0)

### Proofs

`print42_spec` (8 steps) with `set_option profiler true`: 157 s elaboration, of which:

| Phase | Time |
| --- | --- |
| `simp` (one call per step, 6–20 s each) | **148 s** |
| typeclass inference | 5.1 s |
| kernel type checking | 0.9 s |
| everything else (tactic code, `omega` proof terms, sharing) | ~2 s |

The kernel is not the problem; `simp` is. Then the same `simp` call on one step (step 3 of
`print42`, a goal of about 700 nodes with 34 hypotheses), one ingredient removed at a time:

| Variant of the `minirust_simp` call | Time |
| --- | --- |
| as today: default simp set + `minirust_unfold` + hypotheses (`*`) + `decide := true` | 16.1 s |
| without `decide` | 16.5 s |
| without the hypotheses | 15.9 s |
| without the 12 `omega` simprocs | 14.8 s |
| **`simp only`: no default simp set** | **3.9 s** |
| only the `↓` unfoldings and `run'` equations | 3.1 s |

Reading:

- **About 75% of every step is spent searching the default `@[simp]` set**, which includes all of
  Mathlib's lemmas, at every subterm. `simp?` shows that the step uses only about 80 lemmas from
  it: logic (`and_true`, `imp_self`, `forall_eq`, …), `Bool`, `List`/`Option`/`Except`, and the
  monad laws.
- The remaining ~3.5 s is the unfolding of the **whole `Machine.step` on every step**: deadlock
  check, thread pick, data-race reset (`List.any` over the threads), then dispatch through
  `eval_terminator`/`eval_statement`/`eval_intrinsic` (`Terminator.rec`, `Statement.rec`,
  `IntrinsicOp.rec`, `_sparseCasesOn`: hundreds of iota reductions). Defeq checks during matching
  account for most of the 35k unfoldings of `AllocId.id`, 19k of `MachineM` and 14k of
  `Machine.active_thread`.
- The hypotheses are tried as rewrite rules at every subterm (13 of them, 2,663 failed attempts
  each), but that costs little (0.2 s). The `omega` simprocs cost about 9% (1.3 s).
- The goal is small (73 distinct subterms before the step, 75 after), so term blow-up is not
  the issue for straight-line code. It still has to be checked on `count_spec`, whose
  invariant holds the whole machine.

### Interpreter

`tests/minirust`, 89 tests run by both interpreters, 16 parallel jobs:

| | Total | Median per test |
| --- | --- | --- |
| `minirun` (process wall time) | 3.6 s | 11 ms |
| `interp`, import + run (inside the child) | 0.8 s | 1 ms |
| `interp`, process wall time | 5.2 s | 52 ms |

The interpreter itself is about 5× faster than `minirun` on this suite. The gap in the other
direction is process start-up: the runner binary is 124 MB and takes about 20 ms to start
(68 MB RSS, initialising the `Lean` modules the JSON importer pulls in), against about 1 ms for
`minirun`. The heaviest tests are small (`ub/ptr_byte_order_matters`: 349 ms against 842 ms
for `minirun`). There is no data yet on long-running programs (loops of 10^6 steps, large
allocations, the std-heavy Miri and rustc tests), which is where asymptotic costs would show:
`Map` is an association list, every `pick` searches the allocation array for overlaps, and
values are encoded byte by byte.

## Plan

### 4.0 Benchmarks and the regression gate (first)

1. `scripts/compare_results.py <base.json> <new.json>`: the per-test gate of rule 2. Save the
   baselines `docs/perf/baseline-<suite>.json`.
2. `scripts/bench_proofs.py`: builds each example theorem on its own, sequentially, with
   `profiler true`, and writes CPU time per theorem, `simp` vs kernel vs typeclass time, and
   **time per symbolic step**. For per-step times, a `minirust.profileSteps` option makes
   `minirust_step`/`minirust_xstep` log the step number, time and goal size. Output in
   `docs/perf/proofs.json`, plus a summary table in `HISTORY.md`.
3. The proof benchmark: the five example triples plus `factorial_spec` and `fibonacci_spec`
   (`src/Examples/Triples/{Factorial,Fibonacci}.lean`: loops over arbitrary `u64` values, overflow
   checks, quantified over the input `n`; 17 + 21 + 24 and 30 + 34 + 25 machine steps). These are the
   most demanding examples: about 25 s of CPU per step on an idle machine, 40–70 s with two
   proofs checking in parallel; about 15 minutes of CPU per proof.
4. A run-time benchmark set `tests/bench/` (exported like the other suites, with `minirun` as
   the reference): long loops (10^5–10^7 steps), many and large allocations, deep recursion, big
   arrays and slices, string formatting through std, plus the slowest tests of each exported
   suite. `run-one` also reports the number of machine steps, which gives time per step.
5. A native profiler for the compiled interpreter (`perf` on Linux; it needs
   `linux-tools` in WSL, to be installed by Javier). Use it only on the benchmark set, to
   find the hot functions before changing any of them.

### 4.1 Proofs: a curated simp set (biggest measured win)

Replace the default simp set in `minirust_simp` by a named set `minirust_simps`: the
`minirust_unfold` definitions and simprocs, plus the general lemmas symbolic execution needs. To
get the lemma list, run `simp?` on every step of every example (a `minirust_step?` variant that
prints the used lemmas) and take the union. Then add the obvious neighbours of each family
(e.g. the whole `Bool.*_eq_true` group), so that new programs do not get stuck. Keep a fallback
`minirust_step!`, which uses the default set for a single step, for when the curated set is not
enough; log every case that needs it as a missing lemma.
**Expected:** about 4× per step (16.1 s → 3.9 s measured for `simp only`).

### 4.2 Proofs: lemmas for the fixed part of a step and for each construct

1. **Single-threaded step lemma:** for a machine with one thread, enabled and without locks,
   `Machine.step` equals the data-race reset followed by the evaluation of the active frame's
   next statement or terminator. Proved once; it removes the deadlock check, the thread pick
   and the `List.any` from every step.
2. **Per-construct step lemmas** (`@[minirust_step]`): one per statement, terminator and intrinsic
   (`step_assign`, `step_storageLive`, `step_goto`, `step_switchInt`, `step_call`,
   `step_return`, `step_print`, …). Each is stated on an abstract frame whose next statement is
   that construct (a hypothesis found by a `simp` discharger or a simproc on the program). `simp`
   then rewrites a step straight to its effect, without dispatching through
   `eval_statement`/`Statement.rec`. These are the brief's "spec lemma per construct" (a step-2
   leftover and a full-deliverable item). Adding them now also gives step 5 the template for
   every construct it ports.
3. Make the large helpers `@[irreducible]` (layout, encode/decode, `check_ptr`) wherever an
   equation lemma covers what proofs need, so that defeq checks during matching stop unfolding
   them (the `AllocId.id`, `MachineM` and `Machine.active_thread` counts above).

**Target after 4.1 + 4.2:** `count_spec` ≤ 3 min (today 790 s), measured with
`bench_proofs.py`. Beyond that, proofs and `interp` as fast as possible with changes that are
general (no tuning to the measured programs; measured on the benchmark set below) and keep the
semantics. (An earlier per-step target, ≤ 2 s of CPU per step, was dropped by Javier on
2026-12-02.)

### Gaps found while proving `factorial_spec` and `fibonacci_spec` (2026-12-01)

- **Equality on symbolic integers is not decided.** The `omega` simprocs decide `≤`/`<` but not
  `=`, so `if n == 0` with `1 ≤ n` in context stalls until `n ≠ 0` is added by hand. Add
  `reduceIntEqByOmega`/`reduceNatEqByOmega` (decide `a = b` when `omega` proves it or its
  negation), measured like every other change.
- **Parallel elaboration corrupts the `omega` simprocs' state** (the `maxRecDepth` failures of
  `factorial_spec`/`fibonacci_spec`): the facts and cache are global, and Lean elaborates the
  theorems of a file in parallel. Worked around with `set_option Elab.async false` in the two
  files; fixed by a lock around `minirust_exec`'s `simp` call (step-4 branch).
- **Fixed in the proof layer:** `minirust_intro1` did not see a `∀` wrapped in `mdata`, so a step
  that allocates two locals left its hypotheses un-introduced.
- **Writing the invariant is the main manual cost**: the machine template is copied from a
  printed proof state (50–100 lines). 4.2's step lemmas, and a tactic that generates the
  template from the state at the loop header, would remove most of it.

### 4.2 status (2026-12-02): storage statements done

Micro-benchmarks (one `minirust_exec` on a loop state of `factorial_spec`, other parts held fixed)
showed that a storage step's 4–6 s were not the allocation itself: `simp` spent them on the
generic path, looking up the frame, the local and its type through `Map.get?` on symbolic
frames and closing the error branches one by one. The lemmas `stepBody_storageLive_fresh`,
`stepBody_storageLive_live`, `stepBody_storageDead_live` and `stepBody_storageDead_dead`
(`Proof/Step.lean`) state a storage step directly as its memory operation followed by
`afterStmt` (frame update, `next_stmt + 1`, data-race check). `minirust_exec` tries them with
`rw` after `step_run'_single`; their side conditions (the statement, whether the local is live,
its type and layout) are closed by `rfl` on the concrete program. Measured: the same goal
5.1 s → 0.29 s; `lake build` of `factorial` 666 → 364 s, `fibonacci` 1272 → 609 s. The other
hot steps (assignments with `Load`/`BinOp`/`Tuple`, `Switch`, `Return`, `Call`) get the same
treatment next.

Then (same day) two general lemmas: `stepBody_stmt` (any other statement: its evaluation, then
`next_stmt + 1` and the data-race check) and `stepBody_terminator`. The first loop assignment of
`factorial` 7.4 s → 2.9 s; the terminator lemma saves ~10% (a terminator's cost is in its
evaluation). `lake build` (with another build running): `print42` 40 → 19 s, `factorial` 364 →
229 s, `fibonacci` 609 → 410 s, `count` 212 → 112 s, `max` 142 → 79 s. The profile line now also
reports the `omega` simprocs (calls, proved, cache hits, time): at most ~15% of a step.

**What is left** in the slow loop steps (8–14 s: assignments and switches on symbolic `u64`
values): `set_option diagnostics true` on one of them shows ~16 000 `f a =?= f b` defeq
heuristics on `instHAdd` and ~35 000 reducible unfoldings of `Prod.fst`, `Place.ptr`,
`Pointer.thin_pointer`, `Size`, `Align`: `simp` unifying lemma patterns with arithmetic and
pointer projections inside the machine. Counting `simp`'s unification attempts
(`trace.Meta.Tactic.simp.unify`) showed every comparison hypothesis tried ~800 times per step
(`*` turns `0 < a_10` into a rewrite rule), which matches the `instHAdd` count; but passing `simp`
only the non-comparison hypotheses (the comparisons still reach the `omega` simprocs) changed the
whole `factorial` file by 1% (162.4 → 160.6 s of symbolic execution): those attempts fail fast
and are not the cost. Reverted. Lean's profiler puts the whole step in `simp` (13 s, of which
`omega` ~1 s), and `trace.Meta.Tactic.simp.rewrite` counts only ~2000 successful rewrites per
step (most: `imp_false` on the conditions of compiled `match`es, `List.length_cons`, unfoldings):
~6 ms per rewrite. The cost is therefore the traversal of the large machine term that every
rewrite produces anew (the state threaded through the step is a new term, so `simp`'s cache does
not help), not lemma matching. This points to 4.3's "unchanged state" item (keep the machine as a
variable with field equations, so that a step only rebuilds the fields it changes) as the next
large gain; smaller ones: find the lemmas whose patterns trigger the rest
(`collectSimp`, then removing candidates), and lemmas for `Load` of a local at an integer type.

### Lazy unfolding under `run'` (2026-12-02)

Micro-benchmarks of one slow loop step (`Assign (Local 2) (Load (Field (Local 10) 0))`, 10.2 s)
ruled out, one at a time: comparison hypotheses as rewrite rules (above), failed `IsEmpty`
side conditions (6 800 discharger calls, cheap; the lemma is removed from `minirust_simps`
anyway), `decide := true`, and continuations of `Except` binds. The pieces of the step were
cheap alone (the place `Local 10` 0.2 s) but expensive together (`Field (Local 10) 0` 2.9 s), and
the rewrite trace showed `simp` working on code of continuations with free variables
(`List.lookup … frame.locals = some ptr → False`, `frame` bound). Cause: on
`(eval_place F).run' o m`, `simp` descends into the argument `eval_place F` first, unfolds it to
its `do` block and simplifies the whole block, continuations included, as a `MachineM` value;
only afterwards does `run'_bind` split it into the lazy `bindK`. Every operation's code was
simplified twice, generically and then concretely.

Fix: the simproc `lazyRun'` (`Proof/Triple.lean`, a `↓` simproc of `minirust_simp`) advances the
code of `x.run' o m` by one head step before `simp` descends: a `match` (after simplifying its
discriminants), one rewrite of the `simp` set, or else the head's data arguments
(`b.terminator` in `eval_terminator b.terminator`). Results are unchanged (same goals). A
global `@[congr]` lemma that stops descent altogether gave the same gain in the benchmark but
would also stop the `simp only [stepBody, …]` proofs of the step lemmas; it is not needed.

Measured: the slow step 10.2 → 5.1 s; the `factorial` file 191 → 107 s, mean step 1.39 s (64
steps); `lake build` of all examples 6.5 → 3.7 min: `fibonacci` 376 → 216 s,
`factorial` 221 → 120 s, `count` 120 → 66 s, `max` 83 → 53 s, `checkedAdd` 80 → 45 s,
`uncheckedAdd` 49 → 31 s, `print42` 25 → 19 s. Slowest steps left: `Return` (9.5 s), `Call`
(5.6 s), `PrintStdout` (5 s), loads of symbolic `u64` values (decoding the bytes, ~2 s each).

### Benchmark set: one example per construct (2026-12-02)

To keep the optimisations general, the proof benchmarks now include one program per construct
the first seven examples did not exercise, each proved for all inputs (`minirust_program …
abstracting` over several constants): `swap` (`&mut` references: `AddrOf`, pointer bytes,
`Deref`), `point` (a struct by value), `option` (`match` on `Option<i32>`), `heap` (the
`allocate`/`deallocate` intrinsics, raw pointers, the leak check), and `max3` (Javier's
example: `max_3(a, b, c)` with `if`s, three paths). Every one of them exposed a gap of the
proof layer; all fixes are general:

- **Symbolic comparisons stored in a `bool`.** `decodeBool` was unfolded before its bytes were
  known (in code simplified generically), so `Init (if c then 1 else 0)` could not be decoded
  back. Now `decodeBool` is evaluated by equations on the shape of the byte list
  (`decodeBool_ite` gives `Bool (decide c)` without a case split).
- **Control flow on symbolic data.** A `Switch` on such a boolean left the next block symbolic.
  `minirust_exec_split` (in `minirust_step`) splits the proof on the condition when a step is
  stuck, normalises the machine state with the new hypothesis and runs the step in both cases;
  when the threads' control state is already symbolic it splits before running the step (the
  generic path cost ~24 s per branch).
- **`omega` and the spec's abbreviations.** Comparisons at type `Address` (`abbrev := Int`),
  e.g. the null test of a pointer, were unknown atoms to `omega`. Goals and facts are now
  restated over `Int`/`Nat` (`unfoldNumAbbrevs`).
- **Curated `simp` set.** Missing lemmas for pointer bytes (`head?`, `getLast?`), structs (field
  offsets with `take`/`drop`) and enums (the discriminant written through `StateT`,
  `liftResult` outside `MachineM`), found with `minirust.collectSimp`; the `Variant` accessors
  were missing from `minirust_unfold`.

`lake build` with all 12 proofs in parallel (611% CPU, so slower per file than the runs above):
`fibonacci` 265 s, `max3` 218 s, `swap` 193 s, `factorial` 162 s, `option` 151 s, `heap` 133 s,
`point` 110 s, `count` 97 s, `max` 79 s, `checkedAdd` 68 s, `uncheckedAdd` 50 s, `print42` 32 s;
whole build 4:29.

### Lazy continuations, loops, `omega` memo, hypotheses (2026-12-02)

Measured with `scripts/bench_proofs.py --jobs 4` (all 12 example proofs, `lake env lean` per file;
"total" is the sum of the files' wall times; parallel runs vary by about ±5%):

| Change | Total | `Call` | `Return` | `Assign Load` |
| --- | --- | --- | --- | --- |
| Before (benchmark set) | 1145 s | 165 s | 143 s | 197 s |
| `run'` equations for `forIn`/`List.mapM` | 1086 s | 157 s | 132 s | 197 s |
| `lazyBindK`/`lazyCatchK` | 576 s | 33 s | 32 s | 110 s |
| `omega` memo across steps | 497 s | 29 s | 25 s | 83 s |
| Only non-`omega` hypotheses to `simp` | 486–491 s | 29 s | 23 s | 78 s |

- **Lazy continuations (the big one).** `bindK_congr` was meant to keep `simp` out of the
  continuation of a `bindK` until its first computation has a result. But `simp` uses a
  congruence lemma only when it changes something: when the first computation was already in
  normal form, or stuck, `simp` fell back to default congruence and simplified the continuation
  generically, with bound variables for the results not computed yet, at every revisit (found by
  tracing a two-line `do` block: `run'_liftResult` fired under the binder). The `lazyBindK` and
  `lazyCatchK` simprocs simplify the first computation, apply the `bindK_ok/error/ite` rules
  from the context, and otherwise stop (`.done`). Halved every step kind; `Call` 6.3 → 1.3 s.
- **Loops.** `for` loops and `List.mapM` in `MachineM` (`create_frame`, `deallocate_locals`,
  argument evaluation) are run one element at a time as lazy `bindK`s
  (`run'_forIn_cons`, `run'_mapM_cons`).
- **`omega` memo.** The per-step cache (keyed by the proposition) is reset every step because
  the facts change. `omegaMemo` keys a result by the proposition and the facts given to
  `omega` (variable and type), so failures (e.g. the bytes `x.toNat / 256^k % 256` of a value
  in memory, met by every step) are not recomputed; a cached proof is reused only where its
  auxiliary theorem is in the environment.
- **Hypotheses.** `minirust_exec` gives `simp` the hypotheses as rewrite rules except the
  arithmetic facts that the `omega` simprocs decide (`isArithComparison`: comparisons, and
  equations with no variable side such as `a % 4 = 0`). They were tried, and failed, at every
  comparison (`set_option diagnostics true`: ~70 facts × 72 tries in one `max3` step).
  `max3` alone: 41.3 → 37.3 s of steps.
- **Measured without effect:** precompiling the simprocs to native code (`precompileModules`
  on a Mathlib-free copy): 1387 vs 1392 ms on a `Call`, since the time is in `simp` itself.
  Re-traversing an unchanged machine state is cheap (25 ms for 671 nodes), so 4.3's "unchanged
  state" would gain little at these sizes.

Outside the steps (`-Dprofiler=true` on `fibonacci`): kernel type checking ~18 s of CPU, one
`obtain` of the loop invariant 7.6 s (substituting the machine), typeclass inference 6.8 s.

### Step cost in long programs: what grows (2026-12-04)

`pass/trait_object` (probe, 324 steps, 786 s): the probe's per-step profile aligned with a
concrete run of the same program (deterministic, so step *i* of the proof is step *i* of the
run; script in the session log, not kept):

| Allocations in the machine | Steps | Mean step | Mean goal (DAG nodes) |
| --- | --- | --- | --- |
| 20–39 | 32 | 0.91 s | 1136 |
| 60–79 | 55 | 1.38 s | 1712 |
| 120–139 | 73 | 2.11 s | 2288 |

The same step kinds double (`StorageLive` 0.39 → 0.79 s, `Return` 1.35 → 2.74 s, `Call` 3.5 →
5.5 s), while call depth matters little (1.39 s at depth 2, 1.78 s at depth 5). Most allocations
are dead: every `StorageLive` of every call adds one, and the spec never removes them (86% of the
bytes halfway, 99% at the end; `two_pointers` 61% / 89%).

- **Measured without effect:** replacing the data of dead allocations by variables at each
  `minirust_run` checkpoint (a sound generalisation; the basic model checks `live` before it
  reads data or size). `two_pointers`, same build, A/B in parallel: 181.9 vs 184.0 s, mean goal
  1293 vs 1288 nodes. The goal is a DAG and a dead local's bytes are mostly shared with live
  terms (copies of the same pointer bytes), so they cost little. List-literal lookups and
  updates already take one `dsimproc` step each, so the count of entries is not paid per
  entry there either.
- `set_option diagnostics true` on an early and a late `Return` of `two_pointers` (1.30 s, 947
  nodes; 2.10 s, 1601 nodes): the same lemmas fire the same number of times, except
  `List.getElem_cons_succ` (71 → 186: allocation lookups `l[i]` after `getElem?_pos`, walked one
  cell at a time; the `reduceListGetElemLit` dsimprocs are left out of `minirust_simp`, measured
  slower on 2026-12-03). With them in: 1.26 s and 1.99 s, about 5%, so the lookups are not the
  growth either. What is left is `simp`'s cost per visit on a larger term: the same rewrites,
  each on a bigger machine.
- What would cut it: fewer entries in the goal while a callee runs, i.e. callee steps on a
  machine whose caller allocations and dead `junk` are variables, which is what a function
  summary does (`Proof/Call.lean`); see `docs/PROGRESS.md`, Next.

### Signed integer loads in one rewrite (2026-12-05)

Found in the plan C pilot (`sum` over a slice of any length, `build/vg-wip/lean/SumSlice.lean`):
one load of a symbolic `i64` took 110-122 s, and one loop iteration exhausted memory.
- **Cause.** The value is stored as the bytes `UInt8.ofNat ((v % 2^64).toNat / 256^k % 256)`
  and decoded by `Endianness.decode`: a `List.foldl` whose initial value is the sign test of the
  top byte. `simp` decoded it byte by byte, asking the `omega` simprocs about every byte piece and
  the sign. With the loop's dozens of address facts in the context, each call took over a
  second. Unsigned decodes were already cheap (`reduceIntByteRecompose`, no `omega`).
- **Change** (`Proof/SignedDecode.lean`, general: every signed width, 1/2/4/8/16 bytes, so `i8`
  to `i128`, `isize` and signed enum discriminants): `decode_signedN_emod` is a pre-rewrite
  (`[minirust_simps ↓]`) of the whole fold to `if 2^(N-1) ≤ v % 2^N then v % 2^N - 2^N else
  v % 2^N`, with no hypothesis; `signedN_emod_of_bounds` turns that into `v` when `v` fits.
  Unsigned integers, pointers, `bool`, `char` and composites (their fields decode with the same
  lemmas) need nothing new.
- **Measured.** Minimal `i64` load 5.6 → 0.59 s (`omega` 4.8 s → 35 ms); the pilot's loop
  iteration ~100 s, slowest step 5.5 s, under 2.6 GB.
- **No proof slower** (`bench_proofs.py --jobs 1`, both trees at the same time in one capped
  scope; the baseline is a worktree without the import): total 508.2 → 503.2 s; `MaxTwice`
  19.6 → 16.6 s, `Max3` 58.8 → 53.9 s, `Point` 23.1 → 22.0 s; `Assign Load` 80.6 → 71.7 s over
  the 94 loads. One `Int2Ptr` `Call` step showed 23.6 s once. Rerun alone, both trees give
  59.34 s of steps with a slowest step of 1.74 s, so that was noise. The full `lake build` took
  more CPU (1155 s vs 670 s the same day, partly the 128-bit lemmas' own proofs). Javier,
  2026-12-05: a longer library build is fine when the proofs get faster.
- **Every type checked** (probe, `build/vg-wip/types/`: stores and reloads through
  `id<T>` a symbolic value of every integer width, `isize`/`usize`, a struct, `Option<i64>`
  and a `repr(isize)` enum with fields): proved, 290 steps, 379 s, at most 3.1 GB. No load
  spends more than 0.35 s in `omega`. `Call` steps that copy a struct or enum argument spend
  up to 1.09 s there, in about 190 small calls, with no per-byte blow-up. Loads and `Validate`
  of `Option<i64>` and of the enum take 5-6 s against 2-3 s for the struct at a similar goal
  size, outside `omega`: not looked into yet.
- The profiler line now also gives the resident memory (`rss … MB`), and with
  `MINIRUST_PROFILE_FILE` set it is also appended to that file at once, so a run killed by its
  memory or time cap (`scripts/capped.sh`) still leaves its profile.

### `Machine.init` with many functions (2026-12-05)

Found with `slice::swap` (VE-0185 through `ptr::swap`): 48 functions, because std's `ub_checks`
precondition helpers are compiled in. `minimize` takes `UbChecks` from the session, which is on in
debug builds. Init did not finish in 10 minutes. VE-0185 is now translated as its algorithm
(3 functions, see `src/Examples/Slice/SwapSlice.lean`), but `Box`/`Vec` programs will have as many
functions. Measured on synthetic programs of N empty functions
(`build/vg-wip/initscale/gen.sh N`), init alone, `lake env lean` with `-Dprofiler=true`:

| N | before | `gen_picks` without `revert` | + `allocHint` folded (final) |
| --- | --- | --- | --- |
| 16 | init `simp` 2.6 s | | |
| 32 | `simp` 12.5 s, `gen_picks` 25.5 s | `gen_picks` 5.0 s, wall 32.8 s | `simp` 8.4 s, `gen_picks` 3.4 s, kernel 6.4 s, wall 27.8 s |
| 48 | `simp` 55 s | `simp` 45 s, `gen_picks` 17.7 s, kernel 20 s, wall 113 s | `simp` 36-44 s, `gen_picks` 12.6 s, kernel 21 s, wall 92-102 s |

- **`gen_picks` (`Proof/Tactic.lean`).** It abstracts each oracle answer by reverting the
  hypotheses that mention it. `revert` checks every later hypothesis for dependencies, and the
  `noOverlap` facts each contain the whole memory: 21.7 of 24.5 s at N = 32 (timed per phase).
  When those hypotheses are propositions (always, in practice), the new goal
  `∀ x, T₁[x] → … → tgt[x]` is now built directly in the context without them. `revert` stays as
  the fallback. A single post-order `innermostPick` was tried and dropped. It had no effect on
  init, and it made `gen_picks` 0.2 → 5.8 s on `max3`: a traversal written in Lean runs
  interpreted in a proof file, while the native `Expr.find?` caches visited subterms.
- **`allocHint` stays folded** (removed from `minirust_unfold`). It is advice for the test oracle;
  a proof never needs its value, because the whole answer becomes a variable. Unfolded, it holds
  the previous allocation's address, so each answer contained the previous one twice (hint and
  predicate) and `simp` recomputed it per allocation.
- **`omega` on oracle answers (root cause of the rest, found with Kadane: 24 functions).**
  `simp` calls `omega` (`proveByOmegaShape`) on questions such as `1 ≤ o.pick k … pred`. An
  answer's predicate holds the memory, which holds the earlier answers, several times each: small
  as a DAG, exponential as a tree, and `omega` walks it as a tree. Each call failed and took 3×
  the one before (1, 3, 10, 27, 78 s at the 8th to 12th allocation; init did not finish in
  10 min). Now the atoms that are not variables become variables first. `omega` could not look
  inside them anyway, so it decides the same questions, and the question is `∀ x, 1 ≤ x`, decided
  once and then found in the memo. Kadane's init: over 10 min → 22.7 s, `omega` 125 ms in all.
- **`omega` sees lengths of any list with variables.** `omegaRelevant` passed only `List.length`
  of a variable. The bounds check of `a[0]` asks only `8 ≤ (xs.flatMap i64LE).length`, so
  `omega` never saw it and the step stopped at the check (an index that is a variable, `a[i]`,
  mentions `i` and passed).
- Both `omega` changes: no example proof slower (same-time A/B total 544.9 → 544.8 s; the
  closest, run alone twice: `FrozenWrite` 14.3/14.3 → 13.9/14.0 s, `Factorial` 53.1/55.3 →
  54.3/53.0 s, `MaxTwice` 26.4/26.1 → 26.6/26.4 s).
- Profiling of runs that are stopped by a limit: with `MINIRUST_PROFILE_FILE`, `minirust_exec`
  also writes a `MINIRUST_EXEC_START` line before its `simp` call, `gen_picks` one
  `MINIRUST_GENPICK` line per answer, and every `omega` call over 1 s a `MINIRUST_OMEGA_SLOW`
  line with its proposition.
- **No proof slower** (same-time A/B of the 16 example proofs, and the closest ones run alone
  twice): every file's steps 2-10% faster; `MaxTwice` alone 26.5/26.3 → 25.4/25.8 s CPU, `Max`
  13.8/13.7 → 13.7/12.6 s.

### The proof-layer batch of 2026-12-18: what is an optimisation and what an enabler

| Change | Class |
| --- | --- |
| `TypedBytes`, tuple equations per constructor of the field list, `Simps.Payload` | general proof enabler: the executor runs a typed copy of a value whose type is a parameter |
| `storeBytes` (`BasicMemory.store_eq`, `reduceStoreBytes`), `reduceNatRoundUp` | general proof enabler: a store of a byte list of variable length, the size of a struct whose end is a variable |
| `Fresh` in the allocation summaries | general proof enabler: a copy into a new buffer does not overlap its source |
| `reduceIntTdivNonneg`/`TmodNonneg`, `reduceInt{Land,Lor,Xor}Lit`, `int_compare_ne_gt`/`_lt`, `signed32_emod_emod` | general proof enabler: conditions of the shims' `Assume`s and `i32` fields, rewritten by hand before |
| `minirust_open`, `minirust_steps_to_block`, `minirust_return_eq`, `B.ptrs_of_fns` | shorter proofs, neither |

No entry is an optimisation of the executor: for a byte list of literal length `storeBytes` runs the same
loop as before. One proof per method instead of one per payload type makes the library cheaper:
`Rc::new` with `Box::new` and `Box::leak` takes 773 s for every payload (four modules of 1375-1450 s, one
per node type, before), `RefCell::new` 58 s (1110 s before).

**No general slowdown** (module build times in seconds, 2026-12-16 → 2026-12-18, both from
`scripts/parallel_build.py` with other builds running, `docs/perf/build-costs.json`):

| Module | before | after | Module | before | after |
| --- | --- | --- | --- | --- | --- |
| `RcDrop` | 1270 | 1255 | `GlobalAlloc` | 250 | 275 |
| `RcParts` | 1185 | 1065 | `Option` | 235 | 210 |
| `LayoutArray` | 870 | 810 | `RcOption` | 215 | 155 |
| `AllocImpl` | 840 | 770 | `Int2Ptr` | 115 | 105 |
| `RcWeakDrop` | 745 | 735 | `Fibonacci` | 85 | 80 |
| `GlobalDealloc` | 570 | 455 | `Total.Max3` | 70 | 65 |
| `GrowHelpers` | 420 | 315 | `Swap` | 60 | 55 |

The 27 modules of at least 40 s measured in both runs: 8680 → 8020 s. `GlobalAlloc`, `BoxNew`
and `Realloc` take 10-25 s more; they now also prove `Fresh`. The long modules
(`GrowImpl`, `FinishGrow`, `GrowAmortized`, `VecGrow`, `VecPush`, `Kadane`, `BstSearch`) are measured by the
full rebuild.

### The generic `Vec<T>` proof modules (2026-12-20): what is an optimisation and what an enabler

| Change | Class |
| --- | --- |
| `Proof/ElemAlign.lean` (`Simps.ElemAlign`: an `Alignment` that is a variable, `decode_tuple1`/`2`), `Proof/DecodeFields.lean` (`Simps.DecodeFields`: a struct decoded field by field) | general proof enabler: the executor runs `std`'s `Layout` code with the alignment a variable, and decodes a struct whose field type is a variable without evaluating `Ty.decode` on symbolic bytes in the kernel |
| `Proof/TypedAppend.lean` (`TypedAt.append`, `TypedBeside`, `vecFree_append`) | general proof enabler: a value's bytes stay valid in a callee's larger memory and in a memory where only a `Vec` changed |
| `Proof/VecLayout.lean`, `Proof/DropSlice.lean`, `Proof/VecGrowth.lean` | neither: definitions the statements use (`vecHdr`, `VecBuf`, `DropsSliceTo`, `growCap`) |
| `Proof/CallHeapSplit.lean` (`CallJunk.split`, `minirust_split_new`, `minirust_store`, `minirust_junk_split`) | general proof enabler: a caller reads and writes a callee's new heap allocation (a grown buffer) as one of its own allocations, between the callee's dead ones |
| `Proof/RefCall.lean` (`RefCallTo`, `minirust_steps_to_top [refFn]`), `Proof/CallMem.lean` (`CallPost`, `CallMem`, `DeadExcept`) | general proof enabler: a call of a function that depends on `T`, stated by its effect; the memory at the exit of a long callee as a relation |
| `Proof/IntVar.lean` (`minirust_int_var`) | general proof enabler: an integer the caller knows in one form and the callee computes in another |
| `Proof/SliceRef.lean` | neither: a definition the statements use (a slice argument), with its lemmas |
| `Library/VecToVec.lean`'s local `minirust_call_vec` (`minirust_call2` that unfolds `vecHdr`/`vecPtr` in a side condition) and the corollaries `vecAsMutPtr_local_summary`, `vecSetLen_local_summary`, `copyToNonoverlapping_fresh_summary` | general proof enabler: a callee reads a `Vec` held in a local allocation, or copies into a whole new buffer; the argument pattern `ptrBytes k a` unifies with the caller's pointer, `ptrBytes k (a + l.length)` does not |

None changes the executor's default simp set: the two simp sets are scoped and opened only by the `Vec` modules.

### 4.3 Proofs: only if the measurements still show it

- **Unchanged state:** if goal sizes grow with program size (check on `count_spec` and on a
  100-step program), keep the machine as a variable with field equations, so that a step only
  rewrites the fields it changes.
- **Hypotheses:** done (2026-12-02, above): arithmetic facts go to the `omega` simprocs only;
  `noOverlap` facts stay rewrite rules (needed when allocating).
- **`omega` simprocs:** done (2026-12-02, `omegaMemo`).
- **Typeclass inference** (5 s): cache instances or pre-elaborate the monad instances in the
  `run'` equations.

### 4.4 Interpreter: only where the profile points, only through `@[csimp]`

Driven by `tests/bench` and `perf`, not by guesses. Likely candidates, to be confirmed:

- `Map` lookups (association lists for locals, function pointers, globals): a `@[csimp]`
  replacement can only make the list operations themselves faster. If a different structure is
  needed, that is a refinement as in rule 1.
- Allocation (`pick` with the overlap check over all allocations) and byte-wise encode/decode
  of integers: `@[csimp]` versions over `ByteArray`/`BitVec`, with proved equations.
- Harness start-up (20 ms per test, ~75 s for the 3,697 rustc-ui tests): if it matters, run a
  batch of tests per child process and restart the batch after a timeout. This is harness-only
  and does not affect `interp`.

**Done (2026-12-02):** `perf` works under WSL with the versioned binary
(`/usr/lib/linux-tools-6.8.0-151/perf record --call-graph dwarf` on `.lake/build/bin/minirust-lean
run-one …`). On `fib_iter_1e5`, `Int.bringInBounds`/`Int.inBounds` were ~30% (a big-number
remainder by `2^(8·size)` per integer operation): replaced by proved-equal `@[csimp]` versions
that compare with the type's bounds (`Prelude/Main.lean`). `fib_iter_1e5` 10.1 → 8.2 s,
`loop_1e6` 85 → 72 s, the others −17%. What remains is spread out: frame updates
(`tryMutateCurFrame`, ~24%), byte encode/decode (~15%), the oracle's `pick` (~8%), and Lean
object allocation throughout; the next gain needs a different representation of stacks and
locals (association lists today), i.e. a refinement as in rule 1.

**Target:** on every exported suite, `interp`'s import + run total ≤ `minirun`'s, and no single
test slower than 2× `minirun`.

### Bar for the step

- `compare_results.py` passes against the baselines on every exported suite, and `lake build`
  and `check_trusted.sh` pass.
- The proof target of 4.2 (`count_spec`) is met, every statement, terminator and intrinsic in
  the examples has its step lemma, and every example of the benchmark set is proved.
- The run-time target of 4.4 is met on `tests/minirust` and `tests/bench`.
- `docs/perf/HISTORY.md` records the numbers before and after each change (created 2026-12-02).
