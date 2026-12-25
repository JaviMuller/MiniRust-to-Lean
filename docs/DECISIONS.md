# Design decisions

One entry per decision that departs from, or refines, a "Recommended" item in `docs/BRIEF.md`,
or answers a question the brief leaves open. Newest last. An entry describes the day it was written: the scripts, and the sections of `PROGRESS.md` and
`PERFORMANCE.md` it names, may be gone since (measurements: `docs/perf/HISTORY.md`).

Template:

```
## YYYY-MM-DD: <short title>
- Context: …
- Decision: …
- Why: …
- Keeps open / consequences: …
```

## 2026-11-28: Lean sources live in `src/`
- Context: `CLAUDE.md` recommends the Lean modules (`MiniRustLean/`, `Examples/`, `Harness/`) at
  the repo root. José asked for the new implementation to go in a `src` folder at the top level.
- Decision: `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay at the repo root; every
  Lean target sets `srcDir = "src"`, so the sources are `src/MiniRustLean/…`, `src/Examples/…`,
  `src/Harness/…`. Module names are unchanged (`MiniRustLean.Lang.Syntax`, …).
- Why: explicit instruction. Keeping the Lake files at the root keeps `lake build` and the
  commands in `CLAUDE.md` working from the root, next to the pinned `lean-toolchain`.
- Keeps open / consequences: moving the whole Lake project into `src/` later is a file move plus
  a path change in the scripts. `CLAUDE.md` and `README.md` layout sections get the `src/` prefix
  when the skeleton lands.

## 2026-11-28: Monad, outcomes, oracle and fuel
- Context: brief, "Design requirements" (monad stack, outcomes, nondeterminism, fuel).
- Decision: `MachineM := ReaderT Oracle (ExceptT Outcome (StateM Machine))`. The state is under
  the exceptions, so the final machine (stdout, memory) is available whatever the outcome.
  `Outcome` = `term TerminationInfo` (exactly the spec's) + `outOfFuel` + `noBehavior` (invalid
  oracle answer) + `unsupported` (temporary) + `specPanic` (spec `panic!`/`unwrap`).
  `interp fuel prog oracle : Outcome × Machine` runs `Machine::new` then at most `fuel` steps.
  The oracle answers the n-th `pick` given the distribution, a hint and the spec's predicate;
  the answer is checked, so quantifying over oracles covers exactly the spec's executions.
- Why: `Std.Do` has `WP` instances for exactly this stack (plan step 2). Checking the oracle's
  answers instead of repairing them keeps every choice visible to theorems.
- Keeps open: `noBehavior` and `unsupported` are interpreter-only outcomes, excluded in
  theorems (`PartialCorrect`). Questions 2–3 in `docs/PROGRESS.md`.

## 2026-11-28: Port the whole single-thread spec in step 1, not only the thin slice
- Context: the brief's step 1 is a thin slice (integers, booleans, locals, goto/switch, calls).
- Decision: port every construct of the single-thread, basic-memory semantics at once
  (types, all expressions/places/statements/terminators, representation incl. enums, unions and
  wide pointers, unwinding, heap intrinsics); leave out `check_wf`, threads/locks/atomics,
  `int2ptr` and Tree Borrows.
- Why: every program `minimize` emits already needs tuples, pointers, `Deref`, calls and
  unwinding (the start wrapper). The remaining constructs are short. The JSON importer covers
  the whole format anyway.
- Consequences: step lemmas exist so far for the monad and through the `minirust_unfold` simp
  set (all definitions), not yet one named lemma per construct (plan step 2).

## 2026-11-28: The importer and the harness may use `partial def`
- Context: CLAUDE.md rule 3 forbids `partial def` in anything `interp` or a theorem depends on.
- Decision: `Frontend/Json.lean` and `Harness/Main.lean` use `partial def` (recursive JSON
  decoding, argument parsing). Theorems are about the `Program` term that `minirust_program`
  builds from constructors, not about the importer. `scripts/check_trusted.sh` checks that
  `interp` and every theorem reach no `opaque` constant of `MiniRust` (which is how `partial`
  compiles) and no axiom beyond `propext`, `Quot.sound`, `Classical.choice`.
- Why: the importer's correctness is tested (141/141 imports, agreement with `minirun`), not
  proved; fuel would only add noise.

## 2026-11-28: Proof states keep the program folded
- Context: symbolic execution with `simp` copies the machine state (which contains the program
  and the current function) at every step.
- Decision: `minirust_program s from "f.json"` defines one constant per function (`s.fn_<id>`) and
  per block (`s.fn_<id>.bb_<id>`), and adds their field equations (`rfl`) to the simp set
  `minirust_unfold`. Frames then hold `s.fn_1` instead of the whole function body.
- Why: it reduced `simp` time on the first example from ~110 s to ~4 s for the same goal.

## 2026-11-28: Test oracle is deterministic; hints for addresses and threads
- Context: `minirun` picks addresses and threads at random (libspecr `pick`, `thread_rng`).
- Decision: the harness uses `Oracle.test`: it tries the interpreter's hint first (allocation:
  bump allocator, 16 bytes gap, aligned; thread: the current thread), then searches the support.
- Why: deterministic results; `minirun`'s own tests are designed to pass for every choice.
- Consequence: a test whose outcome depends on the choice is a known source of disagreement;
  none so far.

## 2026-11-29: Proof layer: a step logic over `runSteps`, lazy `simp`, oracle answers as variables
- Context: plan step 2 asks for a WP layer (`Std.Do`), per-construct lemmas and a loop rule.
  Raw unfolding of `interp` grew superlinearly (a 25-step program did not finish in 78 min).
  Two causes: (1) each `pick` mentions the memory, which mentions the earlier answers, so the
  terms grow exponentially as trees (`simp` does not keep sharing); (2) `simp` simplifies
  subterms first, so it unfolded the continuation of every `bind`, i.e. the whole interpreter in
  branches the program never reaches.
- Decision:
  - `Std.Do`: the `WP` instance of `MachineM` is the one inferred from the transformer instances
    (`ReaderT`/`ExceptT`/`StateT`/`Id`); `MachineM.wp_apply` proves it adequate (`wp⟦x⟧ Q o m` is
    `Q` of the result of `x.run' o m`), and `Leads.of_triple` states the step rule with a
    `Std.Do` triple about `Machine.step` as premise (`Proof/WP.lean`).
  - Programs are reasoned about at the level of machine steps (`Proof/Exec.lean`): `Exec o P Q`
    (all runs from `P` are partially correct for `Q`, for every fuel), `Leads o I Q m` (a
    finite symbolic execution, one constructor per step, ending in `I` or an outcome), and
    the loop rule `Exec.of_cycle`, proved once by strong induction on fuel. The fuel never
    appears in user proofs.
  - Symbolic execution is lazy: unfolding and the `run'` equations are pre-lemmas (`↓`), and
    `@[congr] bindK_congr`/`catchK_congr` stop `simp` from entering continuations. The
    per-construct equations are the definitional equations of `eval_statement`,
    `eval_terminator`, `eval_value`, `eval_place`, … (constructor-guarded), registered in
    `minirust_unfold`.
  - `minirust_gen_picks` replaces every oracle answer by a variable `a_k`, keeping its validity
    condition as a hypothesis (implemented with `Expr.replace`, which keeps sharing; Lean's
    `generalize` uses `kabstract`, which does not).
- Why: linear cost per step (about 10–16 s of CPU per step on the examples; `max_spec`, 25
  steps, in 416 s). Proofs stay faithful: they are about the one `interp`, and every rule is
  proved, nothing is axiomatised.
- Open: the cost per step is still high for agents. Next lever: a proved lemma for the fixed part
  of `Machine.step` (deadlock check, thread pick, race check) in single-threaded states, and
  avoiding re-simplification of the unchanged parts of the state.

## 2026-11-30: Arithmetic on symbolic values inside `simp`, via `omega`
- Context: after oracle answers became variables, symbolic execution got stuck on arithmetic
  about them: pointer offsets (`(a + 1) % 2^64`), bounds checks (`a ≤ a + 1`), and the byte
  arithmetic of integer encode/decode on a symbolic loop counter (`(k >>> 8) % 256`,
  `max k 0`). Using the hypotheses with `simp [*]` also made some of them loop
  (`a = a % 2^64`, from `Int.inBounds`).
- Decision: simprocs in `minirust_unfold` decide `≤`/`<` on `Int` and `Nat`, and simplify `%`,
  `/`, `max`, `min` by calling `omega` on the goal's top-level hypotheses
  (`Simprocs.omegaFacts`, set by `minirust_exec`, never the binders `simp` is under, so that
  `simp`'s cache stays sound). Calls are filtered (only terms with an `Int`/`Nat` variable or the
  length of a list variable) and cached per `simp` call. `allocPred_eq_true` opens an address's
  validity condition into arithmetic facts (the no-overlap part stays folded in `noOverlap`);
  `eq_emod_self_iff` turns `x = x % m` into bounds; `minirust_clear_loops` drops any remaining
  self-referential equation.
- Why: generic, and proofs stay kernel-checked (`omega` proofs are closed with `mkAuxTheorem`,
  as the `omega` tactic does). The filter and cache cut `count_spec` from about 2300 s to about
  650–780 s of CPU.

## 2026-11-30: Loops: `Exec.step` for the prefix, a named invariant, `by_cases` on the guard
- Decision: a loop proof runs the code before the loop with `minirust_xstep` (`Exec.step`), so
  that the addresses allocated there are variables in context, then applies `Exec.of_leads` with
  a loop invariant written as a *named definition* (e.g. `CountInv`): `simp` does not rewrite
  inside it, and `Leads.here ⟨k + 1, _, …, rfl⟩` closes the back edge by unification. The body
  is split on the loop guard (`by_cases hlt : k < 10`) before stepping, so that the guard is
  decided everywhere instead of being stored in a byte as `if k < 10 then 1 else 0`.
- Why: see `src/Examples/Triples/Count.lean`; with an inline lambda, `simp` normalised the
  invariant (moving conjuncts across existentials) and the anonymous constructor no longer
  matched it.

## 2026-12-01: Harness: one child process per test, minirun's result stored as `reference`
- Context: step 3 needs a `timeout` category, `minirun`'s result and wall time stored with each
  test, and a wall-time comparison of `interp` against `minirun`. `interp` is pure Lean code, so
  an in-process run cannot be interrupted (cancellation is only checked in `IO`).
- Decision:
  - The exporter runs `minirun` on every translated program and stores its result (outcome, UB
    message, stdout, stderr, exit code, process wall time) as `reference`; `minirun_verified`
    says whether it equals `expected`. `--reference-only` refreshes it without re-exporting
    (re-exports renumber blocks), and the manifest records the `reference_jobs` used.
  - `lake exe minirust-lean test` runs each test in a child process (`minirust-lean run-one`,
    which prints one JSON result), up to `--jobs` at a time, and kills it after `--timeout`
    seconds (category `timeout`). The comparison is still against `reference`.
  - `coverage_report.py` runs each suite with the manifest's `reference_jobs`, so both wall times
    (process start to exit, JSON import included) are measured the same way.
- Why: a real wall-clock timeout, isolation of crashes and memory blow-ups, and parallelism for
  the large suites, all outside the trusted code (the harness is not trusted). Process start-up
  costs a few milliseconds per test.
- Keeps open: the comparison logic is unchanged, so a suite whose exporter has no `reference`
  yet still falls back to `expected` when `minirun_verified`.

## 2026-12-01: Theorems over a program's input: `minirust_program … abstracting k as x`
- Context: Javier asked for `factorial`/`fibonacci` proved for every `n` whose result fits in a
  `u64`, not only for the `n` that `main` passes. MiniRust programs have no input: the argument
  is a constant in `main`.
- Decision: `minirust_program name from "f.json" abstracting k as x` defines `name : Int →
  Program`, replacing the integer constant `k` (it must occur exactly once) by the parameter. Only
  the blocks and functions that contain it take the parameter; their field lemmas become
  `∀ x, …`. `name k` is the program in the file. Theorems then quantify over `x`
  (`factorial_spec`: all `0 ≤ n ≤ 20`; `fibonacci_spec`: all `0 ≤ n ≤ 93`).
- Why: the theorem is about the compiled program, with nothing but the constant changed, and
  needs no function-call rule (which the proof layer does not have yet: it would be the next
  step towards modular proofs, a spec per function).

## 2026-12-01: Loops over arbitrary integers: byte recomposition, `u64Bytes`, invariants with side conditions
- Context: in `count_spec` the counter stays below 256, so its upper bytes are 0 and decoding
  them simplified by accident. A `u64` that holds `j!` comes back from memory as the sum
  `((x / 2^56 * 256 + x / 2^48 % 256) * 256 + …) + x % 256`, which grows every iteration and makes
  the overflow checks undecidable.
- Decision:
  - Simproc `reduceIntByteRecompose` (`Proof/Unfold.lean`): rewrites the complete recomposition
    (shape `_ * 256 + x % 256`) to `x` when `omega` proves it from `0 ≤ x < 256^n`.
  - `u64Bytes v` (`Proof/Bytes.lean`): the exact bytes symbolic execution writes for `v`;
    `u64Bytes_small` for `v < 256`.
  - Invariants quantify the byte arrays and state `bytes = u64Bytes v` as side conditions, so the
    back edge unifies (`Leads.here ⟨…, rfl⟩`) with whatever form `simp` produced, and the byte
    equalities are separate small goals.
  - Non-linear facts (`r * (j + 1) < 2^64`, `0 ≤ r * (j + 1)`) are hypotheses: `omega` treats a
    product of variables as an atom, so it uses them but cannot derive them.
- Why: generic for any integer loop variable, and all proofs stay kernel-checked.

## 2026-12-01: Proofs with several theorems: sequential elaboration until the proof layer has a lock
- Context: `factorial_spec`/`fibonacci_spec` failed with "maximum recursion depth" inside the
  symbolic-execution `simp`, under `lake build` and `lake env lean` alike, while the same loop
  lemma passed in a file of its own. Cause: Lean elaborates the theorems of a file in parallel, and
  the `omega` simprocs of `minirust_exec` keep their facts and cache in global `IO.Ref`s
  (`Simprocs.omegaFacts`/`omegaCache`), so two proofs overwrote each other's facts and read each
  other's cached results. (An earlier guess, concrete postconditions, was wrong.)
- Decision: the two files set `Elab.async false`; the proof layer gets a lock around the `simp`
  call in plan step 4 (developed on the `step4-performance` branch), after which the option goes.
- Also: loop lemmas take the postcondition as an irreducible `PrintsFactorial n Q`/`PrintsFib n Q`
  (unfolded only once the program has stopped), and their statement is generic in `Q`; the exit
  proves the leak check from a `hnoheap` fact derived from the invariant.

## 2026-12-01: `Std.WP`/`vcgen` replace `Std.Do`/`mvcgen`; `vcgen` is not the symbolic executor
- Context: Lean deprecated `mvcgen` (2026-08-21) and the `Std.Do` proof mode (2026-09-23) in favour
  of `Std.WP` and `vcgen` (reference for 4.37.0-rc1; same syntax in our 4.36.0, still marked
  experimental). Javier approved the switch.
- Decision: `Proof/WP.lean` now uses `Std.WP` (`MachineM` gets `WPMonad MachineM (Oracle → Machine
  → Prop) EStack⟨Outcome → Machine → Prop⟩` from the transformer instances): adequacy `wp_eq`,
  `triple_iff`, `Leads.of_triple`, `Leads.of_wp`, `@[spec]` for `pick` and `liftResult`.
  Symbolic execution stays on the `simp`-based path.
- Why: measured on the same step (print42 step 3, after the single-thread lemma), `vcgen` generated
  18 verification conditions in 0.5 s and `grind` closed 2 in 1.4 s: `vcgen` does not reduce on
  the concrete program, it splits on the shape of statements (`wp (eval_value value✝)`), so it
  would need a `@[spec]` per evaluation function and ground reduction. The `simp` path does the
  whole step, closed, in ~1.5 s. `vcgen` remains the tool for function-level specs.

## 2026-12-01: Step 4.1/4.2: curated simp set, single-thread step lemma, lock
- Decision:
  - `minirust_simp` is `simp only [minirust_simps, ↓minirust_unfold, run' equations, the default
    simprocs named explicitly, minirust_unfold, *]`. `minirust_simps` (`Proof/SimpSet.lean`, ~280
    lemmas) was harvested with `simp?` from every step of the seven example proofs
    (`minirust.collectSimp`) and from encode/decode micro-tests. `minirust.fullSimp` falls back to
    the default set; a proof that needs it reveals a missing lemma.
  - `step_run'_single` (`Proof/Step.lean`): for one enabled thread, `Machine.step` is "the oracle
    answers 0, then `stepBody`" (the rest of `step`, verbatim); `minirust_exec` rewrites with it
    first (side conditions by `rfl` on a concrete machine).
  - `execLock`: `minirust_exec` holds a lock around its `simp` call (the `omega` facts/cache are
    global); the proofs no longer need `Elab.async false`. (Replaced 2026-12-04 by per-thread
    state, `ThreadRef`: the lock could deadlock, see the `int2ptr` entry.)
  - `reduceIntEqByOmega`/`reduceNatEqByOmega`: `=` on symbolic integers decided by `omega`.
- Why (measured): one step 18.5 s → 1.5 s; whole proofs 2.8–4.2× faster (`docs/PROGRESS.md`).
  Nothing changes `interp`; the per-test gate is unchanged.

## 2026-12-02: Run time: memory updated in place via proved `@[csimp]` replacements
- Context: the interpreter (like `minirun`) is quadratic in the run length. Diagnosed by removing
  one cost at a time (no profiler under WSL): copying of the non-uniquely-referenced allocation
  array on every memory write (B1), the test-oracle hint folding over all allocations (B2), the
  spec's overlap scan (B3).
- Decision: B1 by `…Fast` versions of the four writing memory operations, each proved equal to the
  spec-shaped one and registered `@[csimp]` (compiled code changes, the definitions proofs see do
  not; no `@[implemented_by]`). B2 by changing our own (non-spec) `allocHint` to the end of the most
  recent allocation. B3 left open: it needs a cached field in `BasicMemory`, visible in proofs.
- Why: 65 s → 9.6 s on an 8000-iteration loop with no semantic change (proved for B1; for B2 the
  hint has no semantic meaning and the gate is unchanged).

## 2026-12-02: Step 4.2: per-statement lemmas applied by `rw`, not by `simp`
- Decision: a statement's step lemma takes its facts about the concrete program and state (the
  statement at `next_stmt`, the local's liveness, type and layout, the single thread) as
  hypotheses, and `minirust_exec` applies it with `rw [lemma (h := rfl) …]` after `dsimp only`,
  before the curated `simp` call. The lemmas are not `@[simp]`.
- Reason: as `simp` lemmas their hypotheses would go through the discharger, which re-does the
  lookups the lemma is meant to skip; `rfl` on the concrete program checks them in
  milliseconds. Micro-benchmark: a `StorageLive` step 5.1 s → 0.29 s.

## 2026-12-02: minitest export through a patched copy; a `nondeterministic` category
- Decision: `patches/minitest-export.patch` makes minitest's assertion helpers (`lib.rs`) write
  each program as JSON with its expectation; `scripts/export_minitest_tests.py` applies it to a
  copy under `build/` (upstream untouched), runs `cargo test`, and records `minirun`'s result as
  the reference, like the other suites (one manifest schema; `expected` may omit `stdout`, then it
  is not compared). Tests that expect an outcome over repeated runs, or whose runs differ in
  minitest itself, are marked in the manifest; the harness puts a difference with `minirun` on
  them in a new category `nondeterministic` instead of `disagree`.
- Why: patching the helpers exports every assertion (345 programs) with no change to the 50 test
  modules. `minirun` samples thread schedules and addresses at random, the Lean test oracle is
  fixed: on these tests a single-run difference is not an interpreter bug (CLAUDE.md, "Fixed
  seed").

## 2026-12-02: `check_wf` ported; proofs get it from a lemma generated per program
- Decision: `Machine.init` runs `Program.check_wf` (spec `Machine::new`), ported in full in
  `Lang/WellFormed.lean`. Everything it uses (`Ty.beq`, `Discriminator.beq`, the power-of-two
  test, the field sort) is structurally recursive, so the check reduces by evaluation. The
  `minirust_program` elaborator evaluates the check on the imported program; if it passes, it adds
  `name.check_wf_eq : name.check_wf = .ok ()` (by `rfl`) to `minirust_unfold`. For a program
  abstracted over a constant `x` of type `.Int ity`, the lemma is
  `∀ x, ity.can_represent x = true → (name x).check_wf = .ok ()`: the check is evaluated once with
  `x` free (`Meta.reduce`), the representability test is abstracted, and the kernel checks
  `(congrArg R h).trans rfl`. The well-formedness definitions are not in `minirust_unfold`.
- Reason: without the lemma, `simp` would have to evaluate a 700-line check over the whole program
  at every proof's first step (measured: more than 5 s, and it got stuck on the nested folds);
  with it, the factorial proof's first step costs the same as before the port (6.3 s against 5.9
  s). `simp` discharges `can_represent` from the theorem's bounds on `n`.

## 2026-12-02: Lazy unfolding under `run'` by a simproc, not a congruence lemma
- Decision: `minirust_simp` includes the pre-simproc `lazyRun'`, which advances the code of
  `x.run' o m` one head step at a time (match, one rewrite, or the head's data arguments), so that
  `run'_bind` splits it into the lazy `bindK` before `simp` would simplify the code as a value.
  No `@[congr]` lemma for `MachineM.run'`.
- Reason: `simp` simplified every operation's code twice (generically, with free variables, then
  concretely); the simproc halves the slow steps with the same results. A congruence lemma gave
  the same gain but is global: it would also stop `simp only [stepBody, …]` from unfolding under
  `run'` in the proofs of the step lemmas.

## 2026-12-02: Benchmark set of one example per construct; per-step target dropped
- Decision: the proof benchmarks include `swap`, `point`, `option`, `heap` (one construct each
  that the first examples lack) and `max3`, each proved for all inputs. Every proof-layer
  optimisation is measured on all of them and must be general (no lemma or tactic tuned to one
  program) and leave the semantics unchanged. The ≤ 2 s per step target is dropped (Javier).
- Reason: lemmas and tactics collected from seven integer programs would otherwise be fitted to
  them; the new examples each exposed a gap (`docs/PERFORMANCE.md`, "Benchmark set").

## 2026-12-02: Case split on symbolic data when a step is stuck
- Decision: `minirust_step` runs `minirust_exec_split`: when a step is stuck on control flow
  that depends on symbolic data, split on the condition of an `if` in the goal (`by_cases`), then
  run the step in both cases. No pushing of `if`s through every operation.
- Reason: general (any data-dependent branch), and each branch then runs on concrete control
  flow with the fast step lemmas. Splitting only when stuck keeps data that is never branched on
  symbolic (no case explosion).

## 2026-12-02: `minirust_program … abstracting k₁ as x₁, …, kₙ as xₙ`
- Decision: several constants can be abstracted; every abstracted block/function takes all
  parameters; `check_wf_eq` gets one representability hypothesis per parameter.
- Reason: functions with several inputs (`max_3`) are specified for all inputs.

## 2026-12-02: One manifest schema for every suite; Miri compared on outcome and stdout
- Decision: every suite is normalised by its own exporter (`scripts/export_<suite>_tests.py`) into
  the schema of `tests/minirust/manifest.json` (`tests/README.md`), and the one runner reads
  them all. Per-suite information lives in optional fields: `oracle`, `skipped`/`reason`,
  `dropped_flags`, `translation_cause`, `reference_alternatives`, `mismatch_class`. Exporters
  share code through `scripts/exportlib.py` (translation with limits and causes, repeated
  `minirun` runs, checkpoints), which builds on `export_minirust_tests.py` (build, environment,
  `parse_outcome`).
- Miri's expectation (`expected`) is taken from the directory (`pass/` → `stop`, `panic/` →
  `abort`, as MiniRust ends an uncaught panic) and, for `fail/`, from the first `error:` of
  Miri's `.stderr`. It has no `ub_message` (Miri words UB differently), so the suite's result is
  compared on outcome and stdout only; `interp` is still compared with `minirun` on the message.
- Flags: `-Zmiri-tree-borrows*` → `--minirust-tree-borrows`; every other `-Zmiri-*` flag is
  dropped and recorded. A mismatch between `minirun` and Miri is classified (`mismatch_class`):
  aliasing model (Stacked/Tree Borrows tests and messages), a dropped flag that changes which UB
  Miri reports (`-Zmiri-disable-validation`, `-Zmiri-disable-alignment-check`, provenance modes,
  …), `minimize` bug (ill-formed program), `minirun` crash (libspecr `predict`, i.e.
  int-to-pointer casts, is `unimplemented!()`), or a real difference of MiniRust's semantics.
- `pass-dep/`, `fail-dep/` (crates.io dependencies) are skipped for now; each `minimize` run has
  a 120 s timeout and an 8 GiB address-space limit (`fail/type-too-large` exhausted the machine).
- Reason: one runner and one report for all suites; the flags and Miri's messages have no
  MiniRust counterpart, and classifying the mismatches keeps model differences apart from gaps.

## 2026-12-02: `minirun` runs 10 times per test; any of its results counts as agreement
- Decision: the Miri exporter runs `minirun` 10 times on every translated program
  (`--reference-runs`). `reference` is the first result; other distinct results go to
  `reference_alternatives`, and the test is marked `nondeterministic`. The runner counts a result
  equal to any of `minirun`'s results as `agree`.
- Reason: `minirun` picks allocation addresses and schedules with an unseeded `thread_rng`
  (libspecr `pick`), so one run is one sample. `fail/validity/dangling_ref3` reports
  "unaligned safe pointer" in ~75% of runs and "non-dereferenceable safe pointer" in ~25%.
  Any result `minirun` itself produces is a behaviour of the program that the spec allows.

## 2026-12-02: The test oracle's allocation addresses are spread like random ones
- Decision: `allocHint` (the address the test oracle takes) is a bump allocator that places each
  allocation at a pseudo-random multiple of its alignment among the next `4096 / align` ones
  (splitmix64 of the allocation's index). Theorems quantify over the oracle, so this changes no
  semantics, only which execution the tests run.
- Reason: rounding up to the alignment made addresses more aligned than requested, so the Miri
  tests that rely on `minirun`'s random addresses being misaligned in at least one of 20 tries
  (`fail/unaligned_pointers/*`) stopped normally under `interp`. Always avoiding extra alignment
  fails the opposite test (`unaligned_ptr4`: "missed if u8 allocations are *always* at odd
  addresses"). Only a spread of the low bits matches `minirun`'s almost-sure result in both cases.

## 2026-12-02: rustc UI tests: the native binary is the expectation; out-of-scope tests skipped
- Decision: `scripts/export_rustc_ui_tests.py` exports every `run-pass`/`run-fail`/`run-crash`/
  `run-fail-or-crash` case (per revision). The expectation is the native binary built with the
  pinned nightly (run twice; `native_runs_differ` when the runs differ): outcome (exit 0 → `stop`,
  panic exit 101 or `SIGABRT`/`SIGILL` → `abort`, other signals → `crash`) and stdout.
  compiletest's own checks (panic messages, `.stderr`, `error-pattern`) are not compared. No test
  source is changed (no `adapted/` yet). A case is `skipped` with its reason when a target gate
  excludes x86_64 Linux or it needs what MiniRust does not model (processes, FFI, inline asm,
  the environment, files, network, OS APIs, the clock, SIMD/target intrinsics, proc macros,
  program arguments, run-time environment variables, the `#[test]` harness, linker flags), or
  it prints addresses. `aux-build`/`aux-crate` crates are built with rustc (native) and with
  `minimize` as rustc (`MINIMIZE_BE_RUSTC=1`, MIR encoded) for the translation.
- Reason: Javier asked to remove implementation-specific details; the observable behaviour
  (outcome, stdout) is what MiniRust defines, while message formatting belongs to the
  implementation. Filtering by source pattern is coarse but recorded per test, so it can be
  revised without losing track.

## 2026-12-02: rustc MIR tests: run as programs, only semantic flags kept
- Decision: `scripts/export_mir_opt_tests.py` exports the tests with a `fn main` like the rustc UI
  tests (same filters, native expectation). Of the test's `compile-flags`, only those that change
  what the program does go to both rustc and `minimize`: `-O`/`-C opt-level` (overflow checks and
  debug assertions follow it), `-C overflow-checks`, `-C debug-assertions`, `-C panic`, `--cfg`,
  `--edition`; MIR-pass, dump, debuginfo and coverage flags are dropped (`dropped_flags`).
- Reason: these tests exist to check rustc's MIR passes, which do not matter here; `minimize`
  keeps its own MIR settings (Miri's, which preserve UB), so passing `-Zmir-opt-level` or
  `-Zmir-enable-passes` would translate optimised MIR instead.

## 2026-12-02: Proof priorities from the suites
- Decision: what the proof layer gets next is ranked by two measurements over the suites, not
  by the example proofs alone. `scripts/construct_census.py` counts the constructs of the 1836
  programs where `interp` agrees with `minirun`; `scripts/proof_probe.py` tries, for a sample of
  them (spread over program size), the theorem that every run ends with `minirun`'s result, by
  plain symbolic execution with step profiling, and reports where it gets stuck. A stuck proof
  is fixed only by general changes (lemmas true of all programs, tactic behaviour), never by
  hints for the probed program (Javier's rule for step 4 applies). Order: (a) the cost of the
  steps every program has (`Call`/`Return`, `StorageLive`/`Dead`, loads, `Validate`: 0.9–1.2 s
  per step, growing with the machine state); (b) thread scheduling (1.4% of programs);
  (c) `dyn` calls (0.1%).
- Reason: Javier asked to decide from what real programs use. 53 of 55 probed programs already
  prove without help after five general fixes, so the limit for real programs is the time per
  step, not missing rules; concurrency is the one construct family with no rule at all.

## 2026-12-03: Checkpoints in long symbolic executions; close attempts only around new facts
- Decision: `minirust_run k` (default 24) replaces `repeat' minirust_step` for running to the
  end: the same steps, depth-first, but every goal reached after `k` steps is proved as a
  separate theorem whose statement is the goal closed over its context (a checkpoint). And
  `minirust_step` closes an impossible `Leads` branch only from the hypotheses the step added:
  `omega` gets them plus the hypotheses connected to them through shared atoms, and
  `minirust_contra` tries only the new ones; with no new hypothesis nothing is tried. Goals that
  are not `Leads` goals keep the full `minirust_close`.
- Reason: on long programs most of the time was outside the steps' `simp` (`trait_object`, 324
  steps: 529 s of 2038 s in `simp`). One proof term nested under the binders of every step made
  the kernel's check grow faster than the run (checkpoints: 2038 → 1354 s), and two failing
  `omega` calls over all hypotheses (the allocations' address facts) plus `minirust_contra` ran
  after every step (2.2 s of a 3.7 s step; 1354 → 763 s). Nothing provable is lost: the old
  hypotheses were tried when they were added (`simp` is deterministic, so `minirust_contra`
  gives the same answer on them); a set of linear facts with no solution has such a subset whose
  facts are connected through shared atoms, and one inside the old hypotheses would have been
  found already; a `Leads` target gives neither tactic anything.
- Deferred (Javier, 2026-12-03): function summaries (prove a callee once and reuse the result at
  each call instead of executing its body again). They need a frame property of `Machine.step`
  (a callee's steps do not look at the caller's frames) and a call rule; to be done after
  everything else.

## 2026-12-03: The `Memory` abstraction is generic, as in the spec
- Decision (Javier): Tree Borrows comes with MiniRust's `Memory` trait ported as a typeclass
  with its associated types (`Provenance`, `FrameExtra`, `Params`); `BasicMemory` is generic in
  its provenance extra and allocation extra as in `mem/basic.md`, and the language (values,
  pointers, machine, steps) is parametrised by the memory model; the harness instantiates
  `interp` with the basic or the Tree Borrows memory by the `--minirust-tree-borrows` flag. The
  alternative, one concrete memory with a runtime switch on the model, was smaller but a
  structural deviation from the spec.
- Reason: fidelity to the spec comes first, speed second (Javier). The first commit routes only
  the basic model through the typeclass and is measured (12 example proofs, probe samples,
  suite times) against main before Tree Borrows is ported on top; a noticeable slowdown of the
  proofs is reported to Javier before going further.
- Not wanted (Javier): equivalence proofs for the representation choices of `docs/DEVIATIONS.md`
  that are argued in prose; they stay as they are.
- Measured (2026-12-03), basic model through the class against `main`: the 12 example proofs
  436.7 s against 433.6 s (+0.7%, same-time A/B; `docs/perf/HISTORY.md`), after adding one
  `run'` equation per memory operation and, for the basic model, `allocate` and `deallocate` in
  one equation each; first written they were +14.5%. Suites: same agreement on all five; `interp`
  faster (rustc-mir-opt 341 → 216 s, rustc-ui 54 → 37 s), since the memory is now updated in
  place by the spec-shaped code itself (state passing in `MemM`), and the `…Fast` `@[csimp]`
  versions are gone. Probe (40 suite programs, same-time A/B): 40/40 proved on both, +5.3%
  wall time, symbolic steps +0.7%; the rest is outside the steps. Not taken as a noticeable
  slowdown; Tree Borrows is ported on top.
- Also from the spec: `retag_ptr` is called at `AddrOf` and in `retag_val`, `end_call` at
  `Return` and `ResumeUnwind`, and every frame gets `extra := M::new_call()`; for the basic model
  these are the identity / no-ops, as before.

## 2026-12-03: Tree Borrows ported; the test oracle schedules threads round-robin
- Tree Borrows is `src/MiniRustLean/Mem/TreeBorrows/{StateMachine,Tree,ReborrowSettings,Memory}.lean`
  (the three state-machine files of the spec in one module, the enums of `tree.md` they use at
  its top), with `instance treeBorrowsMemory : Memory TreeBorrowsMemory` on the generic basic
  memory. The tree operations are pure functions with structural (mutual) recursion over the
  children; see `docs/DEVIATIONS.md`.
- The harness parses the machine flags as `MinirustMachineConfig::consume_arg` (`miniutil`):
  `--minirust-tree-borrows` runs `interp TreeBorrowsMemory {}`,
  `--minirust-tree-borrows-implicit-writes` (only after it) sets `implicit_writes`; any other flag
  is `unsupported`.
- `Machine::step`'s thread `pick` hints the thread after the active one, not the active one.
  Reason: with the old hint, `Oracle.test` never switched away from a thread spinning on an
  atomic (`while atomic_load(..) == 0 {}`), so the 4 MiniRust Tree Borrows tests that
  synchronise two threads that way ran out of fuel; `minirun` picks at random and finishes them.
  The hint has no semantic meaning (any oracle is a valid execution), so this changes only which
  of the spec's executions the test harness runs: a fair one instead of an unfair one. It is not
  tuned to those tests: round-robin is the standard fair deterministic schedule. The one-thread
  step lemma `step_run'_single` keeps its statement (`(0 + 1) % 1 = 0`).
- `scripts/CheckTrusted.lean` also checks the two `Memory` instances (`basicMemory`,
  `treeBorrowsMemory`) as roots, since `interp` is generic in the memory model.
- Proof side (`Proof/TreeBorrows.lean`): the Tree Borrows definitions in `minirust_unfold`, the
  instance's methods one equation each, `run'` equations for the two liftings onto the inner
  basic memory (`onMem`, `onMemNd`, as `ConcurrentMemory.onMemory`), and the general list/array
  lemmas the operations need in `minirust_simps` (from `minirust.collectSimp`). `Node.transition`
  loops over `List.range size` (a list literal for symbolic execution) instead of a `Std.Range`,
  which `simp` does not unfold; same offsets, same order. Example: `frozenWrite_spec`
  (`src/Examples/Triples/FrozenWrite.lean`, 15 s): a write through a raw pointer made from `&x`
  is UB under Tree Borrows.
- Found on the way: the list-literal dsimprocs of `Proof/Unfold.lean` panicked (`appArg!`) on a
  partial application matching their pattern; they now check the arity first (no change on full
  applications).

## 2026-12-03: miri-test-libstd: one program per test, from an adapted copy of the test crates
- Decision (Javier, after a feasibility probe): export `coretests` and `alloctests` (not the
  `std` unit tests or doctests) with `scripts/export_libstd_tests.py`; `minirun` is the oracle
  interp is compared against; Miri is not run as a second oracle.
- One program per `#[test]`, not one translation per crate as first proposed: `minimize`
  translates everything reachable from `main` and aborts the whole translation on the first
  unsupported function, so a crate-wide program with ~3,600 tests would not translate at all.
  Per test, a crate root with only the test's top-level module and the helper modules (those
  without tests) compiles in seconds.
- Tests are listed by the test expansion of `minimize` as rustc (`--test -Zunpretty=expanded`),
  not by scanning the source: macro-generated tests (`float_test!`, `panic_cases!`, …) and
  nested modules are included, and `#[ignore]`/`#[should_panic]` come from rustc. Translation
  uses `--cfg miri` (Miri's view of the suite, e.g. its `cfg_attr(miri, ignore)`) and
  `--cfg test` (as libtest's `--test`).
- Adaptation of a copy under `build/` (the vendored tree is not edited): `#[test]` →
  `#[cfg_attr(minirust_list, test)]`, tests and modules `pub(crate)`, a generated `main` that
  calls the test (unwrapping a `Result`).
- Dependencies: `rand`, `rand_core`, `rand_xorshift` are fetched by cargo and built with
  `minimize` as rustc; the exporter fails unless every package has the version and checksum of
  the vendored `library/Cargo.lock` (cargo picked a newer `rand_core` until it was pinned), so
  no pin outside upstream's is introduced.
- Expected result: `stop`, or `abort` for `#[should_panic]` (nothing catches a panic in a
  MiniRust program); stdout is not compared.

## 2026-12-03: Function summaries: `Leads` up to the callee's return, composed by `Leads.bind`
- Done last, as decided (Javier, entry "Deferred" above). `Leads o I Q m` is now partial
  correctness up to a target (every run from `m`, up to the first state in `I`, satisfies `Q`
  if it ends before), defined by a fuel-indexed `LeadsN`; the old introduction rules are
  theorems with the same statements, so every proof built unchanged. That makes the call rule a
  theorem, `Leads.bind`: a run up to `R`, then runs from every `R`-state. The old inductive
  `Leads` (a finite symbolic execution) could not be composed with a summary that is itself a
  `Leads` up to an exit.
- A summary of `f` (`Proof/Call.lean`) is a `Leads` from the machine right after the `Call` step
  to `CallExit`, with everything that belongs to the callers a variable: their allocations `pre`,
  frames `cf :: callers`, the oracle's choice counter, the output. It is proved once by symbolic
  execution of `f`'s body in that symbolic context (recursion: by induction, the hypothesis
  applied at the inner call), and applied at each call by `minirust_call` (regroup the
  allocations as `pre ++ callee's`, unify, close the side conditions).
- No separate frame theorem for `Machine.step` (that a callee's steps do not look at its
  callers' state), against what the "Deferred" entry assumed: it would be a large proof about
  every statement and terminator, and it is not needed, because the summary's own symbolic
  execution would get stuck on the variables if a step looked at them. `minirust_step` now fails
  (and leaves the goal) when symbolic execution cannot finish a step, which is where a summary's
  execution reaches its return into the variable caller frame; that case never occurred in the
  existing proofs (all 13 build unchanged).
- Smallest scope that covers the examples, kept open: one thread, the basic memory model,
  callees that do not stop the program (postcondition `False`), the caller's return place a
  whole local (`RetSlot`). The same `Leads.bind` takes summaries with a stopping postcondition
  (UB, panic) or for Tree Borrows when a program needs them; the definitions in `Proof/Call.lean`
  are what would be generalised.
- Measured on `max(max(a, b), c)`: the summary of `max` plus `main` 34 s, against 84 s by
  symbolic execution through both calls (whose 2 × 2 paths each run the rest of `main`).

## 2026-12-04: `int2ptr`: the angelic `predict` as an oracle stream, angelic meaning on top
- Decision (Javier, from three options: angelic oracle, daemonic pick, heuristic in `interp`):
  `Oracle` gets a second stream, `predict n count` (an index into the candidates), answered
  like `pick` (an index out of range ends the run with `noBehavior`). `IntPtrCast.int2ptr`
  predicts among `none` and the exposed provenances (the values satisfying the spec's
  predicate). `interp` stays the one interpreter and just follows the oracle.
- The spec's `predict` is angelic: a guess that avoids UB is taken if one exists. That is a
  predicate on top of `interp` (`Proof/Angelic.lean`): `AngelicRun` (the run with valid
  predictions `p`, UB only if every valid prediction gives UB) and `AngelicPartialCorrect`.
  Theorems about programs that cast integers to pointers use it; every existing theorem
  (`∀ o`) implies its angelic form (`of_forall`), so nothing else changes. `p` is a function of
  the choice index, so it may depend on all of `o`'s answers, also later ones (a prophecy).
  Daemonic `predict` (rejected) would make theorems stronger than the spec; a heuristic in
  `interp` (rejected) is not the spec's choice in general (several exposed tags under Tree
  Borrows, addresses at allocation boundaries).
- Tests: `minirun` cannot run `predict` (libspecr's is `unimplemented!()`), so the 53 tests that
  reach `int2ptr` have no MiniRust reference. The harness finds the angelic predictions by
  depth-first search (`angelicRun`: first UB-free run in candidate order; if all give UB, the
  run with the first candidates; at most 1000 runs) and reports such tests as `no-reference`,
  compared with the suite's expectation only: 43/53 match it (Miri 38/44, rustc-ui 4/8,
  mir-opt 1/1). The 10 others: 5 Stacked Borrows tests (Miri's model; MiniRust has none), 1
  test Miri itself does not support (`strict_provenance_cast`), and 4 rustc
  precondition checks that MiniRust reports as UB (the known class "UB that rustc's run-time
  checks turn into a panic", as their `.null` siblings, which `minirun` runs).
- Proof layer: `run'_predict` (step equation) and a split in `minirust_step` on a prediction
  `o.predict k count` (one case per candidate and one out of range). Example `int2ptr_spec`.
  State a prediction as a hypothesis on an arbitrary oracle (`∀ n c, o.predict n c = c - 1`),
  not as `o.withPredict f` in the goal: symbolic execution then sees the usual oracle terms.
- Found on the way: two proofs of the same program in one file could deadlock. `minirust_exec`
  held a global mutex for the whole `simp` of a step, and that `simp` could wait for work of the
  other proof, which was blocked on the mutex. The `omega` state of a step is now per thread
  (`ThreadRef`; a Lean task runs on one thread from start to end), and the mutex is gone. The
  cross-proof memos stay shared (their entries were already checked against the proof's
  environment). The 15 common example proofs: 644.9 s → 593.3 s (`bench_proofs.py --jobs 4`,
  same machine, same session): files with two proofs now run them in parallel.

## 2026-12-04: Spec-lemma audit (`scripts/check_constructs.sh`)
- Context: the full deliverable asks that "every spec construct has a spec lemma" (rule 8). The
  per-construct equations are the definitional equations of the evaluation functions in
  `minirust_unfold` (2026-11-29), but nothing checked that each construct is covered.
- Decision: `scripts/CheckConstructs.lean` puts every constructor of `Statement`, `Terminator`,
  `ValueExpr`, `PlaceExpr`, `ArgumentExpr`, `Constant`, the operators, `IntrinsicOp` and
  `IntrinsicLockOp`, and of `Ty` (for `Ty.decode` and `Ty.layout`), with variables as fields, into
  its evaluation function, and checks that `simp only [minirust_unfold]` rewrites it and leaves
  no call or `match` on the constructor (instance arguments excepted: `simp` does not rewrite
  them, e.g. the `Decidable` instance of an `if`). Also every method of both `Memory` instances.
  Constructors whose equation splits on a field too are checked in a context with that field a
  constructor: `ValueExpr.Union` over its type, `Lock` over the lock operation, a tuple's layout
  over its unsized field. `Ty.encode` dispatches on a (type, value) pair and is not in the check.
- Result: 149/149, nothing to add. The check fails when an equation is removed from the set
  (tried with `eval_rel_op` and `basicMemory_load`).
- Why a check on the simp set, not a list of named lemmas: the property symbolic execution needs
  is that the set the tactics use reduces the construct; a lemma outside the set would not help.

## 2026-12-04: `vcgen` in a whole proof (open question 7): measured, left to Javier
- Context: the first milestone asks for triples "through the WP layer"; the examples use the
  step logic, connected to `Std.WP` by adequacy (`MachineM.wp_eq`) and `Leads.of_triple`/`of_wp`.
  The 2026-12-01 measurement was on one step in isolation; this one is inside `print42_spec`.
- Tried: after `minirust_init`, `apply Leads.of_wp` and `vcgen [Machine.step, throwDeadlock,
  reset_data_race_tracking, getCurFrame, curFrame, activeThread, Thread.curFrame, unwrapOr,
  eval_statement, eval_terminator, specPanic]` (`vcgen` needs every non-primitive the step calls
  unfolded or given a `@[spec]`; it stops at the first one it lacks). 4.5 s, two VCs:
  1. the deadlock branch: closed by `minirust_simp` + `minirust_contra`;
  2. the rest of the step as one raw monadic term, `match (do …) o m with | ok … | error …`
     (~2700 lines), still stuck on the oracle's thread pick. It is the same work the symbolic
     executor does, in a shape its tactics do not take (they rewrite `x.run' o m`).
- Finding: `vcgen` does the monadic glue of `Machine.step`, not the execution of a concrete
  program: that needs ground reduction of the evaluation functions on program data, which is
  `simp`'s job. Making `vcgen` drive the steps would need a `@[spec]` triple per evaluation
  function and per memory operation, each proved by the same `simp` execution, for a slower
  result (2026-12-01).
- Not done: no example was changed. Options for Javier in `docs/PROGRESS.md`, question 7.
- **Decided (Javier, 2026-12-04):** `vcgen` was the default only; as it is not adequate here, it is
  dropped. Option (a): the WP layer is the step logic (`Exec`/`Leads`, the loop rule
  `Exec.of_cycle`), proved sound against `interp`, plus the `Std.WP` instance of `MachineM` with
  its adequacy theorem (`wp_eq`, `triple_iff`, `Leads.of_triple`) for anyone who states a step
  as a `Std.WP` triple. Removed: the `@[spec]` lemmas for `pick` and `liftResult` and
  `Leads.of_wp`, which only served `vcgen` (no proof used them). The milestone's "triples
  through the WP layer" are the examples proved with the step logic (16, four with a loop).

## 2026-12-04: Automatic function summaries for long proofs: not done
- Context: question 9; Javier: do it if it makes a big performance difference.
- Estimate from the measurements (`docs/PERFORMANCE.md`, "Step cost in long programs"): a step
  costs about 2× more late in `trait_object` (2.1 s with 120–139 allocations) than early (0.9 s
  with 20–39). Running callees on a machine whose caller state is variables would bring late
  callee steps towards the early cost: at best about 2× on the long programs' steps, minus the
  cost of proving each call-site summary and composing it (`minirust_call`), on the minority of
  proofs that are long. Short proofs and the example proofs would not change. It also needs a
  new kind of summary (callees that access the caller's memory through pointers).
- Decision: not a big enough difference for a multi-session piece of work; time goes elsewhere.
  Summaries written by hand (`Proof/Call.lean`) remain available to agents.

## 2026-12-04: Feature filter: a census of each test's MIR, independent of minimize
- Context: Javier wants a full list of supported and unsupported features (scope, cause), and
  tests filtered *beforehand* by feature, instead of taking `minimize`'s verdict as the oracle,
  so that problems in either tool show up; coverage must show each unsupported feature's
  impact.
- Choice (Javier, from two options): detect features in MIR, not in the source, because most
  gaps sit inside std code the test reaches (`println!` → `cttz_nonzero`, `Vec` →
  `__rust_dealloc`). `tools/mir-census` is a rustc driver (pinned nightly, the sysroot
  `minimize` built, `minimize`'s rustc flags, hence the same MIR). It walks every function
  reachable from `main` (calls, drop glue, reified fns, vtables, fn pointers in constants and
  statics) and records facts (`kind:detail`). It shares no code with `minimize`, and it lists
  every gap where `minimize` stops at the first. The only MiniRust model it builds in is the
  panic boundary (panic entry points are not entered, as MiniRust models a panic without its
  message).
- The catalog is `docs/features.toml`: features with status, scope, cause
  (spec | minimize | out-of-scope | census), evidence and fact patterns; the first match wins.
  `scripts/feature_filter.py` runs the census with each exporter's own `minimize` command (it
  calls the exporter's `export_one` with `exportlib.translate` replaced), stores the facts in
  `tests/<suite>/features.json`, classifies at report time (changing the catalog needs no
  re-census), and writes `docs/FEATURES.md`. `coverage_report.py` adds a filter section.
- The harness categories are unchanged. The filter is a second, independent verdict beside
  `minimize`'s, and the disagreements between the two are the point.
- Result: the filter and `minimize` agree on 8,385 of 8,394 tests. No test is filtered but
  translated. Five pass the filter but fail in `minimize`: 2 resource limits, and three new
  `minimize` bugs (M11–M13, `docs/UPSTREAM-BUGS.md`). The cross-check also corrected the
  catalog once: `minimize` does switch on `char`, and the FIXME saying otherwise is stale. A
  full census takes about an hour, mostly the libstd suite.


## 2026-12-05: minimize is built with this repository's fixes for its upstream bugs
- Context: `docs/UPSTREAM-BUGS.md` lists bugs in `minimize` that give valid programs wrong
  verdicts (M1, M2, M3, M8, M9), ill-formed programs (M4, M5, M6) or crashes (M7, M11). Each was
  reported upstream with a fix (issues #305–#322, a comment on #202). Javier asked for a
  `minimize` without them now, not after the upstream merges.
- Choice: `patches/minimize/NN-<bug>.patch`, a stack against MiniRust `d55ab41` made from the
  upstream branches. `scripts/export_minirust_tests.py` applies it to a copy,
  `build/minimize-src`, and builds `minimize` and `minirun` there; every other exporter and
  `scripts/minimize.sh` use that build. This is how CLAUDE.md rule 1 asks for upstream patches
  (as `patches/minitest-export.patch` already is), and `upstream/minirust` stays byte-exact.
  Manifests record `minimize_patches` next to `minirust_commit`.
- The spec is untouched: every fix is in the translation, so `interp` is unchanged and still
  ports the pinned spec. `minirun` is rebuilt from the same copy but its code is the same.
- The suite in `tests/minirust` is still upstream's tests only; the regression tests the patches
  add run with `./mini test` on the patched copy.
- M5 and M8 may change upstream (M5's PR waits for an answer on box validity; M8 rejects a `main`
  that does not return `()`, while upstream might add an exit status instead). The patches follow
  the upstream branches; update them if those change.
- M12 needs no patch: for rustc-ui tests that set `rustc-env`, the exporter runs `minimize` with
  `MINIMIZE_BUILD_SYSROOT=off` and the prebuilt `--sysroot`, so the variables reach only the
  translated crate.

## 2026-12-05: minimize provides missing functions as MiniRust code (patches 11-13)

`docs/PLAN-VG-SUPPORT.md`, part A (Javier: go with the recommended options). The allocator
functions, the memory intrinsics, the hint and bit intrinsics and Miri's
`miri_promise_symbolic_alignment` are provided by `minimize` as ordinary MiniRust functions
(`shims.rs`) built from existing operations and intrinsics, not as new spec operations. **Why:**
the maintainer's direction on #202 ("without having to hard-code that into the spec itself") and
on #12 (copy, copy_nonoverlapping, compare_bytes "can probably be implemented as regular MiniRust
functions"); the spec, the JSON format and `interp` stay unchanged, so nothing is added to the
trusted port. Details:
- Untyped copies move bytes as one-byte unions, so uninitialised bytes and provenance are kept.
- Preconditions of the intrinsics (alignment, non-null unless nothing is accessed, size
  overflow, overlap) are checked with `Assume`: UB, with the message of `Assume`.
- `is_val_statically_known` is `false` (always a correct answer).
- A program with its own `#[global_allocator]` is rejected (the shim would forward to it).
- Found on the way: M14 (drop of an unsized place, patch 14), and that `{:x}`/`{:?}` formatting
  is UB in MiniRust (`core::fmt` calls formatters through `fn(NonNull<()>, …)` transmuted from
  `fn(&T, …)`, which `check_abi_compatibility` rejects; its FIXME says `repr(transparent)` is not
  modelled): a documented deviation of the spec from Rust, not a bug.

## 2026-12-05: Total correctness (`Proof/Total.lean`)

Plan part B. Javier, question 2: "every real run is ok": a run whose oracle answers a `pick`
outside what the spec allows (`noBehavior`) is vacuous, as in partial correctness.
- `TotallyCorrect M params prog Q := ∀ o, ∃ N, ∀ fuel ≥ N, TotalCorrect Q (interp … fuel prog o)`,
  with `TotalCorrect Q r := r.1 ≠ outOfFuel ∧ (noBehavior ∨ Q r.1 r.2)`.
- `Reaches o I Q m` is the inductive twin of `Leads` (constructors `here`, `next`, `stop`;
  `Reaches.step` in `AfterStepT` form, so `minirust_step` executes `Reaches` and `Leads` goals the
  same way). `AfterStepT`/`OutcomeOkT` do not accept `outOfFuel` (only `runSteps` throws it), so
  no theorem about `Machine.step` is needed.
- Rules: `bind`/`call` (total summaries), `mono`, `toLeads` (total implies partial), loop rules
  with a variant (`Reaches.cycle` on a measure of the machine; `Reaches.cycleEx`/`Ends.cycleEx`
  with the invariant `∃ x, P x m` and a measure on `x`, e.g. the iteration count). Recursion: a
  total summary proved by induction on the argument.
- Entry: `totalCorrect_of_init`, `TotallyCorrect.of_init` (fuel monotonicity for "every larger
  fuel"); tactic `minirust_init_total`.
- Examples (`src/Examples/Total/`): `max3_total`, `heap_total`, `sumTo_total` (recursion),
  `factorial_total` (loop, variant `n - j`). The partial-correctness proofs are unchanged.

## 2026-12-05: Signed integer decode as a pre-rewrite (`Proof/SignedDecode.lean`)

Loads of symbolic signed integers were decoded byte by byte with an `omega` call per byte, which
made a loop over a slice unprovable in practice (`docs/PERFORMANCE.md`, "Signed integer loads in
one rewrite"). The fix is proof-layer only: one lemma per signed width that rewrites the whole
decode fold before `simp` enters it (`↓`), plus one lemma per width that removes the `emod` under
the type's bounds. The decode is not specialized to the measured programs: there is one lemma per
width. `interp` and the spec port are unchanged. Pre-rewrites are tried at every node, so the
change was gated on the example benchmark: no proof got slower, total −1%. Javier: a longer
library build is acceptable when the proofs get faster.

## 2026-12-05: Integer ranges by type name (`Proof/IntRange.lean`)

Javier: theorems state an input's range by its Rust type, `(ha : I32 a)`,
`(hb : ∀ x ∈ xs, I64 x)`, instead of two numerals. The names `I8` … `I128`, `Isize`, `U8` …
`U128`, `Usize` are VerificationGym's (`VG.Rust`, `adapters/rust/VGRust/Binding.lean`), so
statements read the same in both projects. Here each is an `abbrev` for its bounds
(`-2^31 ≤ i ∧ i ≤ 2^31 - 1`), defined directly rather than through VerificationGym's `IntTy.Fits`
(this project does not have `IntTy`); both unfold to the same propositions. `isize`/`usize` are
64-bit (the `x86_64` target). Each has a `@[simp]` lemma to numerals (`omega`'s form) and a lemma
equating it with the spec's `IntType::can_represent`. The example proofs start with
`obtain ⟨ha0, ha⟩ := I32.bounds ha`, which gives back the old pair, so the proof bodies and the
theorems' meaning are unchanged. Bounds that are not a type's range stay numerals (addresses
`a + 8 < 2^64`, `8 * xs.length < 2^63`, `sumTo v < 2^64` on a `Nat`).

## 2026-12-05: The feature catalog names the patch that provides a feature

Javier: `docs/features.toml` lagged behind patches 11-13: heap allocation, the memory, hint and
bit intrinsics and Miri's alignment promise were still `unsupported`, so the census filtered
programs that the patched minimize translates (all 10 VerificationGym translations, 80 programs,
on which native, `minirun` and `interp` agree). Each such feature is now `supported` with
`provided_by = "<NN>-<id>"` (the patch in `patches/minimize/`); a supported feature without it
is translated by upstream minimize. What a patch does not cover is its own `unsupported` entry:
`custom-global-allocator` (a new census fact, `alloc:custom-global-allocator`, emitted instead of
the `__rust_*` foreign call when the program declares a `#[global_allocator]`),
`volatile-intrinsics`, `introspection-intrinsics`, and `miri-extern` (Miri's other extern
functions). `docs/FEATURES.md` shows "Provided by" for every supported feature.

## 2026-12-06: Intrinsics with a specification fallback body run that body (patch 15)

Plan A5, item 1. Of the arithmetic intrinsics programs reach, only `saturating_add` and
`saturating_sub` have no body; `disjoint_bitor`, `carrying_mul_add`, `unchecked_funnel_shl/shr`
and `carryless_mul` have a fallback body marked `#[miri::intrinsic_fallback_is_spec]`, which Miri
runs as their specification (with `assume` for their preconditions). **Choice:** minimize
translates an intrinsic it has no translation for, but whose fallback is marked that way, as a
call of that body (the rule Miri applies, by the attribute, not a list of names); the saturating
operations are MiniRust functions written after Miri's `saturating_arith`. **Why:** the fallback
is the library's own definition and Miri's oracle, so the UB conditions are Miri's by
construction, and new fallback intrinsics need no new code. The census (`tools/mir-census`) also
enters these bodies, since minimize translates them: the 128-bit `carrying_mul_add`, for
example, reaches slice patterns there.

## 2026-12-06: Subslice projections as pointer arithmetic (patch 16)

Plan A5, item 2. MiniRust has an `Index` place but no place for a subslice (`[a, rest @ ..]`).
**Choice:** minimize translates `ConstantIndex` to `Index` (bounds-checked; from the end, the
length minus the offset) and `Subslice { from, to }` to the dereference of the address of element
`from` (an in-bounds `PtrOffset` of the base's thin pointer) at the subslice's type, an array or a
slice whose metadata is the remaining length. **Why:** no spec change, and the in-bounds offset
plus the dereference give the same UB as Miri's projection on any MIR rustc produces. Miri's
extra check that the length is at least the pattern's `min_length` is not repeated: rustc's MIR
tests the length before it projects, so only hand-written MIR can tell the difference (recorded
in `patches/minimize/README.md`).

## 2026-12-06: Custom DSTs as tuples with an unsized tail (patch 18), and bug M15 (patch 17)

Plan A5, item 3. **Choice:** a struct whose last field is unsized becomes MiniRust's
`Type::Tuple` with that field as `unsized_field`; the head ends (`end`) at the tail's offset in
rustc's layout, and MiniRust rounds it up to the tail's dynamic alignment as rustc does. Unsizing
a pointer to such a struct goes through `struct_lockstep_tails_for_codegen`, so the metadata
(length or vtable) is that of the tails, the same function codegen and Miri use. **Why:** the spec
already has unsized tuples, so no spec change; rustc's own helpers keep the layout and the
metadata equal to the compiler's.

Testing it exposed a separate `minimize` bug, M15 (`docs/UPSTREAM-BUGS.md`): a wide pointer in a
union lost its metadata, which `array::IntoIter` (a custom DST over `MaybeUninit<T>`) reaches for
any `for x in [&a, &b]` over trait objects. It gets its own patch (17), before the feature
(18), so that it can go upstream as a bug fix on its own.

## 2026-12-08: Heap inputs (plan C3) are stated as summaries over any caller's memory

Plan C3, `get_next` (HS-0108) and BST `search` (AV-0009). **Choice:** each theorem is a total
summary of the translated function (`Reaches` from the machine right after its call to the
machine after its return, `Proof/Call.lean`) whose caller context is symbolic: the caller's
allocations `pre` are a variable, and a predicate defined by recursion on the specification's
abstract value says that the input is stored there: `ListAt pre p xs ids` (list `xs` at pointer
`p`, node `i` in allocation `ids[i]`), `TreeAt pre p t` (AV-0009's own `BinarySearchTree` `t`).
Every node is a live heap allocation of the node's size, at an address a `Box` may point to, with
the value's bytes and its children's pointers, i.e. what `Box::new` makes; values are `i64`s, the
Rust signature's restriction of the specification's `Int`. The function-pointer table is a
variable too, with only the entries the function calls (`FnAt`). The precondition is the
specification's, verbatim (`search_precond t x`, i.e. `is_bst t`; HS-0108's non-empty list is
the node `x` itself), and the postcondition is the specification's, read on the memory after the
call: AV-0009's `search_postcond t x result` for the `bool` in the return place; for HS-0108, `x`
holds `[h]` and the result points to `t` in the same nodes. Both also state the frame: the input
structure is still stored, every other caller allocation is unchanged.
**Why faithful:** the specification quantifies over abstract values (every list, every tree);
the summary quantifies over every memory that holds that value, whoever built it, and over every
caller, so each abstract input is covered by every concrete layout `Box` can give it, and nothing
about the input is fixed by a driver. A driver that builds the input from a symbolic `xs` would
prove the function only for the memories that driver produces. A whole-program theorem from
`Machine.init` additionally needs `main` to build a structure of symbolic size on the heap
(`Box::new` in a loop through the allocator shims) and the drop glue to free it (recursive
`drop_in_place`), i.e. plan C4's library summaries, and an init of about 90 functions; the
summaries are what such a proof (or VerificationGym's entry function) composes with, by
`minirust_call`. The drivers in `src/Examples/rust/` serve the run check (`interp` = `minirun`).

## 2026-12-08: `minimize` output is deterministic (patch 19)

Plan C4.0. **Choice:** `patches/minimize/19-C4-deterministic-output.patch` makes two exports of
the same file byte-identical: functions are translated in the order of their `FnName`s, locals
and blocks in index order, and the JSON dump sorts every map by key; `MINIMIZE_FN_NAMES=<file>`
writes each function's Rust name. **Why:** upstream iterates over hash maps with a random seed, so
the same library function (`Box::new`, `Range::next`) got different ids and block numbers from
one export to the next, and from one program to the next. A summary proved about one export's
body would not apply to the same function in another program. With patch 19 a library function
has the same body in every program that uses it, up to the names it refers to, which C4.1
abstracts. It is a feature of ours, not an upstream bug.

## 2026-12-08: Library summaries hold in every program (plan C4.1)

**Choice:** a library function is imported as a *bundle* (`minirust_library B from "lib.json"
fn n [uses A, …]`, `Frontend/Function.lean`): the function and everything it calls, each body a
template over a structure `B.Names` of the names it refers to (functions, globals, vtables). A
summary is stated for any `prog : Program` and any `ns : B.Names`, under the hypothesis
`B.Body prog ns` (one `FnIn prog ns.f (B.f ns)` per function: `prog` contains that body under
that name) and `B.Ptrs fp ns` (each name has a function pointer, `FnAt`). A program instantiates
it with `minirust_library_in`, which finds the names in the program and proves `B.Body` by `rfl`
(checked by the kernel). **Why:** VerificationGym's translations are separate programs, each with
its own copy of the library (Javier, PROVING-RUST.md point 2). A summary about one program's
`prog.functions` would be proved again for every translation; a summary about a hypothesis per
body is proved once. The hypotheses are what the proof uses anyway (the steps look up the callee
by name, `List.lookup`, which the hypothesis rewrites), so the proofs are the same as for a fixed
program. **General proof enabler** (not an optimisation): it changes which programs a theorem is
about, not how fast it checks.

## 2026-12-11: The allocation path as a chain of summaries (plan C4.2)

**Choice:** `Box::<Node>::new` is proved by composing one summary per function on its allocation
path, each applied by `minirust_call` (or `minirust_call_h` when the callee leaves a heap
allocation live) in the proof of its caller: `alloc`, `NonNull::new`, `slice_from_raw_parts`,
`Global::alloc_impl_runtime`, `Global::allocate`, `box_new_uninit`, `Box::<Node>::new`
(`src/MiniRustLean/Library/`). A bundle that calls a summarised function names it with `uses`, so
its proof sees that function's body only through the summary. **Why:** executing
`box_new_uninit` whole (≈410 steps) grew the context to 2,500 hypotheses and took ≈30 minutes,
and the end of such a run ran out of memory instantiating the proof term nested under every
step's binders; the chain proves each link in 0.5-2.5 minutes. The summaries take the layouts of
VerificationGym's nodes and `i64` buffers (alignment 8, any size in `(0, 2^62)`).

A caller writes into the heap allocation a summarised call returned (the store of the boxed
value) where the call's exit put it: at index `j` of the call's abstract `junk`, with the
summary's postcondition as `junk[j]? = some …`. The steps reach it through
`List.getElem_append_left`, `List.getElem?_append_left` and `List.set_append_left`, added as
*local* `minirust_simps` in `Library/BoxNew.lean` (not to the global set, so no other proof
changes), and `CallJunk.set_heap` carries the leak condition over the store. The index is written
`pre.length + (j + n)` so that `Nat.add_sub_cancel_left` and `getElem_cons_succ` reach `junk`.
**General proof enabler.** Alternative not taken: making the new allocation explicit in
`CallExitH`'s list (`junk₁ ++ a :: junk₂`); the hypothesis form needs no change to `CallExitH`
and composes the same way through every link.

## 2026-12-11: Drop glue exits without a return slot (`CallExitZ`, plan C4.2)

`minimize` lowers drop glue to calls of `drop_in_place::<T>` whose return place is a dangling
zero-sized place (`⟨1, none⟩`, no allocation), and the shims call each other the same way. A
summary of such a function cannot end in `CallExit`, which writes the result into a caller
allocation `r` (`RetSlot`). `CallExitZ` (`Library/DropList.lean`) is the exit with no slot: the
caller's allocations, then the call's dead junk. The list drop is proved by induction on the
list with it; the freed nodes are `killAll pre ids`. General proof enabler; it moves to
`Proof/CallHeap.lean` with `minirust_steps_to_top` and `minirust_call'` in the cleanup (A7).
Alternative not taken: giving the drop summaries a fake slot (a zero-sized allocation), which
would not match the machine.

## 2026-12-11: Layout predicates are combinators over `Rep` (plan C5)

A binding layout of VerificationGym (`docs/API.md` §8) is a tree of layouts; MiniRust-to-Lean
cannot import VerificationGym's `Layout` (the dependency goes the other way). So
`Proof/Layout.lean` gives one combinator per kind of layout over `Rep α := List Allocation → α →
List Nat → Bytes → Prop` (bytes `bs` represent `v` in `allocs`, reading the allocations `ids`), and
the adapter's entry lemma (C6) maps each `Layout` to its combinator. **Why:** one frame property
(`Good`: a layout reads only its footprint) proved per combinator gives the frame lemmas for every
layout; the footprint is also what the leak condition names. Integers use the spec's own
`encodeInt`, so the predicate decodes as MiniRust does (the faithful-decoding obligation), with
bridges (`encodeInt_i64`) to the byte forms symbolic execution produces. Field offsets are
parameters (numbers from `minimize`'s layouts), because rustc reorders fields. Recursive
structures are one combinator, `otree` over a generic `OTree` (payload, children), with a header
predicate (nothing for `Box`, counts and borrow flag for `Rc`) and the parent's pointer passed to
the payload (back links). Alternative not taken: one predicate per concrete type, as `ListAt`
and `TreeAt` were; each would need its own frame lemmas.

## 2026-12-12: `bindK_ok` and `bindK_error` are not `rfl` lemmas (kernel deep recursion)

Summaries that read a `Layout` back from a callee's result (`layout_array`,
`RawVecInner::deallocate`) elaborated, but the kernel rejected them ("deep recursion detected";
with a higher `maxRecDepth` it ran out of memory). Bisecting the proof term with the kernel
found the failing node: an `Eq.trans` of `simp` whose two halves meet only up to definitional
unfolding, `bindK ((match … | some p => pure (p, ty) | _ => throwUB …).run' o m) k` against the
body of `k`. `simp` had used `bindK_ok` as an `rfl` lemma (a definitional step, absent from the
proof term), so the kernel had to check that equality alone. Its lazy unfolding unfolds the side
of greater definitional height first, which is `MachineM.run'` in the continuation, not
`bindK`. So it evaluated the rest of the step symbolically, through the place's discriminant and
the decoding of the 64-variant `Alignment`, without reaching a syntactic match. Now both lemmas
are proved by `bindK`'s equation lemmas (`Proof/Monad.lean`). `simp` uses them as rewrites:
first the first computation rewrites to `(.ok a, m')`, a definitional step against a constructor
that the kernel checks by evaluating one side, then the lemma applies with a proof. General proof
enabler; its cost on the existing proofs is measured in the A/B run of step A6. Alternatives not
taken: making `bindK` an `abbrev`, which the kernel would unfold eagerly, but which changes what
`simp` and unification see everywhere; or making only the affected summaries use local non-`rfl`
copies, which leaves the trap in every later proof.

## 2026-12-12: One side-condition discharger for every call tactic; lookups by `omega`

**Choice:** the side conditions of a summary applied at a call are discharged by one tactic,
`minirust_call_side` (`Proof/Call.lean`), which `minirust_call`, `minirust_call … as junk hjunk`,
`minirust_call_h` and the drop-glue `minirust_call'` all use. A module adds dischargers for its
own predicates through the extension point `minirust_call_side_ext`, tried only after every base
alternative fails (`Proof/Heap.lean`: `ListAt`, `BoxAddr`, `i64Bytes`; `Library/DropList.lean`:
lookups through `killAll`). A lookup in an allocation list after calls, e.g. a callee's
postcondition about the heap allocation it returned, is rewritten by `minirust_lookup`
(`Proof/Lookup.lean`) through `++`, `::` and `set`, with `omega` deciding each step from the
bounds in the context; `minirust_lookup_close h` closes such a goal from the callee's `h`. Its
side goals are discharged by `(try simp only [lengths]); first | done | omega`: `simp` may close
the goal alone, and `t <;> omega` is no fix, because `<;>` recovers from a failing `omega` by
logging the error and admitting the goal, so the discharger would never fail and `simp` would use
the wrong lemma.
**Why:** each library module had grown its own copy of the call tactic with extra alternatives,
and one copy's bug (`; try simp; done` parses as `; try (simp; done)`, so a failing alternative
reported success and left its goal) had to be fixed in every copy. Proofs spelled out each lookup's
index nested as the list is (`pre.length + ((junkL.length + (… + (j + 14)) …) + 13)`), which
breaks whenever a caller's list changes shape. A summary's statement now asks only what its proof
needs (`Global::allocate` and the `Box::new` chain no longer require the allocation `&Global`
points to, which a zero-sized access never reads: `spec/mem/basic.md`, `check_ptr`). **General
proof enabler.** Alternatives not taken: per-module macros (the former state), or one discharger
that knows every library predicate (`Proof/Call.lean` would import the heap layer).

## 2026-12-12: The field lemmas of the library summaries in one module, as scoped simp sets

**Choice:** the lemmas the library summaries (`Library/`) use to read and write a field of a value
stored in an allocation are in `Proof/Field.lean`. They are the offset of a field
(`Int.toNat_add_add_sub`), `drop` past a prefix, the chains of eight `set`s a store makes
(`List.set8`, `set8_sub`, `set8_of_length`, `set8_zero`), and the `i64` a store writes back
(`signed64_emod_emod`). The lemmas each summary added to the step `simp` with
`attribute [local minirust_simps] …` are three scoped simp sets, `MiniRust.Simps.Field`,
`Simps.Sublist` and `Simps.Prefix`. A file opens the ones it uses (`open scoped …`), with the same
lemmas it listed before. `vecHdr` is defined once (`Proof/Layout.lean`), and `Library/Bundles.lean`
imports `Proof/Field.lean` and `Proof/Lookup.lean` for every summary module. **Why:** the same
lemma lists were copied into twelve files, and lemmas every summary needs were defined in
whichever summary used them first (`List.set8` in `VecPush`, `signed64_emod_emod` in `BoxNew`).
**General proof enabler.** Alternatives not taken: adding the lemmas to `minirust_simps` itself.
That would change the step `simp` of every proof, the examples included, and the A/B
measurement of such a change waits for plan step A6.

## 2026-12-13: VerificationGym's Rust adapter places the arguments itself and calls the entry function

**Choice (Javier, 2026-12-13):** the adapter's `call` runs no code before the entry function. It
is `Entry.call` (`src/MiniRustLean/Entry.lean`): `Machine.init`, then the arguments placed with
the spec's own `memAllocate` and `typed_store` (heap nodes in `Heap` allocations, the targets of
`&`/`&mut` and the return place in `Stack` allocations), then the spec's `eval_call` of the entry
function from the start function's frame, as that frame calls `main`, then `Machine.step` until the
function returns. What it places is an `Entry.Image`: MiniRust values at MiniRust types, given
once every allocation has its address. The VerificationGym side (`adapters/rust/` there) turns an
abstract value and its binding layout into an image, and reads the results back with
`Entry.read`. It finds the MiniRust types by name in the table that `minimize` writes for the entry
function (patch 20, `Frontend/Types.lean`): field and variant names, discriminants, pointees and
generic arguments, which a MiniRust `Ty` leaves out.

**Why:** the machine right after `eval_call` has the shape every summary starts from
(`soloMachine … (entry frame :: start frame :: [])`), so the adapter's one lemma (`Impl.Correct`
from the entry function's summary) needs no symbolic execution, only facts about `Machine.init`
(`Proof/Init.lean`), about the placement and about the decoding. A panic unwinds into the start
function's abort block, as in a whole program. Alternatives not taken: running generated Rust code
that builds the arguments (a proof would have to execute that code for every input), and computing
rustc's layouts in Lean (field order, niches and padding are rustc's choices).

## 2026-12-13: One tactic closes a summary's junk condition; `TreeAt` in the proof layer

**Choice:** a summary that ends after a call proves the leak condition of its exit (`CallJunk`:
its own locals are dead, the callee's junk is as the callee left it) with
`minirust_call_junk hcj` (`Proof/Lookup.lean`), where `hcj` is the callee's junk fact. It splits
the condition over the junk list and closes each part as a dead local (`CallJunk.of_dead`) or as
the callee's junk (`CallJunk.of_eq hcj` with the lookup discharger). `minirust_lookup` also
rewrites a lookup at an index equal to 0 (`getElem?_cons_of_eq_zero`); before, it handled only
positive indices, and a lookup such as `(a :: l)[k + 3 - k - 3]?` stayed stuck. The binary-tree
layout (`BinTree`, `treeBytes`, `TreeAt` with its footprint `ids` in preorder) is in
`Proof/Heap.lean` next to `ListAt`, and `TreeAt.otree` (`Proof/Layout.lean`) states it as the
C5 `otree` layout, as `ListAt.otree` does for lists. **Why:** eleven summaries had their own copy
of the same five lines, and the copies had drifted (`omega` or the lookup discharger, with or
without `CallJunk.nil`). The tree drop needs `TreeAt` with a footprint, as the list drop needs
`ListAt`'s. **General proof enabler** and a bug fix (the zero-index lookup). Alternatives not
taken: keeping `TreeAt` in the tree's library module (the layout predicates are in the proof
layer, and `otree` needs it). `Examples/Heap/BstSearch.lean` keeps its own predicate over the
problem's tree type, without footprint.

## 2026-12-13: The allocations and addresses a summary's exit introduces are typed `Nat` and `Int`

**Choice:** a summary's postcondition names its new allocation and address with typed binders,
`∃ (kh : Nat) (ah : Int), …` (every summary in `src/MiniRustLean/Library/`). **Why:** an untyped
`∃ kn an` takes its type from the first use that fixes it. In `growOne0_summary` that was an
`Allocation` field, so `an : Address`, while in `growOne_summary` it was `ptrBytes`, so
`an : Int`. `omega` ignores facts over `Address` (`0 < an`), so in a caller the decoded
pointer `max an 0` (from `Int.ofNat_toNat`) did not reduce to `an`, its byte recomposition did
not collapse, and the push into an empty `Vec` built `omega` questions 80 levels deep (two
minutes each, then out of memory). **General proof enabler** (a bug fix in the statements).

The proof layer no longer depends on the binders' types: `proveByOmega` restates the question it
is asked over `Int`/`Nat` (`unfoldNumAbbrevs`, as it already did for the facts), and
`omegaRelevant` counts variables of type `Address`, `Size`, `Offset` and `Align` as numeric
(`isNumType`). Outside symbolic execution, `minirust_omega` (`Proof/Omega.lean`) does the same
restating before a plain `omega`. **General proof enabler.** The rewrites that removed a
`% 2 ^ 64` by hand in `Vec`, `DropList` and `DropTree` are gone: the wrap now reduces by itself.

## 2026-12-13: Shared chains are placed directly, as `std` lays them out, with their nodes explicit

**Choice:** (Javier, 2026-12-13.) VerificationGym's adapter places an input of `Rc<RefCell<_>>`
nodes directly in memory, as `std` lays it out (`RcInner { strong, weak, value: RefCell { borrow,
value } }`, rustc's offsets), with the counts Rust keeps: a node's strong count is the number of
`Rc`s to it (its predecessor's `next`, a header's `head`/`tail`, a cursor's `current`, a
`nodeAt` argument), its weak count one more than the number of `Weak`s to it, its borrow flag
`0`. The layout predicates of shared chains (`Proof/LayoutRc.lean`) take the chain's nodes as an
explicit list (`Seg`, `RcChainAt`, one predicate per layout with the nodes as a parameter), not as
an `otree`, which stays for `Box` chains and trees and for `Rc` trees. **Why:** the alternative,
running the harness's Rust builder in `interp`, would need summaries of the ~370 `std` functions
that build and link the nodes, for no gain in what the proofs show. The chains are symbolic (a
list of unknown length): a list of nodes gives proofs by induction and splitting at any node
(`Seg.append`, `Seg.get`), and lets two parameters or a cursor name the same nodes (`nodeAt`,
`joins`, `cursor`), which a tree of owned children cannot. **General proof enabler.**

Summaries of the `Rc`/`RefCell` methods come from a second library program
(`Library/rust/rc.rs`, bundles in `Library/BundlesRc.lean`), so that `lib.json`'s function
numbers, and every bundle and summary over them, stay unchanged. `minirust_library … uses A`
accepts a bundle `A` of another dump: its root is the function with the same Rust name, and its
closure is compared body by body (names numbered by first occurrence) with the other dump's, so
a mismatch fails at the declaration. **General proof enabler:** the `Rc` paths reuse the proved
allocation and deallocation summaries of `lib.json`.

## 2026-12-13: `Reaches` has a floor: no step below the depth a summary starts from

**Choice:** (Javier, 2026-12-13.) `ReachesF o d I Q m` is `Reaches` with a floor: its `next` and
`stop` rules apply only to a machine whose start thread has at least `d` frames
(`Entry.depth`). `Reaches o I Q m` abbreviates the floor `Entry.depth m`, so every statement keeps
its text. **Why:** `Entry.call` returns at the first machine with one frame and the adapter reads
the result there. Without the floor a summary could pass such a machine outside its target and
reach the target later, or stop with `noBehavior` (an oracle answer at any later step), so the
call's result was not the summary's. The alternative, theorems that a step only changes the top
frame, would still leave a gap with spawned threads. The tactic discharges the floor (one
`omega` on two stack lengths per step); calls lower the callee's summary to the caller's floor
(`ReachesF.floor`); a loop inside a function asks that the invariant's machine is above the
floor (`minirust_inv_depth`), a whole program's loop keeps the program's floor in its rounds. **General proof enabler** for every summary used through `Entry.call`.


## 2026-12-14: Proof-layer fixes go in one batch, added beside what proved modules use

**Choice:** (Javier, 2026-12-14.) Fixes to the proof layer that need a full rebuild (about six
hours) are collected and applied together. They are additions: new tactics and lemmas
(`Proof/Drop.lean`: `minirust_exit`, `minirust_junk_dead`, `minirust_alloc_facts`, more rules
for `minirust_call_side_ext`; the byte lengths in `minirust_simps`), next to the tactics the
proved library modules use, which keep their behaviour (`minirust_return` still runs the
executor on the exit goal). **Why:** a change to what a proved module relies on can break it
only at the rebuild, which is when nobody can fix it; an addition cannot. `signed64_emod_emod`
stays out of the executor's simp set for that reason: five library proofs rewrite the sign wrap
by hand and would stop making progress. **General proof enabler:** `minirust_exit` closes a
summary composed of many calls without the executor's `simp` over the whole exit machine with
every hypothesis, which took more than 45 minutes on the `Weak` drop (870 hypotheses), and
`minirust_alloc_facts` replaces the hand-written lookup facts every summary repeated.

## 2026-12-16: The proof-layer batch and its full rebuild come before the new drop shapes

**Choice:** (Javier, 2026-12-16.) The proof-layer batch (`docs/PROGRESS.md`, "Next proof-layer
batch") is implemented now, with the full rebuild through `scripts/parallel_build.py`, before the
drop chains of the doubly linked list and the tree (C4.3) and not at A6. **Why:** those two drop
chains are the largest proofs still to write; done before the batch they would use the
workarounds and need rework after it. The batch costs about 2-3 days either way (implementation,
rebuild, repairs). The rebuild runs in its own worktree, so the generic `Rc` summaries and C6.3
continue meanwhile. The 2026-12-14 rule still holds: each fix is an addition beside what the
proved modules use, unless the module is changed with it.

## 2026-12-18: A summary that moves a value of a variable type assumes the type's equations

**Choice:** `RefCell::new`, `Box::<RcInner<_>>::new` and `Rc::new` move their payload as a typed
value, so the executor decodes, encodes and compares a tuple type whose field list is a parameter
of the summary. The equations of `Ty.decode` and `check_abi_compatibility` for a tuple in
`minirust_unfold` are stated per constructor of the field list, so both stay folded for a variable
list, and the summary takes one hypothesis, `TypedBytes ty v bytes` (`Proof/TypedCopy.lean`): `bytes`
decode to `v`, `v` encodes to `bytes` and is valid, the type is ABI-compatible with itself, and a
retag changes nothing. A caller proves it for
its layout by `minirust_typed_bytes`. The store of a byte list of variable length is one append
(`storeBytes`, an equation of `BasicMemory.store` proved by `rfl`; the spec port is unchanged).
**Why:** one proof per method instead of one per method and node type. **Alternative not taken:** a
general theorem that decoding and encoding are inverse for every type; it is a much larger proof
(enums, unions, padding), and the summaries need the fact only at one value. **Freshness** travels
the same way: the allocation summaries export that the new block overlaps no live allocation of the
caller (`Fresh`), a stronger conclusion under the same hypotheses. **General proof enablers**, both:
without them the generic summaries and a copy into a fresh buffer (`to_vec`) cannot be stated or
proved.
## 2026-12-19: `Box` and `Vec` summaries generic in the payload, before the remaining `Rc` drops
- Context: they were an option for the end of the plan (2026-12-16). Counting the functions the 305
  translated VerificationGym problems call: 56 box a node, with 15 node layouts, of which `lib.rs`'s
  `Node` and `Tree` fit 27; `Vec` is used at `i64` (20), `usize` (11), `u64` (6), `char` (6) and others.
- Decision: do them next, `Box` then `Vec` (Javier left the moment to Claude, 2026-12-19), with
  `to_vec`, `extend_with`, `resize` and `clone` proved directly in the generic form; then the rest of C4.3.
- Why: they unblock the most problems, and proving more `i64`-only `Vec` functions first would be redone.
- Consequences: the long `Vec` growth proofs are redone once; the `Rc` drops come later.

## 2026-12-19: How the `Box` summaries describe a payload
- Context: `Box<T>` and `Option<Box<T>>` for the 15 node layouts of the translated problems, as lists,
  trees and three-way trees, starting from what the entry lemma gives (`Rep.otree`).
- Decision: no description of a payload as a list of fields inside the summaries. (1) Functions that only move
  the pointer depend on the payload's size (`BoxTarget sz`). (2) `Box::new` takes any type, value and bytes
  with `TypedAt pre ty v bs` (the bytes decode to the value, encode it, and it is valid in every memory that
  extends `pre`); `TypedAt.tuple` proves it for a struct from its fields, `typedAt_node` for the nodes of the
  entry lemma (`NodeSpec`). (3) Drop glue is a relation between memories (`DropsTo`), one lemma per glue
  function; a whole structure is an induction on `Rep.otree` that asks `NodeGlue` of the payload.
- Why: `drop_in_place::<T>` has one body per number of fields that need a drop, so a field list as a parameter
  of one summary would have to execute a variable number of blocks; with `DropsTo` the number of children is
  fixed only in `dropFields1`/`2`/`3`, and a field with a drop of its own (`Vec`, an enum) fits by its own `DropsTo`.
- Keeps open / consequences: a node with more than three fields that need a drop needs its `dropFieldsN` (one
  more dump and the same proof). Payloads are aligned to 8 bytes (every node of the problems is).

## 2026-12-20: One theorem for the drop of every structure of `Rc` nodes
- Context: the drop of `Rc<RefCell<T>>` nodes in the 25 translated problems that have it: chains with and without
  `Weak` back links (two field orders), trees with strong parent links (cycles), nodes that other handles keep.
- Decision: as for `Box`, one `DropsTo` per function of the glue (`Library/DropRc.lean`), and the structure by an
  induction that executes nothing. The induction is not over a layout but over the handles the drop runs through
  (`RcDrop`: the last handle of a node with its fields, a shared handle, a `Weak`, a null link), and the memory is the
  old one with other counts in the headers (`recount`). The hypothesis is arithmetic on the counts (`RcDrop.Ok`).
- Why: an induction over a layout needs one proof per shape, and while a node's value is dropped its header is in
  a state that no layout describes (strong count 0, the back links of its successors still counted). Counts say it
  for every graph, cycles included.
- Consequences: it replaces the singly linked proof and the unfinished doubly linked one (branch `dll-drop`). A proof
  gives the tree of handles of its own drop; `Library/RcDropChain.lean` has it for a chain's last handle and for a
  shared handle of a chain or a tree. A node with more than three links needs its `dropFieldsN`, as for `Box`.

## 2026-12-20: How the `Vec<T>` summaries describe the element type and the buffer
- Context: `Vec` is used at `i64`, `usize`, `u64`, `char`, `u8`, `bool`, `Option<_>` and `Vec<_>` in the translated
  problems; the earlier summaries were for `Vec<i64>` with the alignment 8 written into every statement.
- Decision: an element type is a `Ty` with its size and alignment (`pt.layout T = .Sized sz al`, `0 < sz`,
  `sz % al = 0`, `ElemAlign al`: `al` is 1, 2, 4 or 8), and a value of it is moved as `TypedAt` bytes, as for `Box`.
  The memory of a `Vec` is its header `vecHdr` and its buffer `VecBuf` (`Proof/VecLayout.lean`): no buffer
  (capacity 0, the dangling pointer `al`) or a heap allocation with `sz * cap` bytes. The alignment stays a
  variable through the `Layout` and `Alignment` values of `std` (`Proof/ElemAlign.lean`); no case split on `al`.
  `RawVecInner`'s functions take the element layout as an argument, so they get one summary for all `T`; the
  functions generic in `T` are matched once per instance (`minirust_generic_library`). The drop of a `Vec<T>` takes
  the drop of its elements as a hypothesis (`DropsSliceTo`), which the glue of a concrete `T` proves.
- Why: this is exactly the entry lemma's `Rep.vec` (`Rep.vec_iff`), so a problem's proof uses the summaries
  without a conversion; a case split on `al` would repeat every proof four times.
- Consequences: element types with an alignment above 8 are not covered (none occurs in the problems). The
  `i64`/align-8 growth, push, `with_capacity`, `vec!` and drop modules were removed; their generic versions
  (`GrowAmortized`, `GrowOne`, `VecPush`, `VecWithCapacity`, `VecFromBox`) replace them.

## 2026-12-22: `to_vec` and `clone` for `T: Copy`, with the slice pointer as a variable
- Context: `<[T]>::to_vec` and `Vec::clone` end in `<T as ConvertVec>::to_vec`; `std` specialises it for `T: Copy`
  (one `copy_to_nonoverlapping`) and for other `T` (a loop of `clone`s with a drop guard). Every instance in
  `rust/vec3.rs` (`i64`, `u16`, `Option<usize>`) is `Copy`.
- Decision: the summaries cover the `Copy` specialisation, separately for `n > 0` (a new heap allocation holding a
  copy of the slice's bytes, `CallExitH`) and for an empty slice (`convertToVec_zero_summary`). The slice pointer is
  a variable `sp` with the hypothesis `sp = sa + sl.length`, and callees that read a local `Vec` or copy into a new
  buffer get corollaries whose pointer argument is `ptrBytes k a`: a summary's argument pattern
  `ptrBytes k (a + l.length)` does not unify with a caller's bare address.
- Why: the specialisation is what the translated programs run; a variable pointer lets `clone` (a buffer's
  address) and a slice of a local both use the same summary.
- Consequences: `to_vec`/`clone` of a non-`Copy` `T` (`Vec<Vec<_>>`) needs the other specialisation, not done. The
  empty-slice wrappers (`to_vec_in`, `to_vec`, `clone` of an empty `Vec`) are not done: the executor re-encodes the
  dangling pointer `al` as `UInt8.ofNat al`, which does not unify with `vecPtr al none`'s bytes.

## 2026-12-22: slices as `SliceRef`, iterators one theorem per outcome
- Context: the functions on slices are called with a whole buffer, a part of one, or the dangling pointer of an empty
  `Vec`; the ranges and `slice::Iter` are structs of integers and addresses that the caller holds in a local.
- Decision: a slice argument is `SliceRef sz al pre n q` (`Proof/SliceRef.lean`): `q = none` (dangling, `n = 0`) or
  `q = some (k, a)`, an address inside allocation `k`, whatever that allocation is. `next` has one theorem per outcome
  (`_some`, `_none`, and `_last` for `RangeInclusive`), and an integer the caller knows in another form is a variable
  with a hypothesis `n = ..` (`minirust_int_var`, `Proof/IntVar.lean`).
- Why: one statement serves arrays, `Vec`s and subslices; one theorem per outcome gives the caller a concrete return
  value without a case split inside its execution. A visible equation is a rewrite rule for the executor and would
  undo the variable, so inside a proof it is hidden behind `Unit →`.
- Consequences: `u64` and `usize` are the same MiniRust type, but `<u64 as Step>::forward_unchecked` has a cast that
  `usize`'s does not: `next` has separate bundles for them. `RangeInclusive<i64>::next` and `<i32>::next` are not
  proved (no VerificationGym translation calls them).

## 2026-12-22: `T`'s own functions in a generic `Vec` summary, and memory after a long callee
- Context: `extend_with` calls `<T as Clone>::clone` and `from_elem` calls `<T as IsZero>::is_zero`, whose bodies differ
  by type; the exit memory of `extend_with` has a loop's worth of dead locals.
- Decision: the bundle leaves such a function out (`leaving`), and the summary takes its behaviour as the hypothesis
  `RefCallTo` (`Proof/RefCall.lean`: called with a reference to these bytes, it returns those bytes). `CallPost`
  (`Proof/CallMem.lean`) describes the memory at the exit by lookups instead of an explicit list, and gives
  `CallExit` at the end.
- Why: one proof for every `T`, with a small obligation per type; an explicit list of the locals grows with the callee.
- Consequences: each element type needs its `RefCallTo` instances, once.

## 2026-12-22: The drop of an owned value, from the entry lemma's predicate of its type
- Context: nodes with a `Vec` next to their children (SB0002, SB0038), children in a `Vec` (`Vec<Option<Box<_>>>`,
  AV0073), and recursive enums (SB0006, SB0026). `Rep.otree` and `NodeGlue` describe only trees of `Option<Box<Node>>`.
- Decision: the statement `DropsV n sz r` is about any predicate `r` of the entry lemma (`StructV`, `VariantV`,
  `Rep.box`, `Rep.vec`): the glue `n`, called on a value that `r` lays out, frees exactly the value's footprint. There is
  one lemma per type constructor, none of which executes anything beyond its own glue function; the drop of a recursive
  type is a recursion on the value that applies them, written with the problem (15 to 40 lines). The loop over a slice
  takes the drop of each element as a chain of memories (`DropsRow`).
- Why: the entry lemma already gives these predicates for every type, so a proof needs no second description of its
  data; a new shape (`Vec<Vec<Box<_>>>`, an enum in a `Vec`) is a combination of the lemmas and not a new induction.
- Enum glue: the glue's body depends on which fields of which variants need a drop, so there is one bundle per such
  combination, with the layout (field lists, tag offset, size and signedness, discriminator, size of the enum) as
  parameters; a hypothesis on the tag's bytes (`TagIs`) says which variant is there, from `VariantV`.
- Consequences: `vg-tests/Drop` keeps, for each problem, only the functions of its translation that its drop reaches
  (`prune.py`; the kept functions are unchanged), so that the kernel's check of the bundles is short. `drop_otree` stays
  for the trees of `Option<Box<Node>>`; `nodeGlue_of_fields` connects the two.

## 2026-12-23: Three bundles each for `Vec::insert` and `Vec::remove`
- Context: the MIR of `insert_mut` and `try_remove` depends on more of `T` than its layout. For alignment 1 `minimize`'s
  copy shim has no alignment checks (other blocks), and for a `T` that owns memory there is one more cleanup block,
  which names `T`'s drop glue.
- Decision: one bundle and one summary per case: `VecInsert.lean`, `VecRemove.lean` (alignment 2, 4 or 8, nothing to drop), `…1.lean`
  (alignment 1), `…D.lean` (alignment 8, owns memory). The statements are the same up to the bundle's names and the
  alignment; `Option<T>`'s layout is a parameter (the niche or tag at offset 0 by `TagIs`, the payload's offset `fo`).
- Why: the bundles come from real translations, so the kernel's match against a program stays an equality of
  function bodies; one bundle for all cases would need a body with a variable number of blocks.
- Consequences: a user picks the case by `T`. A `T` with an `UnsafeCell` (`RefCell`) matches `VecRemoveD` but not
  `VecInsertD`, whose `&mut T` result type says that `T` is `Freeze`; no VerificationGym translation inserts such a `T`.

## 2026-12-24: `minirust_program_defs` for large programs
- Context: `minirust_program` on a program of 600 functions needs over 8 GB (AV0002: 25.6 GB): the equations of the fields for
  `minirust_unfold`, compiled code, and one kernel evaluation of `check_wf` for the whole program.
- Decision: a second command, `minirust_program_defs name from "f.json"` (`Proof/ProgramDefs.lean`), defines the same constants
  without the equations and the compiled code, and proves `name.check_wf_eq` function by function.
- Why: a program that is only matched against bundles needs nothing else. AV0055's 625 functions take 206 s and 2.9 GB.
- Consequences: a program that is stepped through directly still needs `minirust_program`. Everything is checked by the kernel
  (`addDecl`), so the trusted base is unchanged.

## 2026-12-25: two deliveries to VerificationGym
- Decision (Javier): once the missing library theorems and sample proofs are done, the cleanup and the delivery come first. The proof
  optimisation (A8) and the remaining interpreter and `minimize` features (A5 items 4-7, S1, S2) go into a second delivery.
- Why: all 307 translations already translate and run, so neither changes which problems can be proved.
- Consequences: the proof layer's names and statements that VerificationGym uses should be settled in the cleanup, before the first
  delivery.

## 2026-12-25: The library's folders, names and constants
- Context: the cleanup before the first delivery. `Library/` had about 250 modules in one folder, bounds such as `18446744073709551616`
  were written out in statements, and two misspelt or unbound names had become implicit variables without a message.
- Decision:
  - `Library/` has one folder per topic (`Memory`, `Option`, `Drop`, `Vec`, `Slice`, `Iter`, `Int`, `Str`, `Rc`, `Bundles`). `Library/<Topic>.lean`
    imports a whole topic. The dumps stay in `Library/rust/`. (The entry below makes it the library `MiniRustStd`.)
  - The bounds are notations (`Proof/Constants.lean`: `U64_MOD`, `I64_MAX`, `VEC_BYTES_MAX`, …), not definitions.
  - The three facts about a local's address are one hypothesis, `LocalAddr x size align`, in every statement.
  - `f_summary` is the theorem to use for the function `f`; a variant has a suffix that says what differs.
  - `autoImplicit = false` for the whole Lake project (`lakefile.toml`).
- Why: a notation is the same term as the literal, so `simp`, `omega` and the kernel see no difference and no proof has to unfold it; a
  definition would have needed that in every arithmetic side goal.
- Consequences: a proof written against the old layout needs new imports, the renamed theorems, and one `LocalAddr` where it gave three facts.
  `lake env lean <file>` does not read the options in `lakefile.toml`: a missing binder shows only in `lake build`.

## 2026-12-25: Five libraries, by what a proof needs
- Context: VerificationGym shall compare how much agents solve with the bare minimum and how much with library summaries and other help (Javier).
  The proof layer was one folder in which rules, conveniences and optimisations were mixed, some within one tactic.
- Decision:
  - Five Lake libraries: `MiniRustLean` (interpreter), `MiniRustCore` (logic, symbolic execution), `MiniRustEntry` (arguments and results in memory),
    `MiniRustTools` (optional: `Speed/`, shared tactics and lemmas), `MiniRustStd` (optional: summaries of `std`). Each imports only those before it;
    `scripts/check_imports.py` checks that. `docs/SETUPS.md` has the setups to compare; the bare one includes `MiniRustEntry`, and the optimisations of
    `Speed/` are a setup of their own.
  - An optimisation of a tactic plugs in through `hooks` (`MiniRustCore/Step/Hooks.lean`), a record of what may be replaced, which `Speed.Engine` fills when it
    is imported. The proof text is the same with and without it.
  - A rule of `minirust_call_side_ext` that fits one kind of proof is `scoped` and opened where it is used.
- Why: a module either is in a setup or is not, so what an agent has is decided by files, not by instructions. `macro_rules` were rejected for the
  plug-in: a fast version that fails would silently fall through to the slow one and hide its error.
- Consequences: a proof written against the old layout needs new imports. The examples import `Speed.Engine`, because the build would take days
  without it; `Examples/Triples/Print42.lean` runs without it.

## 2026-12-25: Bundles apart from proofs, one allocation chain
- Context: a bundle (the functions of a program that a summary is about) stood next to its first proof, so using a bundle imported that proof, and a
  change of the proof made every user of the bundle stale. `Vec`'s growth existed twice, for alignment 8 and for the other alignments.
- Decision: every bundle is in `MiniRustStd/Bundles/<Topic>.lean`, which imports no proof. A module imports what it uses, not a topic's index. Growth, allocation
  and deallocation are proved once, for every alignment (`ElemAlign`). Facts about the bytes of integers, pointers and slots are in
  `MiniRustTools/Types/Literals.lean`, small definitions that several topics share in `MiniRustStd/Common.lean`.
- Why: the build graph gets shorter and wider, and a change of one proof rebuilds few modules.
- Consequences: a new `std` function gets its bundle in `Bundles/` and its proof in the topic's folder.

## 2026-12-25: Collecting with growth is one theorem over a row of calls
- Context: `filter(..).collect()` starts with a small buffer that grows on the way. The older `collect` theorems need a capacity that
  suffices from the start.
- Decision: `collectGrow_summary` (`MiniRustStd/Iter/CollectGrow.lean`) takes a `GrowRow`: the calls of `next` and `size_hint` with their results, for any
  iterator of `i64`. Its postcondition `CollectPost` names the elements and leaves the buffer's address, capacity and the freed buffers open.
- Why: the iterator is a hypothesis, so a new adapter (`filter`, `take_while`, …) needs its row only, not another proof of growth.
- Consequences: the elements are limited so that doubling the capacity stays within `isize::MAX` bytes (`16 * n + 32 ≤ VEC_BYTES_MAX`); beyond that the
  real program can end in a capacity overflow.
