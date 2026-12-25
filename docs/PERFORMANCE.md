# Performance

Two things are kept fast: **checking a proof** (symbolic execution of a program's steps) and **running the interpreter** on tests. This
document says how to write proofs that check fast, the rules for a change that makes something faster, what the proof layer and the
interpreter do today, and how to measure. The measurements behind each choice are in [`perf/HISTORY.md`](perf/HISTORY.md) (a log, by
date), the interpreter's run time at scale in [`perf/RUNTIME.md`](perf/RUNTIME.md).

## Writing proofs that check fast

1. **Use summaries.** A call of a proved function is one step (`minirust_call`), whatever its body. The cost of a step grows with the
   machine in the goal and with the hypotheses, and each executed call leaves dead allocations there. So give the program's own
   functions summaries too. `docs/LIBRARY.md` lists those of `std`.
2. **Use the tactics** (`minirust_step`, `minirust_exec` with `minirust_branches`, `minirust_run`), never `simp` with the default set,
   `unfold` or `decide` on a machine. `minirust_run` rather than `repeat' minirust_step`: it does the same steps with a checkpoint (a
   separate theorem) every 24, which keeps a long proof linear.
3. **Never start a problem's proof at `Machine.init`.** Its cost grows faster than the number of functions, and a program that uses `std`
   has hundreds. The entry lemma (`MiniRustCore/Start/Summary.lean`) covers the start for every program.
4. **Split a proof** into theorems: a loop into the part up to its head, one iteration and the exit; a function with several paths into
   one theorem per path; a big proof into modules. Each part is checked alone, and the kernel sees smaller terms.
5. **Write loop invariants as named `def`s**, so that `simp` does not rewrite them, and split on the loop's condition (`by_cases`) before
   the body.
6. **Give missing arithmetic facts as hypotheses**: the `omega` simprocs use them. Drop hypotheses that the proof never uses: they slow
   down every step. A `simp` lemma that is missing belongs in the shared set (`MiniRustCore/Equations/SimpSet.lean`), not in one proof.
7. **Do not turn a large program into a Lean term with its field equations** when it is only matched against bundles:
   `minirust_program_defs` instead of `minirust_program` (`MiniRustTools/Speed/ProgramDefs.lean`).

## Rules for a change

1. **Semantics are preserved, by proof wherever a definition changes.** There is one `interp`, and it keeps the spec's structure. Changes
   of simp sets, lemmas and tactics do not touch it. A faster run-time version of a definition is a second definition with a proved
   equality, registered with `@[csimp]`: compiled code uses it, proofs and the kernel see the original. Never `@[implemented_by]` or
   `@[extern]`, whose equality nobody checks. A different data structure is a refinement, proved equivalent to the old definition, with an
   entry in `docs/DEVIATIONS.md` if the spec's form goes away.
2. **No test regresses.** `scripts/compare_results.py` compares two result files test by test: a test that agreed must still agree, and
   none may become `disagree`, `timeout` or `import-error`. The baseline of `tests/minirust` is `docs/perf/baseline-minirust.json`.
3. **No proof regresses.** Theorem statements stay as they are; only proofs change.
4. **Only general changes.** Nothing is tuned to the measured programs.
5. **Measure before and after**, both at the same time on the same machine: other builds distort times by up to a factor of two. The
   numbers go to `perf/HISTORY.md`, together with what a change *is* (next section).

## Optimisations and proof enablers

An **optimisation** makes a proof faster and does not change what can be proved. A **proof enabler** makes a class of proofs possible
that does not finish, or cannot be stated, without it.

The optimisations are in `MiniRustTools/Speed/`, where a setup can leave them out ([`SETUPS.md`](SETUPS.md) has the measured difference), except those
that are part of a simp set or that shape the term of a step.

| Optimisations | Where |
| --- | --- |
| lazy evaluation: the code after a step's first computation is simplified only once that has a result (`lazyRun'`, `lazyBindK`, `lazyCatchK`) | `MiniRustTools/Speed/Lazy.lean` |
| one lemma for the fixed part of a step, one per storage statement, statement and terminator | `MiniRustTools/Speed/Step.lean` |
| `omega`'s answers remembered across steps | `MiniRustTools/Speed/OmegaMemo.lean` |
| long executions and finished proofs in parts; large programs without field equations | `MiniRustTools/Speed/{Stage,Seal,ProgramDefs}.lean` |
| facts that no later step can use are cleared | `MiniRustTools/Calls/Walk.lean` |
| curated simp set instead of Mathlib's default one (about 4 times faster per step) | `MiniRustCore/Equations/SimpSet.lean` |
| `omega` gets only facts that share variables with the question | `MiniRustCore/Step/Omega.lean` |
| list lookups, updates and lengths by `dsimproc`s | `MiniRustCore/Equations/Literals.lean` |

| Proof enablers | Where |
| --- | --- |
| function summaries, calls by summary | `MiniRustCore/Logic/Call.lean`, `MiniRustCore/Step/Call.lean`; with new heap blocks: `MiniRustTools/Calls/Heap.lean` |
| loop rule, induction on recursion | `MiniRustCore/Logic/Exec.lean`, `Total.lean` |
| checkpoints of `minirust_run` | `MiniRustCore/Step/Run.lean` |
| memory of any size: stores of variable length, lookups past unknown parts | `MiniRustCore/Values/Slice.lean`, `MiniRustCore/Equations/Unfold.lean` (`storeBytes`), `MiniRustTools/Calls/Lookup.lean` |
| decoding a signed integer in one rewrite (a load of an `i64` took over 100 s and exhausted memory in a loop) | `MiniRustCore/Equations/SignedDecode.lean` |
| oracle answers as variables before `omega` sees them (`Machine.init` of 24 functions did not finish) | `MiniRustCore/Step/Omega.lean` (`proveByOmegaShape`) |
| values of a type that is a parameter | `MiniRustTools/Types/{TypedBytes,Tuple,ElemAlign,DecodeFields}.lean` |
| a callee's new heap blocks as the caller's own allocations | `MiniRustTools/Calls/HeapSplit.lean` |
| closures and element functions as hypotheses | `MiniRustTools/Closures/{Closure,RefCall}.lean` |

`Speed/Stage`, `Speed/Seal` and `Speed/ProgramDefs` count as optimisations because nothing depends on them in principle; in practice the largest proofs
exceed the memory of the machine without them.

## The interpreter

A run is linear in the number of steps. Three things make it so, each with a proof that nothing changes: memory is updated in place, the
test oracle finds the next free address in constant time, and a new allocation above all others is known not to overlap them
(`AllocList`, `Mem/Basic.lean`). Integer bounds are checked by comparison instead of a big-number remainder (`@[csimp]`,
`Prelude/Main.lean`). `interp` needs less total time than `minirun` on
every suite of Rust programs (`docs/COVERAGE.md`). What remains is spread over
frame updates, the encoding of integers as bytes, and allocation of Lean objects.

## Measuring

| What | How |
| --- | --- |
| time, goal size, memory and `omega` time of every step | `MINIRUST_PROFILE_FILE=$PWD/build/prof.txt scripts/capped.sh lake env lean -Dweak.minirust.profileSteps=true F.lean`; the file is written as the proof runs, so it survives a run killed by its cap |
| every `omega` call | `-Dweak.minirust.traceOmega=true` |
| lemmas the curated set may lack | `-Dweak.minirust.collectSimp=true` (`simp?` at each step); `-Dweak.minirust.fullSimp=true` runs with the default set |
| the example proofs | `scripts/bench_proofs.py` (`--compare` for two runs) |
| build time and peak memory of a module | `scripts/parallel_build.py` writes them to `perf/build-costs.json`; `scripts/rebuild_impact.py` adds them up for a change |
| the interpreter | the result file of `lake exe minirust-lean test … --out F`; long runs: the programs of `tests/bench/` with `lake exe minirust-lean run` |

## Open

- **Proof time and memory of the VerificationGym sample** (step A8 of `docs/PLAN-VG-SUPPORT.md`, which lists the candidates with their
  measurements). The largest proofs need up to 27 GB.
- **Cost per step on a large machine:** the same rewrites cost more on a larger term. Shorter lists of dead allocations are the lever.
- **Stacks and locals** are association lists, which bounds the interpreter's speed. Another structure is a refinement (rule 1).
