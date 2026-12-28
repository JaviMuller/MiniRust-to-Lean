# Performance

Two things are kept fast: **checking a proof** (symbolic execution of a program's steps) and **running the interpreter** on tests. This
document says how to write proofs that check fast, the rules for a change that makes something faster, what the proof layer and the
interpreter do today and what did not help, and how to measure and to build everything quickly.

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
   `minirust_program_defs` instead of `minirust_program` (`MiniRustTools/Speed/ProgramDefs.lean`). The import is often the peak of the whole proof: SB-0023's went
   from 17.7 to 2.9 GB, HS-0070's proof from 20.0 to 12.5 GB. `impl` is then noncomputable, so `#eval` cannot run it.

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
   numbers go into the commit message, the change into the lists of the next section, and a failed attempt into "Tried without gain".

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
| every execution in theorems of 24 steps, each checked on its own | `MiniRustTools/Speed/Segment.lean` |
| facts about dead locals are cleared after every step | `MiniRustTools/Speed/Tidy.lean` |
| `omega` and `assumption` try the hypotheses close to the goal first; `obtain` on a long pattern as one term | `MiniRustTools/Speed/{OmegaNear,Assumption,Obtain}.lean` |
| list cells at an index `variable + literal` in one step | `MiniRustTools/Speed/ListIndex.lean` |
| long executions and finished proofs in parts; large programs without field equations | `MiniRustTools/Speed/{Stage,Seal,ProgramDefs}.lean` |
| curated simp set instead of Mathlib's default one (about 4 times faster per step) | `MiniRustCore/Equations/SimpSet.lean` |
| `omega` gets only facts that share variables with the question | `MiniRustCore/Step/Omega.lean` |
| list lookups, updates, lengths and `++` by `dsimproc`s, also when only the front of the list is written out | `MiniRustCore/Equations/Literals.lean` |
| the interpreter and the `simproc`s of a step are native code | `lakefile.toml` (`MiniRustNative`, `precompileModules`) |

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

## What a step costs

- **The machine in the goal.** Every local of every executed call adds an allocation that the specification never removes. In a run of 324 steps, a
  step took 0.9 s with 20 to 39 allocations and 2.1 s with 120 to 139, with the same lemmas firing. Summaries keep the callee's allocations out.
- **Lazy evaluation** is the largest single gain (minutes against seconds per proof, [`SETUPS.md`](SETUPS.md)), then the curated simp set: 16.1 s to
  3.9 s for one step.
- **`omega` with many address facts** in the context takes over a second per question. One load of an `i64` asked about every byte: 110 s, now 0.6 s with the
  decode in one rewrite.
- **The kernel** checks one proof term nested under the variables of every step. Checkpoints made the longest example 2,038 s to 1,354 s.
- **`Machine.init`** grows faster than the number of functions in the program.

### Tried without gain

Measured, each with both versions at the same time; no need to try them again in this form:

| Attempt | Result |
| --- | --- |
| comparison hypotheses as rewrite rules; `decide := true`; lazy binds of `Except` | no effect |
| clearing the facts that allocations do not overlap | about 5%, and the next allocation needs them |
| the data of dead allocations as variables at each checkpoint | no effect: the goal shares those terms already |
| an index of the hypotheses by the memory cell they speak about | 5 to 18% slower |
| `vcgen` as the executor | stops at the program's data; it would need a specification for every evaluation function |
| a congruence lemma for `MachineM.run'` instead of the `lazyRun'` procedure | as fast, but it also stops `simp` inside the proofs of the step lemmas |

## The interpreter

A run is linear in the number of steps. Three things make it so, each with a proof that nothing changes: memory is updated in place, the
test oracle finds the next free address in constant time, and a new allocation above all others is known not to overlap them
(`AllocList`, `Mem/Basic.lean`). Integer bounds are checked by comparison instead of a big-number remainder (`@[csimp]`,
`Prelude/Main.lean`). `interp` needs less total time than `minirun` on
every suite of Rust programs (`docs/COVERAGE.md`). What remains is spread over
frame updates, the encoding of integers as bytes, and allocation of Lean objects.

The programs of `tests/bench/`, import and run (`minirun`'s time grows with the square of the length of the run):

| Program | `interp` | `minirun` |
| --- | --- | --- |
| `loop_1e6`: a loop of 10^6 iterations | 72 s | over 600 s |
| `fib_iter_1e5`: 10^5 Fibonacci iterations | 8.2 s | over 600 s |
| `alloc_1e4`: 10^4 allocations and deallocations | 0.78 s | 165 s |
| `recursion_1e4`: recursion 10^4 deep | 0.58 s | over 600 s |
| `array_1e4`: 10^4 updates of an array of 1,024 elements | 0.84 s | 65 s |

## Measuring

| What | How |
| --- | --- |
| time, goal size, memory and `omega` time of every step | `MINIRUST_PROFILE_FILE=$PWD/build/prof.txt scripts/capped.sh lake env lean -Dweak.minirust.profileSteps=true F.lean`; the file is written as the proof runs, so it survives a run killed by its cap |
| every `omega` call | `-Dweak.minirust.traceOmega=true` |
| lemmas the curated set may lack | `-Dweak.minirust.collectSimp=true` (`simp?` at each step); `-Dweak.minirust.fullSimp=true` runs with the default set |
| the example proofs | `scripts/bench_proofs.py` (`--compare` for two runs) |
| build time and peak memory of a module | `scripts/parallel_build.py` writes them to `perf/build-costs.json`; `scripts/rebuild_impact.py` adds them up for a change |
| the interpreter | the result file of `lake exe minirust-lean test … --out F`; long runs: the programs of `tests/bench/` with `lake exe minirust-lean run` |

`perf` works under WSL with the binary of the installed version (`/usr/lib/linux-tools-<version>/perf record --call-graph dwarf`).

## Proving against statements

The longest chain of imports in the library takes about four hours to prove, and no number of machines makes that shorter in an ordinary build. After a
change that makes everything stale, a rebuild in three steps does not wait for the chain:

1. **Statements:** build all modules with `debug.proofAsSorry = true` in the `leanOptions` of `lakefile.toml`, in a scratch worktree whose `lakefile.toml`
   is never merged. That checks definitions, tactics and statements and leaves every proof out (about 15 minutes).
2. **Proofs:** check every module once more with its proofs, all at the same time and in any order, each against the files of step 1 (`lake env lean <file>`
   does not read that option). A result counts if none of its own constants mentions `sorryAx` or is an axiom, and if it has exactly the
   constants, types and definitions that step 1 promised (`Lean.readModuleData`). The axiom lists that Lean stores in a file do not help here: they repeat
   what the imports had.
3. **Assembly:** an ordinary `lake build` in which a stand-in for `lean` hands over the results of step 2, then `scripts/check_trusted.sh`, which follows
   every proof from the interpreter and the theorems down to the axioms. It also imports everything together, which finds two modules that
   declare the same theorem; step 2 cannot see those.

481 of 495 modules were done 45 minutes after the start of step 2, on ten machines with up to 104 proofs at a time. A proof that breaks is redone alone, and
correcting it makes no other module stale. The least time is that of the longest modules, the string searches `SimdContainsThree` and `SimdContainsFour`: two
and a half hours each. Step 1 alone also shows quickly what a change of a shared module breaks in statements.

## Open

- **Proof time and memory of whole problems.** The largest proofs of [`vg-tests/`](../vg-tests/README.md) take two to three hours of compute, and one module needs up
  to 15 GB. `docs/PROGRESS.md`, "Second delivery", has the candidates that are left.
- **Cost per step on a large machine:** the same rewrites cost more on a larger term. Shorter lists of dead allocations are the lever.
- **Stacks and locals** are association lists, which bounds the interpreter's speed. Another structure is a refinement (rule 1).
