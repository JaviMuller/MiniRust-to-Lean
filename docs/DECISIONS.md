# Design decisions

The decisions in force, by topic, each with its reason. The date is when it was taken; comments in the code cite an entry by
its date. A decision that is replaced leaves this file (`git log` keeps it). A new entry goes under its topic: what was
decided, why, and the alternative that was rejected if someone could want to try it again.

- [Goal and method](#goal-and-method)
- [The interpreter](#the-interpreter)
- [`minimize`](#minimize)
- [Tests](#tests)
- [The program logic](#the-program-logic)
- [Symbolic execution](#symbolic-execution)
- [Library summaries](#library-summaries)
- [VerificationGym](#verificationgym)
- [Organisation of the repository](#organisation-of-the-repository)

## Goal and method

**An executable interpreter, and theorems about it.** The interpreter is the trusted Rust semantics of the VerificationGym
benchmark: a Rust program is correct if a theorem says so about what `interp` does with it. The program goes from Rust to MIR
(rustc), to MiniRust (`minimize`), to a Lean term (the importer).

**A port by hand, file by file.** The Lean modules mirror the files of MiniRust's specification, with its names, and each
definition cites its item. Why: the port is trusted, so a person must be able to read it next to the specification.
MiniRust's own transpiler targets Rust, and one for Lean would be trusted code as well.

**One `interp`.** The tests run the definition that the proofs are about. A second, faster or simpler version would need its
own argument that both agree.

**Trusted base.** No `sorry`, `partial def`, `native_decide` or `@[implemented_by]` in anything that `interp` or a theorem
depends on, and only the axioms `propext`, `Quot.sound` and `Classical.choice`. `scripts/check_trusted.sh` checks it. The
executable core uses only data structures of Lean's core and `Std`; Mathlib is for proofs, imported module by module.

**`minirun` is the main oracle.** It runs the same specification, so any difference is a bug on one of the two sides. Two
numbers are kept apart: *translation coverage*, the share of a suite that `minimize` accepts, which measures MiniRust; and
*agreement*, the share of the translated programs on which `interp` gives `minirun`'s result, which measures this project.

**Versions are pinned** (`PINS.toml`): Lean, Mathlib, MiniRust, the nightly and the test suites' commit, which is the
nightly's own.

## The interpreter

**Monad, outcomes, oracle and fuel** (2026-11-28). `MachineM` is `ReaderT Oracle (ExceptT Outcome (StateM Machine))`: the
state is under the exceptions, so the last machine is there whatever the outcome. `Outcome` has the specification's
`TerminationInfo` unchanged, and three outcomes of our own: `outOfFuel`, `noBehavior` (the oracle gave an answer the
specification does not allow) and `specPanic` (the specification itself panics). UB and abort are never merged. The oracle
answers the n-th choice, and its answer is checked, not repaired. So a theorem over all oracles covers exactly the executions
the specification allows, and every choice stays visible.

**The importer and the test runner may use `partial def`** (2026-11-28). Theorems are about the `Program` term that the
importer builds, not about the importer. It is tested, not proved; fuel would only add noise.

**Memory models behind a class, as in the specification** (2026-12-03, Javier). `class Memory` is MiniRust's trait; `interp`
takes the model as a parameter. The alternative, one memory with a switch, was smaller but departed from the specification's
structure.

**The test oracle: spread addresses, threads in turn** (2026-12-02, 2026-12-03). Theorems hold for every oracle; the tests
run one. It places each allocation at a pseudo-random multiple of its alignment, because Miri's tests expect some addresses
to be misaligned for a larger type and others not: neither always-aligned nor never-aligned addresses pass both kinds. It
schedules threads round-robin, because a thread that waits in a loop would otherwise starve the others.

**`int2ptr`: the angelic choice is a predicate over `interp`** (2026-12-04, Javier). A cast from integer to pointer guesses a
provenance, and in the specification the guess is *angelic*: one that avoids UB is taken if it exists. `interp` only follows
a second stream of the oracle (`predict`). `AngelicRun` and `AngelicPartialCorrect` (`MiniRustCore/Logic/Angelic.lean`) say
what the choice means, and a theorem for all oracles implies its angelic form. Rejected: treating it as an ordinary choice,
which is stronger than the specification, and a heuristic inside `interp`, which is not the specification's choice when
several guesses are possible. `minirun` cannot run these programs, so the tests search for a run without UB and compare it
with the suite's expectation.

**Well-formedness is checked once per program** (2026-12-02). `check_wf` is ported in full with structural recursion, so that
it reduces. Importing a program proves `check_wf = .ok ()` for it, also when a constant of the program is a variable. Why: a
proof would otherwise evaluate the check over the whole program in its first step.

**Run time: only proved replacements** (2026-12-02). Memory is updated in place because an operation owns it while it runs.
The list of allocations caches its highest address, with a proof that the cache is right. Compiled versions of a definition
are registered with `@[csimp]`, which requires a proof of equality.

## `minimize`

**A patched copy** (2026-12-05, Javier). `patches/minimize/` holds our changes, applied in order to a copy under `build/`;
`upstream/minirust` stays byte-exact, and manifests record the patches. Why: waiting for upstream to merge would leave valid
programs with wrong verdicts.

**The specification does not change.** A missing feature is translated to MiniRust code made of existing operations, so
nothing is added to what is trusted in Lean, and `minirun` stays an independent check. It is also the direction that
MiniRust's maintainer gave (upstream issues #202 and #12).

**UB as in Miri.** The conditions under which a translated intrinsic is UB are those of Miri, checked with `Assume`. An
intrinsic whose fallback body rustc marks as its specification is translated by calling that body, which is Miri's rule too
(2026-12-06). The few places that check less are in `patches/minimize/README.md`.

**Only bugs go upstream**, each after reproducing it on upstream's `master`, with one issue, one fix and one regression test.
Javier posts them. `docs/UPSTREAM-BUGS.md` is the log.

**Which features to add** (Javier). One that VerificationGym needs, or that unblocks many tests of the suites.
`docs/PROGRESS.md` lists the next ones and those that are not planned.

**The features translated so far, and how:**

- Slice patterns are pointer arithmetic (2026-12-06): `Subslice` is the dereference of an in-bounds offset, `ConstantIndex`
  an `Index`.
- A struct with an unsized last field is MiniRust's tuple with an unsized tail (2026-12-06). Layout and metadata come from
  rustc's own functions, the ones Miri uses.
- Untyped copies move bytes as one-byte unions, which keeps uninitialised bytes and provenance (2026-12-05).
- A SIMD vector is a tuple with the array of its lanes; the intrinsics work lane by lane.

**The output is deterministic** (2026-12-08). The same program gives the same JSON, byte by byte, and a function of `std` has
the same body in every program, up to the names it refers to. Why: a summary is proved about one body and has to apply to
every program that contains it.

## Tests

**One manifest schema, one runner** (2026-12-02). An exporter per suite writes the format of `tests/README.md`; what is
particular to a suite is in optional fields. Why: one report for all suites.

**One process per test, the reference stored with it** (2026-12-01). A Lean computation cannot be interrupted from inside, so
the runner starts one process per test and kills it at its time limit. `minirun`'s result and time are in the manifest.

**`minirun` runs ten times; any of its results counts** (2026-12-02). It picks addresses and schedules at random, so one run
is one sample. Tests whose result depends on such a choice too rarely, or that check many runs by design, are marked
`nondeterministic`.

**Miri: outcome and output** (2026-12-02). Miri words UB differently, so the message is compared with `minirun` only. Flags
without a counterpart in MiniRust are dropped and recorded. Where MiniRust and Miri differ, `mismatch_class` says why
(another aliasing model, a dropped flag, a bug of `minimize`, …).

**rustc UI: the native binary is the expectation** (2026-12-02, Javier). Outcome and output are compared, never panic
messages, which belong to the implementation. A test is skipped, with the reason in its manifest entry, if it needs what
MiniRust does not model (processes, files, FFI, the clock, …) or prints addresses.

**rustc MIR tests run as programs** (2026-12-02). Only flags that change what the program does are kept. `minimize` keeps its
own settings for MIR (Miri's): an optimised MIR could hide UB.

**`core` and `alloc`: one program per `#[test]`** (2026-12-03, Javier). `minimize` rejects a program for the first function
it cannot translate, so one program per crate would not translate at all. The tests are listed by rustc itself, so those that
macros generate are included.

**A feature census that does not depend on `minimize`** (2026-12-04, Javier). `tools/mir-census` walks the MIR a test
reaches, `std` included, and `docs/features.toml` says which features are supported and which patch provides them. Why:
`minimize` reports only the first problem of a program, and a second, independent verdict finds bugs in both tools.

**Every construct has its equation, checked by a script** (2026-12-04). `scripts/check_constructs.sh` puts each constructor
of the language and each memory operation into its evaluation function and checks that the simp set of symbolic execution
reduces it. A list of named lemmas would not show that the tactics use them.

## The program logic

**A step logic, proved sound for `interp`** (2026-11-29, 2026-12-04, Javier). `Leads o I Q m`: every run from `m` satisfies
`Q` if it ends before it reaches a machine in `I`. `Reaches` also says that it gets there. Loops, recursion and calls are
theorems about these (`MiniRustCore/Logic/`), so a proof never mentions fuel. `Std.WP` has an instance for `MachineM` with an
adequacy theorem (`Logic/WP.lean`), for a step stated as a triple (Lean deprecated its predecessor, `Std.Do`).

**`vcgen` is not used** (2026-12-01, 2026-12-04, Javier). It does the monadic part of a step and stops at the program's data,
which only rewriting evaluates. Driving it would need a specification per evaluation function, for a slower result.

**Total correctness** (2026-12-05, Javier). For every oracle there is a fuel from which on the run ends as the postcondition
says. A run whose oracle gives an answer that the specification does not allow is vacuous. Loops need a variant, recursion an
induction on the argument.

**`Reaches` has a floor** (2026-12-13, Javier). A run counts only while the stack is at least as deep as where the summary
started. Why: `Entry.call` reads the result as soon as the function has returned, so a summary must not go past that point
and come back.

**No frame theorem** (2026-12-03). A summary is proved with everything of the caller as variables: its allocations, its
frames, the number of choices so far. A step that looked at them would get stuck, so the proof itself shows that the callee
leaves them alone.

**Loop invariants are named definitions** (2026-11-30), so that `simp` does not rewrite inside them, and the loop's condition
is split before its body is executed.

## Symbolic execution

**The program stays folded** (2026-11-28). Each function and block is a constant with its equations; the machine in a goal
names them. The first example took 4 s per step instead of 110 s.

**Rewriting is lazy** (2026-11-29, 2026-12-02). What a computation does after its first step is not simplified before that
step has a result. Otherwise `simp` unfolds the interpreter in branches the program never takes.

**Oracle answers become variables** with their conditions as hypotheses (2026-11-29). Every later address mentions the
earlier ones, so the terms would grow exponentially.

**Arithmetic by `omega` inside `simp`** (2026-11-30). Procedures decide comparisons and simplify remainders and byte
recompositions from the arithmetic facts in the context. The proofs stay checked by the kernel.

**A curated simp set** (2026-12-01), not the default one, which is about four times slower per step. A lemma that is missing
goes into the set, never into one proof.

**A step splits only when it is stuck** on a condition over symbolic data (2026-12-02). Data that nothing branches on stays
symbolic, and each case continues on concrete control flow.

**Checkpoints** (2026-12-03). `minirust_run` states every 24th goal as a theorem of its own. One proof term nested under the
variables of every step makes the kernel's check grow faster than the run.

**`bindK_ok` and `bindK_error` are not `rfl` lemmas** (2026-12-12). As definitional steps they leave no trace in the proof,
and the kernel then unfolds the wrong side and runs out of stack.

**One tactic for the side conditions of a call** (2026-12-12). `minirust_call_side` serves every call tactic; a module adds
rules for its own predicates through `minirust_call_side_ext`. A rule that fits one kind of proof is `scoped`.

**Type the variables in a statement:** `∃ (k : Nat) (a : Int), …` (2026-12-13). Without a type, `a` can become an `Address`,
whose facts `omega` does not read.

**Integer ranges by the name of the Rust type** (2026-12-05, Javier): `(ha : I32 a)`, with VerificationGym's names, so that
statements read the same in both projects. Other bounds have notations (`U64_MOD`, `VEC_BYTES_MAX`,
`MiniRustCore/Values/Constants.lean`), not definitions: a notation is the number itself for `simp`, `omega` and the kernel.

## Library summaries

**A summary holds in every program** (2026-12-08). A *bundle* is a function of `std` with all it calls, over a structure of
the names they refer to. A summary assumes that the program contains those bodies under some names; for a given program the
kernel checks that by comparing bodies. Why: every VerificationGym problem is a program with its own copy of the library, and
the summary is proved once. Nor does it depend on the order of calls.

**Bundles are apart from proofs** (2026-12-25), in `MiniRustStd/Bundles/`, which imports none. Using a bundle does not wait
for its proof, and changing a proof makes few modules stale.

**One summary per function, composed** (2026-12-11). Executing `Box::new` whole took 30 minutes and then ran out of memory;
the chain of its callees' summaries takes a few minutes in total.

**Layouts are combinators** (2026-12-11, 2026-12-13). `Rep` (`MiniRustEntry/Layout/Basic.lean`) says which bytes represent a
value; there is one combinator per type constructor, with one frame lemma each. Structures of `Rc` nodes take the list of
nodes explicitly, because two handles can share nodes, which a tree of owned children cannot express.

**Element types are parameters** (2026-12-18 to 2026-12-20). A `Vec` element or a `Box` payload is a type with a size and an
alignment, moved as bytes with `TypedAt` (the bytes decode to the value and back). Why: one proof per method instead of one
per method and type. Limits: alignments up to 8, which is all that the problems have, and code that `std` specialises by type
(`Copy` or not, alignment 1) has a bundle per case, because the kernel compares bodies.

**Drop is a relation between memories** (2026-12-19, 2026-12-22). `DropsTo` for each function of the drop glue, `DropsV` for
a value of any layout: the glue frees exactly what the value owns. The drop of a structure is a recursion on the value that
executes nothing. A node with more than three fields that need a drop needs one more lemma of the same kind.

**Drop of `Rc` structures by counting** (2026-12-20). The induction follows the handles that the drop runs through
(`RcDrop`), and the condition is arithmetic on the counts. An induction over the layout would need a proof per shape, and
halfway through a drop the memory has no layout.

**Slices and iterators** (2026-12-22). A slice argument is a `SliceRef`: an address inside any allocation, or the dangling
pointer of an empty slice. `next` has one theorem per outcome, so the caller gets a concrete result without a case split.

**What depends on the element's own code is a hypothesis** (2026-12-22, 2026-12-25). `RefCallTo` for `clone` and `is_zero`,
`ClosureTo` for closures, `GrowRow` for the iterator that `collect` consumes. A new type or adapter proves its row only.

**Names** (2026-12-25). `f_summary` is the theorem to use for `f`; a suffix says what differs in a variant. `docs/LIBRARY.md`
lists them.

## VerificationGym

**The adapter places the arguments itself** (2026-12-13, Javier). `Entry.call` writes them to memory with the specification's
own operations, calls the function with the specification's `eval_call`, and stops when it returns. Rejected: running
generated Rust code that builds the arguments, which every proof would have to execute, and computing rustc's layouts in
Lean, since field order and niches are rustc's choices. `minimize` writes the types of the entry function with their layouts
instead (patch 20).

**`Rc` nodes as `std` lays them out** (2026-12-13, Javier), with the counts Rust would have.

**Statements are about every memory that holds the input** (2026-12-08). A theorem about a driver that builds the input would
hold only for the memories which that driver makes.

**The proofs of problems stay here** (Javier). VerificationGym is a benchmark, so it holds none; `vg-tests/` has them as
tests of the proof layer.

**Two deliveries** (2026-12-25, Javier). First the code, the library and the test suites; then faster proofs and more
features. All translations of the benchmark already translate and run, so the second changes no problem.

## Organisation of the repository

**Lean sources in `src/`** (2026-11-28, José). The Lake files stay at the root, so `lake build` works there.

**Five libraries, by what a proof needs** (2026-12-25, Javier). `MiniRustLean`, `MiniRustCore` and `MiniRustEntry` are
essential; `MiniRustTools` and `MiniRustStd` only help. Each imports only those before it (`scripts/check_imports.py`). Why:
VerificationGym shall compare how much an agent proves with the minimum and with the help, and files decide that better than
instructions. An optimisation of a tactic plugs in through a record of functions (`MiniRustCore/Step/Hooks.lean`), so the
text of a proof is the same with and without it. Rejected for that: `macro_rules`, where a fast version that fails would
silently fall back to the slow one.

**`minirust_program_defs` for large programs** (2026-12-24). A program that is only matched against bundles needs neither the
equations of its fields nor compiled code: 600 functions take 3 GB instead of over 8.

**`autoImplicit` is off** (2026-12-25), after two misspelt names had silently become variables. `lake env lean` does not read
that option; `lake build` does.

**Changes of shared modules go in batches** (2026-12-14, 2026-12-23, Javier). A full rebuild takes hours, so
`scripts/rebuild_impact.py` measures a change, and those that make much stale are rebuilt together. The test suites run again
only when the interpreter, the runner, a suite or the build setup changed: the proof layer cannot change a result.
