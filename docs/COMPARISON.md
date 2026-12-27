# MiniRust-to-Lean, Anneal and lean-miri compared

All three projects give Rust programs a formal meaning in Lean 4, so that theorems about the programs
can be proved and checked by Lean's kernel. They differ in where that meaning comes from, how much of
Rust it covers, and what a finished theorem says.

The other two projects were read on 23 December 2026; this repository's part is current as of 26 December 2026:

| Project | Version compared |
| --- | --- |
| MiniRust-to-Lean (this repository) | the present one |
| [google/anneal](https://github.com/google/anneal) | `67c96c4`, version 0.2.0-alpha |
| [proofs-rs/lean-miri](https://github.com/proofs-rs/lean-miri) | `70c2a1f` |

Anneal and lean-miri were read, not built or run. What this document says about their proofs and tests
is what their own code and documentation state.

## Summary

- **MiniRust-to-Lean** ports the MiniRust specification to Lean and proves theorems directly about that
  interpreter. Its theorems are the strongest of the three: the program always returns, with the right
  result. It covers less of Rust than lean-miri, its program proofs ignore pointer-aliasing rules, and
  its proofs are expensive to check.
- **Anneal** is a verifier meant for Rust developers. It has its own semantics, designed for proofs, and
  justifies it by proving that it agrees with lean-miri. That link is complete only for simple programs
  without pointers.
- **lean-miri** ports Miri, Rust's undefined-behaviour checker, to Lean. It covers the most of Rust. Its
  finished proofs show the absence of undefined behaviour, so far only for very small functions.

**Recommendation:** keep our design. It fits the VerificationGym benchmark, which asks for complete
correctness against a trusted semantics. Borrow the cross-check, the receipts and the negative tests
from Anneal (see [Ideas to borrow](#ideas-to-borrow)).

## At a glance

| | MiniRust-to-Lean | Anneal | lean-miri |
| --- | --- | --- | --- |
| Purpose | Trusted Rust semantics for a benchmark | Verification tool, mainly for unsafe code | Prove programs free of undefined behaviour as Miri defines it |
| Source of the semantics | The MiniRust specification | Written by the project | Miri and the parts of rustc it uses |
| What enters Lean | A MiniRust program, translated from MIR by `minimize` | MIR, copied into Lean data | MIR, constants and type facts exported from rustc |
| Standard library | Real code, with one proved theorem per function | Mostly rules built into the semantics | Real code |
| A theorem says | Always returns, with a correct result | No undefined behaviour, plus an optional stated property | No undefined behaviour, plus an optional stated property |
| Pointer aliasing in proofs | No | Only in an experimental profile | Yes (Tree Borrows) |
| Lean version | 4.36.0 | 4.35.0 | 4.35.0 |
| Maturity | 20 benchmark problems proved; the library covers what the benchmark's programs call most | Alpha | Under development, experimental interfaces |

## What each project does

### MiniRust-to-Lean

```
Rust ──rustc──▶ MIR ──minimize──▶ MiniRust program (JSON) ──▶ interp ──▶ theorem about the result
```

1. `minimize`, MiniRust's own translator, turns the MIR of the program and of every library function it
   reaches into a MiniRust program. We apply 24 patches that fix bugs and add features.
2. `interp` runs MiniRust programs. It is ported by hand from the specification, file by file.
   The tests run the same definition that the proofs are about.
3. For each standard-library function there is a theorem about what its translated code does. The theorem
   applies to a program only if Lean's kernel confirms that the program contains that same code.
4. A program proof runs the entry function symbolically, uses these theorems at calls, and ends in
   VerificationGym's `Impl.Correct`.

**Relies on**

- rustc producing the right MIR, and `minimize` with our patches translating it correctly;
- the hand port matching the MiniRust specification, and that specification matching Rust;
- the VerificationGym adapter, which places arguments in memory and reads results back;
- Lean's kernel and its three standard axioms.

**Strengths**

- The semantics is small, about 5,600 lines, and can be read next to the specification.
- Theorems include termination and the full functional specification.
- Library behaviour is proved from the real code, not assumed.

**Limits**

- Programs that `minimize` cannot translate are out of reach, for example those using floats or
  thread-locals.
- Program proofs use MiniRust's basic memory model. Tree Borrows is ported and tested, but no program
  proof uses it, so a proved program could still break aliasing rules.
- Running out of address space counts as "no execution", so theorems say nothing about running out of
  memory.
- Proofs are slow and need a lot of memory.
- Program proofs cover one thread.

### Anneal

```
Rust ──rustc──▶ MIR ──capture──▶ MIR as Lean data ──▶ Anneal's semantics ──▶ theorem + receipt
                                                            │
                                                            └─ proved to agree with lean-miri (scalars)
```

1. A capture tool copies MIR into Lean with as little interpretation as possible, and refuses what it
   does not support.
2. Anneal's own semantics gives that MIR a meaning. It is written so that symbolic execution and program
   logics work well on it.
3. The user writes specifications and proofs. Lean checks the proof in a sandbox, and Anneal issues a
   receipt with the scope, settings and assumptions of the result.
4. Separate theorems, checked in Anneal's CI, connect the semantics to a reference model.

The semantics comes in profiles:

| Profile | Covers | Link to a reference model |
| --- | --- | --- |
| v1 | Integers, booleans, characters, simple enums; no pointers | Proved to agree with lean-miri; also linked to MiniRust |
| v2 (experimental) | Adds references, raw pointers, slices, structs, enums, `Vec`, `Box` | Proved only for selected programs |
| v3 (experimental) | Adds Tree Borrows | None yet |

**Relies on**

- rustc and the capture tool;
- its own semantics, including the built-in rules for 161 `core` and `alloc` operations;
- lean-miri being right, where the agreement theorems are used as evidence;
- its audit code, sandbox and receipt generation, and Lean's kernel.

**Strengths**

- The semantics can change to make proofs easier while the agreement theorems guard against mistakes.
- The trust story is explicit: every result lists its assumptions, and the project attacks its own checks
  with deliberately wrong programs.
- It is built as a tool, with a command line, sandboxing and specifications written by the user.

**Limits**

- The guarantee is strongest where the language is smallest. Outside profile v1, Anneal's own semantics
  has to be trusted.
- The `trusted/` folder is large: about 69,000 lines of Lean and 209,000 of Rust, tests included.
- The documented verifier assumes a single thread and allocation that never fails.
- Termination has to be stated and proved separately; the default theorem allows endless loops.

### lean-miri

```
Rust ──rustc──▶ MIR + type facts (JSON) ──▶ port of Miri ──▶ generated condition ──▶ theorem
```

1. An exporter writes the MIR of all reachable functions, evaluated constants and type information.
2. A Lean port of Miri runs it. It computes layouts, calling conventions and trait lookups itself.
3. For proofs, a generator produces the exact condition under which a function is free of undefined
   behaviour. The user proves that condition.

**Relies on**

- rustc and the exporter, including the type facts it writes;
- the port matching Miri, which is checked by tests and not by proof;
- Miri being right about Rust;
- Lean's kernel.

**Strengths**

- The widest coverage: threads, data races, weak memory, Tree Borrows, many system calls.
- Every rule can be compared with a tool that Rust developers already use.
- Aliasing is part of the proofs from the start.

**Limits**

- The port is large, about 142,000 lines in the main library, and follows a moving target.
- Machine states are detailed, so even small proofs are long. The empty function takes about 270 proof
  modules.
- A theorem assumes a list of facts about the state before the call. The project says it has not proved
  that every valid Rust caller meets them.
- Termination is not covered: an endless loop satisfies the condition. A property of the result can be
  stated, but the examples only prove safety.

## The same call in all three

What happens when a program calls `Vec::push`:

- **MiniRust-to-Lean:** `minimize` translates the real code of `push`, including growth and allocation.
  We proved once what that code does. The program proof uses that theorem after the kernel has matched
  the code. A different element type can give different code, which then needs another theorem.
- **Anneal:** `push` is one built-in operation with its own rule. The rule is trusted, and there is no
  library code to prove.
- **lean-miri:** the real code of `push` runs step by step, as in Miri. A proof has to go through that
  code or first prove a summary of it.

This is the central trade-off. Built-in rules make proofs much cheaper and add to what must be trusted.
Proved library theorems cost work for every function and add nothing.

## Comparison by topic

### What a finished theorem guarantees

| | MiniRust-to-Lean | Anneal | lean-miri |
| --- | --- | --- | --- |
| No undefined behaviour | Yes, without aliasing rules | Yes, within the chosen profile | Yes, including aliasing rules |
| Correct result | Yes | If stated as a property | If stated as a property |
| Terminates | Yes | If stated as a property | No |
| No panic | Yes | Yes by default; can be allowed when panics abort | Not required for safety |
| All allocation addresses | Yes | Not modelled: a pointer is an allocation number and an offset | All permitted choices of the interpreter |
| Integer overflow | Panics, as in a debug build | Wraps by default; checked on request | Follows the exported build setting |

### Evidence that the semantics is right

| | MiniRust-to-Lean | Anneal | lean-miri |
| --- | --- | --- | --- |
| Main evidence | Follows the specification closely, and agrees with MiniRust's own interpreter `minirun` | Agreement theorems with lean-miri and part of MiniRust | Follows Miri's code, and is compared with Miri |
| Tests | 6,076 of 6,217 translated tests agree with `minirun`; 0 disagree | Real and generated programs against rustc and Miri | Component checks and Miri's own tests; the full run of those still fails in part |
| Weak point | A mistake in the specification or in `minimize` | Rules outside profile v1 | Rare cases that no test reaches |

Of our remaining 141 tests, most (127) have no `minirun` result to compare with. The others depend on random
choices, stop at a step limit or are skipped. The figures are from [COVERAGE.md](COVERAGE.md).

`minimize` translates 56% of the Miri tests we give it, 67% of the rustc UI tests, 84% of the rustc MIR
tests and 76% of the standard-library tests. That share measures how much of Rust our approach reaches.

### What has been proved so far

| Project | Programs |
| --- | --- |
| MiniRust-to-Lean | 20 VerificationGym problems ([`vg-tests/`](../vg-tests/README.md)): integer arithmetic, loops over slices and `Vec`s, Bellman-Ford, search trees, a splay tree, a rope, insertion into and deletion from doubly linked lists |
| Anneal | Byte-order code from Starnix, `split_at` from zerocopy, and test programs for each feature |
| lean-miri | An empty function, `1 + 1`, and separate cases of a function that copies a slice prefix, each with conditions on the starting state |

### Cost

- **Ours:** checking one program proof takes from a minute to four hours, in one case 12 hours, and up to 27 GB of memory. Running
  tests is fast: the interpreter needs less total time than `minirun` on all five Rust test suites.
- **Anneal:** we found no comparable figures. Its design aims at cheap proofs, but it carries more than
  500,000 lines of proof libraries.
- **lean-miri:** running an empty `main`, with the standard library's startup, takes about 5 seconds. We
  found no overall figure for checking its proofs.

These numbers measure different things and should not be ranked against each other.

## Trade-offs

| Choice | Gain | Price |
| --- | --- | --- |
| Port a specification (ours) | Small, readable semantics with an independent authority | Limited to what the specification covers |
| Port an implementation (lean-miri) | Wide coverage and a widely used reference tool | Large code, and Miri's design decisions become the definition |
| Write a new semantics (Anneal) | Shaped for proofs | Needs a second model and agreement theorems to be believable |
| Translate MIR to a smaller language (ours) | Simpler semantics | The translator must be trusted, and it rejects some programs |
| Copy MIR directly (Anneal, lean-miri) | A simpler step to trust | The semantics must handle all of MIR's detail |
| Prove library functions (ours) | Nothing extra to trust | Work for every function, sometimes for every kind of element type |
| Build library rules in (Anneal) | Short proofs | Each rule can be wrong |
| Demand total correctness (ours) | The strongest statement | Every loop and recursion needs a termination argument |
| Leave termination out (lean-miri, and Anneal by default) | Smaller goals | An endless loop passes |

Anneal's design document argues against proving directly about a reference model: it says that lean-miri
and MiniRust are built as interpreters or reference documents, not as targets for proofs. Our finished
proofs show that it works for real heap programs once there is a layer of theorems on top. Their concern
about cost is justified, as our proof times show.

## When each one fits

- **MiniRust-to-Lean:** complete correctness of sequential programs, with a small semantics that people
  can review.
- **Anneal:** developers who want to check unsafe library code as part of their work, once its wider
  profiles are backed by agreement theorems.
- **lean-miri:** questions about undefined behaviour, aliasing or concurrency in code close to real Rust.

## Ideas to borrow

In order of value for the effort:

1. **Compare our port with Anneal's.** Anneal has its own Lean version of part of MiniRust, written
   from a different MiniRust commit. Running both on the same simple programs, or proving that they
   agree, could reveal porting mistakes in either.
2. **A receipt per proof.** A small file with the hashes of the program, adapter and interpreter, the
   axioms used, and the time. It would show at once if a check used an outdated build.
3. **Wrong programs that must fail.** Change a proved program slightly and confirm that its proof breaks.
   This tests that the specifications really constrain the result.
4. **A second kernel.** Anneal can recheck finished proofs with independent Lean kernels. This suits a
   final check before delivery.
5. **Aliasing in program proofs.** lean-miri has proof rules for Tree Borrows. They would have to be
   adapted to MiniRust's version. This is the largest item, and only needed if the benchmark should
   exclude aliasing errors.

## Sources

- **Ours:** [DEVIATIONS.md](DEVIATIONS.md), [COVERAGE.md](COVERAGE.md),
  [`patches/minimize/README.md`](../patches/minimize/README.md) and [`vg-tests/README.md`](../vg-tests/README.md).
- **Anneal:** `README.md`, `docs/alpha.md`, `docs/trust-model.md`, `docs/mir-correspondence-strategy.md`,
  `docs/semantics/PROFILE_CARD.md`, and the Lean sources of the main theorems. Its overview pages lag
  behind its code, which gains features almost daily.
- **lean-miri:** `README.md`, `STATUS.md`, `exporter/README.md`, and the `examples/` folder.

Line counts include comments and blank lines.
