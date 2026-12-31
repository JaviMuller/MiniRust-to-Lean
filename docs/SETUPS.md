# What a proof needs and what only helps

The Lean code is five libraries. Each may import only those above it in this table (`scripts/check_imports.py` checks it), so what an agent
gets to use is decided by which libraries it is given.

| Library | Contents | |
| --- | --- | --- |
| [`MiniRustLean`](../src/MiniRustLean/README.md) | the interpreter and the importer | **essential** (and the only trusted one) |
| [`MiniRustCore`](../src/MiniRustCore/README.md) | the program logic and step-by-step symbolic execution | **essential** |
| [`MiniRustEntry`](../src/MiniRustEntry/README.md) | how arguments and results lie in memory; VerificationGym's statements use it | **essential** |
| [`MiniRustTools`](../src/MiniRustTools/README.md) | faster execution (`Speed/`), and shared tactics and lemmas for programs with many calls | optional |
| [`MiniRustStd`](../src/MiniRustStd/README.md) | proved summaries of `std` | optional |

Where the line is: a definition or rule is essential if a problem cannot be stated, or a class of programs cannot be proved in any
reasonable way, without it. It is optional if an agent could write it itself for the one proof at hand, or step through the code instead.

## The setups to compare

| Setup | Imports | What the agent has to do itself |
| --- | --- | --- |
| **bare** | `MiniRustCore`, `MiniRustEntry` | everything beyond single steps, calls, loops and recursion: step through `std` or summarise it, follow memory through many calls |
| **bare + speed** | also `MiniRustTools.Speed.Engine` | the same work, with the same tactics; each step is faster |
| **+ tools** | also `MiniRustTools` | summaries of the `std` functions that the program calls |
| **+ std** | also `MiniRustStd` | the program's own functions |

`Speed.Engine` changes how fast `minirust_step` runs, not what it proves: the same proof text works with and without it, unless it uses a fact without a name about a
dead local, which the engine clears after each step. The other modules of `Speed/` add tactics and commands for large proofs (`stage`, `minirust_split`, `minirust_sealed`, `minirust_hide`, `minirust_program_defs`). They too only
save time and memory, but a proof that exceeds the memory of the machine without them is out of reach in practice.

The setup without the speed modules is measured separately because its cost is large. The same proof files of `src/Examples/Triples/`, one at a
time, 2026-12-25 (seconds; other builds ran on the machine):

| Proof | bare | + `Speed.Lazy` only | + `Speed.Engine` |
| --- | --- | --- | --- |
| `Print42` | 212 | 7 | 9 |
| `CheckedAdd` | 507 | 13 | 18 |
| `Max` | over 600 | 21 | 26 |
| `Swap` | over 600 | 98 | 82 |

Almost all of it is `Speed/Lazy.lean`, which keeps `simp` from simplifying code that has not run yet. A time limit that is fair for *bare + speed* can
therefore fail *bare* on time alone, which says little about how hard the proof is.

## What shows that the essential part suffices

The proofs in `src/Examples/` import the three essential libraries and `Speed.Engine`, nothing else, and `scripts/check_imports.py` keeps it that way: partial and
total correctness, loops, recursion, slices of any length, lists and trees on the heap. They are in the *bare + speed* setup to keep the build short; `Triples/Print42.lean`
stays bare, so that every build runs the tactics without the engine once. The proofs of whole VerificationGym problems ([`vg-tests/`](../vg-tests/README.md))
use all five libraries.

## Setting one up

An agent is held to a setup by the `.olean` files and sources it can see: leave out `src/MiniRustStd*` (and `src/MiniRustTools*`) and their part of
`.lake/build/lib/lean/`, and an import of them fails. Without `MiniRustTools`, also delete the three `MiniRustTools.Speed` lines under `MiniRustNative` in
`lakefile.toml`. Leave out `vg-tests/` in every setup, since it holds solutions. The documents to give:

| Setup | Documents |
| --- | --- |
| bare, bare + speed | this file, [`PROOF-TACTICS.md`](PROOF-TACTICS.md) up to "Tools", [`PERFORMANCE.md`](PERFORMANCE.md) |
| + tools | all of `PROOF-TACTICS.md`, [`TOOL-TACTICS.md`](TOOL-TACTICS.md), [`TOOL-LEMMAS.md`](TOOL-LEMMAS.md) |
| + std | also [`LIBRARY.md`](LIBRARY.md) |
