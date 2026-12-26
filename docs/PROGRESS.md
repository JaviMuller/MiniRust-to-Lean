# Progress

_The state of the work and what comes next. A fresh session starts from `CLAUDE.md` and this file. How things came about is in `git log`; why they are
as they are, in [`DECISIONS.md`](DECISIONS.md)._

## Where it stands

- **Interpreter:** complete. The whole specification is ported; no semantic gap ([`DEVIATIONS.md`](DEVIATIONS.md)).
- **Tests:** all six suites are exported with `minimize` patches 01-24. `interp` disagrees with `minirun` on none of the 6,217 translated programs
  ([`COVERAGE.md`](COVERAGE.md)). 170 of them end in the UB of spec gap S1 in both ([`UPSTREAM-BUGS.md`](UPSTREAM-BUGS.md)).
- **Proof layer:** partial and total correctness, loops, recursion, data of any size on the heap, function summaries that hold in every
  program. It covers the basic memory model and one thread. Trusted base: `scripts/check_trusted.sh`.
- **Five libraries, by what a proof needs** ([`SETUPS.md`](SETUPS.md)): three essential, two optional.
- **Summaries of `std`:** [`LIBRARY.md`](LIBRARY.md), with what is missing.
- **VerificationGym's interface:** the entry lemma covers all 307 translations. Its MiniRust half is here (`src/MiniRustLean/Entry.lean`,
  `src/MiniRustCore/Start/`, `src/MiniRustEntry/`), the other half is VerificationGym's `adapters/rust/minirust/`. How a proof uses it: its
  `docs/PROVING-RUST.md`.
- **Whole problems proved:** 18 ([`vg-tests/README.md`](../vg-tests/README.md)). In progress on branch `vg-last-proofs`: W30979 and SB0023.
- **First delivery:** one commit in VerificationGym, on its branch `rust-delivery`: the code, the libraries, the test suites and the Rust adapter.
  Javier pushes and merges it.

## Second delivery

Its order and start are Javier's to decide.

### Faster proofs of whole problems

Reduce time and peak memory of the proofs on a fixed sample of 18 problems, picked so that they use 98% of the features (weighted by how often they occur) of all
translations. Replace a problem that does not work out by another one of its class.

| Level | Scalar | Array | Linked |
| --- | --- | --- | --- |
| L1 (no loop or recursion) | SB0027, SB0032, CL0159 | W30979, AV0055, SB0030 | SV0004, SV0005, SV0034, SV0001 |
| L2 (one) | W30263 | VE0045, ACSL0036 | AV0063, AV0009 |
| L3 (two or more) | SV0022 | AV0002 | SB0002 |

Measure each proof alone: wall time, peak memory, profile per step. Only general changes count ([`PERFORMANCE.md`](PERFORMANCE.md), "Rules for a
change"); the library and the examples are the check that a change does not only fit the sample. Done when the total time and memory have dropped by
a factor agreed with Javier, and nothing else got slower.

Candidates:

- **`minirust_program_defs`** instead of `minirust_program` in finished proofs whose program is only matched against bundles. On AV0055 (625
  functions): 2.9 GB, where the other was killed at 8 GB. Try it on AV0002, W30263, VE0045, HS0070, SV0022, SV0034 and SB0030. Then decide whether both commands stay.
- **`minirust_sealed`** on every proof and library module above about 6 GB (`CopyFromSliceZero`, `InsertGrow1`, `InsertGrowD`, `Slice/Eq`, and the
  largest of `vg-tests/`). On executions of about 490 steps: 16.5 GB down to 3.5 GB in the same time.
- **`minirust_split` and `as_aux_lemma`** at the calls of long paths (AV0063: over 24 GB down to 7 to 8 GB per path).
- **Fewer dead allocations in the goal:** the cost of a step grows with them.

### Features of `minimize`

The rule: a feature is worth the time if a VerificationGym program needs it or if it makes many suite tests pass. No VerificationGym program needs
one of these. The numbers are tests of the suites that the feature unblocks alone; together they unblock 314.

| Feature (id in `docs/features.toml`) | Tests | What needs it |
| --- | --- | --- |
| Union constants (`const-union`) | 54 | `sort`, `sort_by`, `sort_by_key` |
| Function pointers, vtables, type ids in constants (`const-fn-ptr`) | 56 | `sort_unstable` |
| `Box` built from its parts (`box-aggregate`) | 86 | `BTreeMap`, `BTreeSet` |
| Atomics and fences of `std` (`std-atomics`) | 95 | `Arc` |

They wait for **spec gap S1** (formatting a run-time value is UB), which many of these tests reach next. It needs a change of the specification upstream. Of 168
affected tests tried with it corrected, 90 gave the suite's result. **S2** (zero-sized fields count as overlapping) is a small one of the
same kind. Both are in [`UPSTREAM-BUGS.md`](UPSTREAM-BUGS.md).

Not planned: floats, thread-locals, coroutines (the specification lacks them), `std`'s panic runtime, float intrinsics, `HashMap` (it asks the operating
system for random numbers), and the rare constructs of [`FEATURES.md`](FEATURES.md).

### Changes of shared modules, for the next rebuild

- `is_zero` and `clone` of `vec![x; n]` take a reference to a constant of the program: `RefCallTo` (`MiniRustTools/Closures/RefCall.lean`) states them for a
  local of the caller only (the address bounds of the globals are in `GlobalsAt`).
- `minirust_facts` unfolds `u64Bytes` also inside a fact `(m.set k a)[j]? = …`, where the machine has it folded, so the fact does not
  match (workaround in `Rc/Drop.lean`: `revert` the fact, or name the memory, before it).
- A stepper that normalises `Int.toNat (a + c - a)` itself (`set_next` and `set_prev` in `vg-tests/HS0070/Proof.lean` do it by hand).
- About 20 older library proofs open their function by hand where newer ones use `minirust_open` and `minirust_facts`
  ([`PROOF-TACTICS.md`](PROOF-TACTICS.md)). It changes no statement.
- Comments that cite removed documents (the brief, the plan): `Examples/Programs.lean`, `Examples/Total.lean`, `Examples/Slice/SumSlice.lean`,
  `MiniRustCore/Start/Summary.lean`, `MiniRustCore/Logic/Fuel.lean`, `MiniRustCore/Logic/Partial.lean`, `MiniRustCore/Values/Slice.lean`, `MiniRustLean/Entry.lean`,
  `MiniRustLean/Prelude/Main.lean`, and the headers of patches 11 to 13. A changed comment makes every importing module stale, so they wait.

## Open questions for Javier

1. **Built `.olean` files.** The first build takes hours. The output is about 4.4 GB (about 1.1 GB compressed) and is valid only for exactly the same sources, Lean
   and Mathlib. Lake can publish and fetch an archive per tag (`releaseRepo`, `lake upload`). Loading such files does not check the proofs again, so
   official results should come from a checked build.
2. **The paper:** how to show the difference between optimisations and proof enablers. `PERFORMANCE.md` has the lists.
3. **Concurrent programs:** deferred until VerificationGym needs one (Javier, 2026-12-04). The options: (a) split on the scheduler's choice only, for tiny
   programs; (b) partial-order reduction, which splits only at synchronisation points (closest to the present tactics, keeps proofs
   automatic); (c) rely-guarantee or Owicki-Gries over the step logic.

## How to work here

Beyond `CLAUDE.md`:

- `build/` is git-ignored: status files and probes there exist on one machine only.
- **Before a change of `src/`:** `python3 -I scripts/rebuild_impact.py` says which modules it makes stale, what rebuilding them costs, and
  whether the test suites are needed. A branch that only adds modules is merged after building those alone. A change of an existing
  module that makes more than an hour of builds stale waits for the next rebuild (list above), followed by one recheck of the
  proofs in `vg-tests/` that import a changed module.
- **Build** with `python3 -I scripts/parallel_build.py` (`--dry-run` lists what is stale).
- **Develop a proof in a copy** under `build/`, with the finished parts as `sorry`, checked with
  `MEM=10G SECS=3600 scripts/capped.sh lake env lean <file>`. `src/` never holds a `sorry`. Not through the editor's live server: it runs
  out of memory on long proofs.
- **After a change of a shared module, find what broke before the long build:** build the statements alone and check the proofs in parallel
  (`PERFORMANCE.md`, "Proving against statements").
- **Before calling a step done:** the build, `scripts/check_trusted.sh` and `scripts/check_constructs.sh`; the suites if
  `rebuild_impact.py` asks for them.
