# Progress

_The state of the work. A fresh session starts from `CLAUDE.md` and this file. How it came about: `git log` and `docs/DECISIONS.md`._

## Where it stands

- **Interpreter:** complete. The whole specification is ported; no semantic gap (`docs/DEVIATIONS.md`).
- **Tests:** all six suites exported with `minimize` patches 01-24. `interp` disagrees with `minirun` on none of the 6,217 translated
  programs (`docs/COVERAGE.md`). 170 of them end in the UB of spec gap S1 in both (`docs/UPSTREAM-BUGS.md`).
- **Proof layer:** partial and total correctness, loops, recursion, data of any size on the heap, function summaries that hold in every
  program. Trusted base: `scripts/check_trusted.sh` (axioms `propext`, `Quot.sound`, `Classical.choice`; no `sorry`).
- **Five libraries, by what a proof needs** (`docs/SETUPS.md`): interpreter, essential proof layer, arguments and results in memory; optional tools
  and `std` summaries.
- **Library of `std` summaries:** `docs/LIBRARY.md`, with what is missing.
- **VerificationGym's interface:** the entry lemma covers all 307 translations. Its MiniRust half is here (`Entry.lean`,
  `MiniRustCore/Start/`, `MiniRustEntry/`), the other half is VerificationGym's branch `c6-entry`
  (`adapters/rust/minirust/`), not merged there before the delivery. How a proof uses it: its `docs/PROVING-RUST.md`.
- **Whole problems proved:** 18 (`vg-tests/README.md`). Of the 18 of the optimisation sample (plan, A8), W30979 is left.

## Next

The order is Javier's (`docs/PLAN-VG-SUPPORT.md`, "Order"):

1. **First delivery:** the library theorems and sample proofs that are left, the cleanup (A7), then the delivery to VerificationGym as a
   single commit.
2. **Second delivery:** the optimisation of proofs (A8), the remaining features of `minimize` (A5, items 4-7), spec gaps S1 and S2.
3. After A7, to decide with Javier: whether to ship built `.olean` files (plan, "After the plan"), and how to show the difference between
   optimisations and proof enablers in the paper (`docs/PERFORMANCE.md` has the lists).

## How to work here

Beyond `CLAUDE.md`:

- `build/` is git-ignored: status files and probes there exist on one machine only.
- **Before a change of `src/`:** `python3 -I scripts/rebuild_impact.py` says which modules it makes stale, what rebuilding them costs, and
  whether the test suites are needed. A branch that only adds modules is merged after building those alone. A change of an existing
  module that makes more than an hour of builds stale waits for the next batch (below), which gets one rebuild and one recheck of the
  proofs in `vg-tests/` that import a changed module.
- **Build** with `python3 -I scripts/parallel_build.py` (`--dry-run` lists what is stale).
- **Develop a proof in a copy** under `build/`, with the finished parts as `sorry`, checked with
  `MEM=10G SECS=3600 scripts/capped.sh lake env lean <file>`. `src/` never holds a `sorry`. Not through the editor's live server: it runs
  out of memory on long proofs.
- **After a change of a shared module, find what broke before the long build:** in a scratch worktree, `debug.proofAsSorry = true` in the `leanOptions` of
  `MiniRustStd` builds all statements in minutes. Each module's real proof can then be checked alone, in any order and in parallel, with `lake env lean <file>`,
  which does not read that option. Never merge that worktree's `lakefile.toml`.
- **Before calling a step done:** the build, `scripts/check_trusted.sh` and `scripts/check_constructs.sh`; the suites if
  `rebuild_impact.py` asks for them.

## Next batch of the proof layer (candidates)

Changes of shared modules, to be made together:

- `minirust_generic_library_in … is B as C` (`MiniRustTools/Bundles/Instance.lean`) belongs into `Bundles/Command.lean`: one syntax with an
  optional `as`, also for `minirust_library_in`, and one function behind both; `Instance.lean` goes away. `Command.lean` makes 342
  modules stale (36 h of builds one after the other), so it waits for this batch (Javier, 2026-12-25).
- **All warnings of the build are corrected in this batch (Javier, 2026-12-25)**, not switched off: unused `simp` arguments (about nine in
  ten of them), unused variables, unused and unreachable tactics, deprecated names. Collected from the logs of the last full build and of
  the server builds, fixed together, then one rebuild that has to end without warnings.
- `Iter/FilterFoldStep.lean` keeps `linter.unusedSectionVars` on; this check alone takes more than an hour there (Javier, 2026-12-25: the time
  is affordable, no check of our own).
- `is_zero` and `clone` of `vec![x; n]` take a reference to a constant of the program: `RefCallTo` (`MiniRustTools/Closures/RefCall.lean`) states them for a
  local of the caller only (the address bounds of the globals are in `GlobalsAt`).
- `minirust_facts` unfolds `u64Bytes` also inside a fact `(m.set k a)[j]? = …`, where the machine has it folded, so the fact does not
  match (workaround in `Rc/Drop.lean`: `revert` the fact, or name the memory, before it).
- A stepper that normalises `Int.toNat (a + c - a)` itself (`set_next` and `set_prev` in `vg-tests/HS0070/Proof.lean` do it by hand).
- About 20 older library proofs open their function by hand where newer ones use `minirust_open` and `minirust_facts`
  (`docs/PROOF-TACTICS.md`). It changes no statement.

## Open question for Javier

**Proofs of concurrent programs** are deferred until VerificationGym needs one (Javier, 2026-12-04). The options: (a) split on the
scheduler's choice only, for tiny tests; (b) partial-order reduction, which splits only at synchronisation points (closest to the present
tactics, keeps proofs automatic); (c) rely-guarantee or Owicki-Gries over the step logic.
