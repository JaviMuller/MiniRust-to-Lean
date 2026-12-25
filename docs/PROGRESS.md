# Progress

_The state of the work. A fresh session starts from `CLAUDE.md` and this file. How it came about: `git log` and `docs/DECISIONS.md`._

## Where it stands

- **Interpreter:** complete. The whole specification is ported; no semantic gap (`docs/DEVIATIONS.md`).
- **Tests:** all six suites exported with `minimize` patches 01-24. `interp` disagrees with `minirun` on none of the 6,217 translated
  programs (`docs/COVERAGE.md`). 170 of them end in the UB of spec gap S1 in both (`docs/UPSTREAM-BUGS.md`).
- **Proof layer:** partial and total correctness, loops, recursion, data of any size on the heap, function summaries that hold in every
  program. Trusted base: `scripts/check_trusted.sh` (axioms `propext`, `Quot.sound`, `Classical.choice`; no `sorry`).
- **Library of `std` summaries:** `docs/LIBRARY.md`, with what is missing.
- **VerificationGym's interface:** the entry lemma covers all 307 translations. Its MiniRust half is here (`Entry.lean`,
  `Proof/Init.lean`, `Proof/Entry*.lean`, `Proof/Layout*.lean`), the other half is VerificationGym's branch `c6-entry`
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
- **Before calling a step done:** the build, `scripts/check_trusted.sh` and `scripts/check_constructs.sh`; the suites if
  `rebuild_impact.py` asks for them.

## Next batch of the proof layer (candidates)

Changes of shared modules, to be made together:

- `is_zero` and `clone` of `vec![x; n]` take a reference to a constant of the program: `RefCallTo` (`Proof/RefCall.lean`) states them for a
  local of the caller only (the address bounds of the globals are in `GlobalsAt`).
- `minirust_facts` unfolds `u64Bytes` also inside a fact `(m.set k a)[j]? = …`, where the machine has it folded, so the fact does not
  match (workaround in `Rc/Drop.lean`: `revert` the fact, or name the memory, before it).
- Shared tactics from `vg-tests/HS0070/Proof.lean`: `minirust_split => tacs` (the rest of a long execution as an auxiliary theorem;
  without it the end of `delete_some` needs more than 18 GB); `hs_walk` (a lookup whose index the stepper wrote in another order than the
  list of allocations); a stepper that normalises `Int.toNat (a + c - a)` itself (`set_next`, `set_prev` do it by hand).
- The side-condition rule of `Rc/WeakClone.lean` (a caller's local allocated after a callee's junk, its bytes literal) among the rules of
  `minirust_call_side_ext`.
- The allocation chain for alignment 8 (`alloc_summary`, `allocImplRuntime_summary`, `globalAllocate_summary`, `boxNewUninit_summary`,
  `globalDeallocate_summary`; used by `Box::new`, `Rc::new` and the drops of boxes and weak references) is the case `a = 8` of the
  `…Al` summaries, which hold for every alignment.
- About 20 older library proofs open their function by hand where newer ones use `minirust_open` and `minirust_facts`
  (`docs/PROOF-TACTICS.md`). It changes no statement.

## Open question for Javier

**Proofs of concurrent programs** are deferred until VerificationGym needs one (Javier, 2026-12-04). The options: (a) split on the
scheduler's choice only, for tiny tests; (b) partial-order reduction, which splits only at synchronisation points (closest to the present
tactics, keeps proofs automatic); (c) rely-guarantee or Owicki-Gries over the step logic.
