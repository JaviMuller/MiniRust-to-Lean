# Deviations from the MiniRust spec

Every place where the Lean interpreter differs from `upstream/minirust/spec/` (pinned at
`d55ab41`), including proof-friendly reformulations, plus the status of any equivalence proof.
If it isn't listed here, the Lean code is meant to match the spec exactly.

The Lean sources are in `src/MiniRustLean/` (one module per spec file; see the module docstrings).

## Semantic gaps (not ported yet)

| Spec file / item | Lean definition | Difference | Why | Plan |
| --- | --- | --- | --- | --- |
| — | — | none | `int2ptr` is ported since 2026-12-04 (angelic `predict`, see "Representation choices") | — |

## Performance reformulations (proved equivalent)

| Spec item | Lean definition | Difference | Why | Status |
| --- | --- | --- | --- | --- |
| `mem/basic.md`: `BasicMemory { allocations: List<Allocation> }` | `Mem/Basic.lean` (`AllocList`) | The allocation list also caches the highest end address, with a proof that it equals the fold over the list | O(1) allocation for fresh addresses (`docs/perf/RUNTIME.md`, B3); the cache is determined by the list, so `AllocList.ofArray` shows a list exactly as the spec's | Permanent (proved equivalent: `AllocList.eq_ofArray`, `allocPred_eq_fast`) |

## Representation choices (no semantic difference intended)

| Spec item | Lean | Note |
| --- | --- | --- |
| libspecr `Size`, `Align` | `Nat` (bytes) | `Size::from_bytes` (fails on negatives) is `Size.fromBytes?`; `Align::from_bytes` is `Align.fromBytes?`. The importer checks that alignments are powers of two. |
| libspecr `Map<K, V>` | association list `List (K × V)` | Lookups take the first binding; the importer rejects duplicate keys in the program's maps. **Iteration order** is the order of the JSON (libspecr's `Map` iterates in hash order; the patched `minimize` writes maps sorted by key, patch 19). This affects which `AllocId` a global/function gets and the order locals are deallocated at `Return`, neither of which is observable except through addresses (which are non-deterministic anyway). |
| libspecr `Map` equality | `Map.beqUnordered`, `Ty.beq`, `Discriminator.beq` | Order-independent, like libspecr. Hand-written because Lean derives an `opaque` `BEq` for nested inductives, which proofs cannot unfold. |
| `Type` | `Ty` | `Type` is a Lean keyword. `Variant` is an inductive with one constructor (accessors `Variant.ty`, `Variant.tagger`) because it is mutually defined with `Ty`. |
| `Thread::stack`, `Thread::unwind_payloads` | `List`, top element **first** | The spec uses the last element as the top. |
| `Machine::stdout` / `stderr` (`DynWrite`) | `String` | What has been written so far. |
| `Machine` | extra field `choices : Nat` | Counts the `pick`s and `predict`s made so far; it indexes the oracle. Not observable by the program. |
| `Machine::new` | `Machine.init`, run on `Machine.empty prog` inside the monad | So that every run has a machine state, even when `new` fails. |
| `Machine::new`, then the start function and `main` | `Entry.call` (`Entry.lean`), for VerificationGym's Rust adapter only | `interp` is unchanged. `Entry.call` runs `Machine.init`, then places the entry function's arguments with `memAllocate` and `typed_store` instead of running code that builds them, calls the entry function with the spec's `eval_call` from the start function's frame (its calling convention, continuation and abort block, as it calls `main`), and steps until the function returns. It does not run `main` or the start function's `Exit` (and its leak check). |
| `trait Memory` (`mem/interface.md`) | `class Memory M` (`Mem/Memory.lean`), with `Provenance`, `FrameExtra` and `Params` as fields | The machine and the language are generic in `M` (`Machine M`, `MachineM M`); `interp M params` runs a model, `interp BasicMemory ()` the basic one. The trait's `type T: Target` is not a parameter: the target is always `x86_64` (`T`), the one target `minirun` uses. The class is in its own module, after the pointer types and `VTable`, which its methods mention. |
| `&mut self` methods of a memory (`allocate`, `deallocate`, `store`, `load`, `retag_ptr`, `end_call`) | `MemM M := ExceptT Outcome (StateM M)`; `allocate` in `NdMemM M m := ExceptT Outcome (StateT M m)` over the machine's monad (for `pick`) | State passing returns the memory also when the operation fails, as a `&mut self` method leaves it. The machine takes its memory out of its state while an operation runs (`withMem`, `memAllocate`, `ConcurrentMemory.onMemory`), so the operation holds the only reference and arrays are updated in place. |
| `allocate` after an invalid oracle answer | `memAllocate` | `pick` fails with `noBehavior` (no spec outcome) inside `allocate`; the machine is then left without its memory (`default`). Not observable: a `noBehavior` run has no result, and partial correctness accepts it whatever the machine. |
| `vtable_lookup` argument of `retag_ptr` (`impl Fn(ThinPointer) -> VTable`) | `ThinPointer → Result VTable` | The spec's closure panics on a pointer that is not a vtable; the Lean one returns `specPanic`. |
| Hooks of the basic model (`\|(), (), _offset\| ret(())`) | `fun extra _ _ => pure extra` | The hooks return the new extra state instead of mutating it; on `()` both are the same function, and the Lean form lets `simp` apply them to a symbolic `allocation.extra`. |
| `ThreadId`, `LockId` | `Nat` | List indices. The intrinsics take them as `Int` (`Join`, `Acquire`, `Release`); a negative one names no thread or lock, as libspecr `List::get` on a negative index. |
| `ProvenanceFrag::position` | `Int` | As in the spec. |
| `BigInt` `&`, `|`, `^` | `Int.land'`, `Int.lor'`, `Int.xor'` | Two's complement in a finite width large enough for both operands (`Int.bitwiseWidth`); equal to `BigInt`'s infinite two's complement. |
| `BigInt` `/`, `%` | `Int.rdiv` (= `Int.tdiv`), `Int.rrem` (= `Int.tmod`) | Rust rounds towards zero; Lean's `/` on `Int` is Euclidean. |
| Wide pointer `decode`/`encode` | `decodePtr`, `encodePtr` | The spec recurses on `PtrType::as_wide_pair` (a pair type that is not a subterm of the pointer type). The Lean code unfolds that recursion by hand into the same two field decodes/encodes, so `decode`/`encode` stay structurally terminating. |
| `Type::layout` on an array of unsized elements | size 0 | The spec's `expect_size` panics; well-formedness rules this case out. |
| `pick(distr, pred)` (libspecr) | `MachineM.pick`: answer from the `Oracle`, checked against the distribution and the predicate; an invalid answer ends the run with `Outcome.noBehavior` | `minirun` samples randomly (`rand::thread_rng`, 50 tries). Quantifying over all oracles covers exactly the executions the spec allows. The oracle also receives a *hint* computed by the interpreter, for the deterministic test oracle; it has no semantic meaning. |
| `panic!`, `unwrap`, `assert!`, `expect` in the spec | `Outcome.specPanic` | A spec bug for well-formed programs. |
| `Size::bytes().is_power_of_two()` (`IntType::check_wf`) | `isPowerOfTwo`, by halving (at most 128 times) | Structural, so that the well-formedness check reduces by `rfl`; equal to the spec below `2 ^ 128` (an `IntType` size is at most 16 bytes in practice; larger sizes fail `valid_size`). |
| `sort_by_key` on fields (`Type::check_wf` for tuples) | `sortByOffset` (stable insertion sort) | Same order (both stable); structural, unlike `List.mergeSort`. |
| `current == before` in `AtomicCompareExchange` (derived `PartialEq` on `Value`) | `expectInt current == expectInt before` | Both are values of the integer type `ret_ty` (checked just before), so both are `Value::Int`; `Value` has no `BEq` instance. |
| `predict(pred)` (libspecr; angelic, used by `int2ptr`) | `MachineM.predict candidates`: the oracle's `predict` stream answers an index into the candidates; an index out of range ends the run with `Outcome.noBehavior`. The angelic meaning is a predicate on top of `interp`: `AngelicRun`, `AngelicPartialCorrect` (`Proof/Angelic.lean`) | The spec's predicate is represented by the finite list of values satisfying it (`int2ptr`: `none`, then the exposed provenances in the order they were exposed). The choice is angelic in the spec and in `AngelicRun` (a UB run counts only if every valid prediction gives UB); `interp` itself just follows the oracle. `minirun` cannot run `predict` (libspecr's is `unimplemented!()`); the test harness finds the angelic predictions by a depth-first search (`angelicRun`, first UB-free run in candidate order; if all are UB, the run with the first candidates). |
| `pick` of the next thread in `Machine::step` | `MonadPick.pick` with the thread after the active one (cyclically) as the test oracle's hint | The hint has no semantic meaning (see `pick` above). With it, `Oracle.test` schedules the enabled threads round-robin, so that a thread spinning on an atomic cannot starve the others (until 2026-12-03 the hint was the active thread, which never switched while it stayed enabled). |
| `pick` in `lock_release` (which blocked thread gets the lock) | `MonadPick.pick` with the first blocked thread as the test oracle's hint | The hint has no semantic meaning (see `pick` above). |
| libspecr `Set<ThreadId>` (`synchronized_threads`) | `List ThreadId` without duplicates (`syncThread`) | Only membership is used. |
| `PartialEq` on `Type` and `Discriminator` (used by `check_wf`) | `Ty.beq`, `Discriminator.beq` and helpers | Structurally recursive (`termination_by structural`), so that proofs and `rfl` can evaluate them; same results as above. |
| Tree Borrows `&mut self` methods of `Node` and `Permission` (`mem/tree_borrows/tree.md`, `state_machine.md`) | Pure functions returning the new node or permission (`Result Node`, `Result Permission`) | When an access finds UB partway, the spec has already changed part of the tree; the Lean function returns only the error, so the machine keeps the tree from before the access. Not observable: UB ends the execution. `TreeBorrowsMemory.reborrow` and `release_protector` write the allocation back once at the end, likewise. |
| The loops over `self.children` in `Node::access`, `Node::release_protector` and `contains_strong_protector_preventing_deallocation` | Mutually recursive helpers on the child list (`accessChildren`, `releaseChildren`, `anyChildPreventsDeallocation`) | Same order (child 0 first) and the same `sub_path`; structural recursion instead of `partial`. |
| Tree Borrows `Node::permissions: List<Permission>` | `Array Permission` | One entry per byte of the allocation; `mutate_at` out of range panics in both (`Outcome.specPanic`). |
| `TreeBorrowsProvenance = (AllocId, Path)` | `BasicProvenance Path` (a pair `AllocId × Path`) | The basic model's provenance with the path as its extra. |
| `TreeBorrowsParams` (`memory.md`) | Defined in `Mem/TreeBorrows/ReborrowSettings.lean` | `ReborrowSettings::new` takes it, and that module comes first. |
| `ReborrowSettings::new`'s `vtable_lookup: impl Fn(ThinPointer) -> VTable` | `ThinPointer P → Result VTable` | The closure `Memory.retag_ptr` receives, passed on (see `vtable_lookup` above). |

## Message texts

| Spec item | Difference |
| --- | --- |
| `typed_load`: `"load at type {ty:?} but the data in memory violates the language invariant"` | Same text: `Ty.debug` renders Rust's derived `Debug` of the spec types with libspecr's `Debug` for `Size`, `Align`, `Int`, `List` and `Map` (entries sorted by key, as `im::HashMap` prints them on nightly). Checked on 11 exported tests (minitest `loading_uninhabited_enum_is_ub`, 10 Miri `fail/` tests); it was an abbreviation until 2026-12-02. |
| `deallocate`: `"deallocating {:?} memory with {:?} deallocation operation"` | Same text (`AllocationKind.debug` renders the Rust `Debug` names). |
