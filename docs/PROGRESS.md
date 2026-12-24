# Progress

_Keep this file current. A fresh session resumes from `CLAUDE.md` plus this file._

## Resume here (2026-12-22)

Any session, also one with another AI tool, starts from this section. `main` holds all finished work.
The plan and its order: `docs/PLAN-VG-SUPPORT.md`, "Order from 2026-12-17"; decisions:
`docs/DECISIONS.md`. Where work stands:

- **C6, the entry lemma** (VerificationGym statement to summary of the entry function): done, all
  307 translations covered. The MiniRust side is on `main`;
  VerificationGym's side is its branch `c6-entry` (worktree `~/GitHub/c6/verification-gym`, the Lean adapter
  `adapters/rust/minirust/`), not merged there until the final delivery. How a proof uses it: its
  `docs/PROVING-RUST.md`; an example per layout class: `vg-tests/` here (re-check all:
  `build/vt/all.sh` of the worktree `~/GitHub/c6/MiniRust-to-Lean`, notes in its `build/C6-STATUS.md`).
  `check_rust.py` there, on all 307: the committed programs and type tables match a fresh translation, and the
  adapter agrees with the native programs on every input but three, which need more than its 10^7 steps
  (SV-0014 `003`, SV-0018 `003`, SV-0029 `005`).
- **Library summaries (C4)**, on `main`: `Weak` and the small `Rc` functions, and `Box<T>`,
  `Option<Box<T>>` and the drop of structures of boxes for every payload `T`, done; the drop of nodes with a `Vec`
  field, of `Vec`s of owned elements and of enums (AV0073, SB0002, SB0038, SB0006, SB0026; `Library/DropOwned.lean`),
  done. Next: `Vec<T>` generic
  with `insert`, `remove`, `resize` (push, growth, `with_capacity`, `vec![..]`, `vec![x; n]`, `to_vec`, `clone` are done).
  The drop of any structure of `Rc<RefCell<T>>` nodes (chains with or without `Weak` back links, trees,
  shared nodes, cycles) and `mem::drop` of an `Rc` are done (`Library/DropRc.lean`, `RcDrop.lean`,
  `RcDropChain.lean`; `docs/DECISIONS.md`, 2026-12-20). HS0070 end to end: `vg-tests/HS0070/Proof.lean`
  (`Impl.Correct` from the summaries, 68 min under `MEM=18G`).
  Unfinished proofs kept on a branch: `vec-leftovers` (`VecToVec.lean`, with `sorry`); notes in
  `build/retired/vec/`.
- **Suites (A6):** all re-exported with `minimize` patches 01-24; `interp` disagrees with `minirun` nowhere
  ("Pass rates" below, `docs/COVERAGE.md`). What A5 items 4-7 and spec gap S1 would add: the table in
  `docs/PLAN-VG-SUPPORT.md`, A5.
- **Then** A5 items 4-7 (discuss with Javier first), the rest of A6 (full rebuild), A7, A8, delivery to VerificationGym.

How to work here, beyond `CLAUDE.md`:
- `build/` is git-ignored: status files and probes there exist on this machine only.
- What is stale: `python3 -I scripts/parallel_build.py --dry-run`; build it with the same command
  without `--dry-run`. A change in `src/MiniRustLean/Proof/` or `Frontend/` makes most of `Library/`
  stale (about 2.5 h): collect such changes under "Next proof-layer batch" below and make them together.
- `scripts/rebuild_impact.py` says what a change makes stale and what rebuilding it costs. A branch that only adds modules
  is merged after building those alone. A change of an existing module that makes more than an hour of builds stale waits
  for the batch, which gets one rebuild and one recheck of the program proofs, before the end of the plan. A program proof
  is rechecked only when a module it imports changed.
- A proof is developed in a copy (a probe) under `build/`, checked with
  `MEM=10G SECS=3600 scripts/capped.sh lake env lean <file>`, finished parts as `sorry`; `src/` on
  `main` never holds a `sorry`.
- Before calling a step done: `lake build`, `scripts/check_trusted.sh` (over 10 min) and
  `scripts/check_constructs.sh`. The test suites (`tests/minirust` 141/141 agree, and the others) run only when the
  interpreter, its runner or a suite changed: they do not reach the proof layer or `Library/`, and
  `scripts/rebuild_impact.py` says whether they are needed.

## Current state

On `main`. Heavy commands run through `scripts/capped.sh` (memory cap and time limit, one at a time).
- **Part C: C1-C5 done, C4.3 (`Rc<RefCell<_>>`) done but for the problems' own code (proved with each problem),
  C6 done** (`docs/PLAN-VG-SUPPORT.md`).
  Library summaries that hold in every program with the bodies (`src/MiniRustLean/Library/`,
  bundles from `Library/rust/lib.rs` in `Library/Bundles.lean`):
  - `Range<usize>::next` (`RangeNext.lean`);
  - the allocation path as a chain of summaries: `alloc`, `NonNull::new`,
    `slice_from_raw_parts`, `Global::alloc_impl_runtime`, `Global::allocate`, `box_new_uninit`,
    then `Box::<T>::new` for every payload `T` (`boxNew_summary`; the value moved in is any one whose
    bytes are valid at the call, `TypedAt`); allocating calls end in `CallExitH` with the leak condition
    (`Proof/CallHeap.lean`);
  - `Option<Box<T>>` for every `T`, the option at any offset of any allocation: `take`, `is_some`,
    `is_none`, `as_ref`, `as_mut` and the three `unwrap`s (`Option.lean`), `as_deref`, `as_deref_mut`
    (`OptionDeref.lean`), `mem::replace` and `mem::take` (`Replace.lean`, with `mem::replace::<Box<T>>`);
  - `Global::deallocate` (`GlobalDealloc.lean`), `Box<T>`'s `Drop::drop` (`BoxDrop.lean`) and the drop
    of a whole structure of boxes, any number of children at any offsets, by induction on `Rep.otree`
    (`drop_otree`, `DropBox.lean`), with `mem::drop` of a box. The bundles are in `BundlesBox.lean`, from
    `Library/rust/box2.rs`; the kernel matched them against the 65 translations that call these functions;
  - `Vec<T>` for every element type `T` (its size `sz` and alignment `al`, 1, 2, 4 or 8; the memory of
    the `Vec` as `vecHdr` and `VecBuf`, `Proof/VecLayout.lean`; the alignment stays a variable,
    `Proof/ElemAlign.lean`): `new`, `len`, `is_empty`, `as_ptr`, `as_mut_ptr` (`Vec.lean`), `deref`,
    `deref_mut` (`VecDeref.lean`), `index`, `index_mut` (`VecIndex.lean`), `into_iter` of `&Vec`
    (`VecIter.lean`), and `drop_in_place::<Vec<T>>` from the drop of its elements (`VecDropAny.lean`,
    with `DropsSliceTo`, `Proof/DropSlice.lean`; elements without drop glue: `DropSliceNop.lean`)
    through `RawVecInner::{current_memory, deallocate}` (`CurrentMemory.lean`, `RawVecDealloc.lean`,
    `GlobalDeallocAl.lean`);
  - the drop of an owned value from the entry lemma's predicate of its type (`DropsV`, `Library/DropOwned.lean`; how to use
    it: the header there and the five proofs in `vg-tests/Drop/`): structs and tuples with 1 to 3 fields that need a drop
    (`DropsV.struct`, on `dropFields1`/`2`/`3`), `Box` and `Option<Box>`, `Vec` (`DropsV.vec`) with the loop of
    `drop_in_place::<[T]>` for elements that have a drop (`dropSlice`, `DropSliceGlue.lean`), and enums (`DropsV.variant`,
    `DropEnum.lean`; the glue bodies in `BundlesEnum.lean`, from `Library/rust/enum.rs`: a variant with at most one, two,
    or three fields that need a drop, enums of two or three variants, 8-byte aligned, the tag at any offset, read by a
    discriminator of one level). Not covered: more than three fields that need a drop (AV0058), enums that drop other
    combinations of fields, the drop of arrays (VE0052);
  - the allocation and growth path for any element layout: `Global::allocate` and `allocate_zeroed`
    (`AllocAl.lean`, `AllocZeroedAl.lean`; `alloc_zeroed` with its zeroing loop, `AllocZeroed.lean`),
    `layout_array` (`LayoutArray.lean`, `UncheckedLayout.lean`), `__rust_realloc` (`Realloc.lean`)
    and `Global::grow` (`GrowImpl.lean`), the small helpers of growth (`GrowHelpers.lean`), and
    `copy_nonoverlapping::<i64>` (`VecCopy.lean`);
  - on top of it, for every element type: `push` with spare capacity and of a full `Vec` (`VecPush.lean`)
    through `grow_one`, `grow_amortized` and `finish_grow` (`GrowOne.lean`, `GrowAmortized.lean`,
    `FinishGrow.lean`), `Vec::with_capacity` (`VecWithCapacity.lean`), `vec![a, ..]`
    (`box_assume_init_into_vec_unsafe`, `VecFromBox.lean`), `ptr::copy_nonoverlapping::<T>` and
    `copy_to_nonoverlapping` (`CopyShim.lean`, `VecCopyTo.lean`), and for `T: Copy` `<[T]>::to_vec` and
    `Vec::clone` (`VecToVec.lean` for `n > 0`, `VecToVecZero.lean` for the empty slice, `VecToVec1.lean` for elements of
    alignment 1), and
    `with_capacity_zeroed_in` (`VecZeroed.lean`, the buffer of `vec![0; n]`); `reserve` with spare capacity
    (`VecReserve.lean`) and with growth (`VecReserveGrow.lean`); a `Vec` indexed by `lo..hi`, `..hi`, `lo..`, by `&` and
    `&mut`, in bounds (`VecIndexRange.lean`, `VecIndexRangeTo.lean`, `VecIndexRangeFrom.lean`); `ptr::copy` within one allocation
    (`PtrCopyMem.lean`). `vec![x; n]` (`VecFromElem.lean`, with `extend_with` in
    `VecExtendLoop.lean` and `VecExtendWith.lean`), whose arguments `clone` and `is_zero` are proved for the integer types,
    `bool`, `char` and `Option<usize>` (`ScalarFns.lean`). `extend_with` with growth (`VecExtendGrow.lean`), `truncate` and `resize` of
    elements that own nothing (`VecTruncate.lean`, `VecResize.lean`), `copy_from_slice` (`CopyFromSlice.lean`), `insert` with spare capacity
    (`VecInsert.lean`) and with growth (`VecInsertGrow.lean`), `remove` in bounds (`VecTryRemove.lean`, `VecRemove.lean`) and `pop` (`VecPop.lean`), for any layout of `Option<T>`, a tag or a niche at offset 0.
    `insert` and `remove` have further bundles for elements of alignment 1 (`…1.lean`, as `ptr::copy`: `PtrCopyMem1.lean`) and for
    elements that own memory (`…D.lean`); `push` and `vec![a, ..]` of elements that own memory are `VecPushD.lean` and
    `VecFromBoxD.lean`. The clone of a `Vec` whose elements own memory is not covered. `extend_from_slice` (`VecExtendFromSlice.lean`) and
    `extend` by a `Vec` (`VecExtend.lean`; its `into_iter` in `IntoIterOwned.lean`), for elements that own nothing: empty source, spare capacity and
    growth (`append_elements` in `VecAppend.lean`, `VecAppendGrow.lean`, `VecAppendRun.lean`; bundles in `BundlesExtend.lean`);
  - slices and iterators (bundles in `BundlesSlice.lean`): `<[T]>::{len, is_empty, iter}` and `into_iter` of
    `&[T]` (`Slices.lean`), `slice::Iter::next` (`SliceIterNext.lean`), for every element type and any part of an
    allocation (`SliceRef`, `Proof/SliceRef.lean`); `&s[lo..hi]`, `&s[..hi]`, `&s[lo..]` and their `&mut` forms on a
    slice, in bounds (`SliceIndexRange.lean`, `SliceIndexRangeTo.lean`, `SliceIndexRangeFrom.lean`); `swap` (`SliceSwap.lean`);
    `get(i)` in and out of bounds (`SliceGet.lean`); `split_at_mut` (`SliceSplitAtMut.lean`) and `reverse`
    (`SliceReverse.lean`, its loop in `SliceRevSwap.lean`, `mem::swap` within one allocation in `MemSwapIn.lean`); `split_first` and the `unwrap` of its
    result (`SliceSplitFirst.lean`); `==` of two slices of integers or `char`s (`SliceEq.lean`, its byte loop in
    `CompareBytes.lean`); `iter().position(p)` for every element type and every closure, over the elements of a slice
    (`SlicePosition.lean`, its loop in `SlicePositionLoop.lean`) and over none (`SlicePositionNil.lean`); `into_iter` of `Range` (`usize`/`u64`, `i64`, `i32`), `RangeInclusive`
    and `slice::Iter`, and `RangeInclusive::new` (`RangeIntoIter.lean`); `Range::next` for `i64`, `u64`, `i32`
    (`RangeNextInt.lean`) and `RangeInclusive::next` for `usize`, `u64` (`RangeInclusiveNext.lean`);
  - iterator adaptors (bundles in `BundlesIter.lean`, from `Library/rust/iter.rs`; the closure is a hypothesis per call, `ClosureTo`
    in `Proof/ClosureCall.lean`, for an environment of any size anywhere in the caller's memory): `Iterator::map` and `Map::size_hint` (`MapAdaptor.lean`),
    `Range::fold` (`RangeFold.lean`), `Map::for_each` into a new `Vec` (`MapForEach.lean`), `Vec::extend_trusted` and `collect::<Vec<U>>` for any iterator
    of exact length (`ExtendTrusted.lean`, `MapCollect.lean`), and together `(s..e).map(f).collect::<Vec<U>>()` (`CollectRange.lean`: `collectRange_summary`,
    `collectRange_zero_summary`), and `s.iter().map(f).collect::<Vec<U>>()` (`CollectSlice.lean`: `collectSlice_summary`, `collectSlice_zero_summary`;
    `slice::Iter::fold` in `SliceFold.lean`, `size_hint` in `SliceSizeHint.lean`). Closures that change the memory outside their environment are not covered;
  - integers and `Option`s of them (bundles in `BundlesInt.lean`, from `Library/rust/int3.rs`; one summary per
    instance, `usize` being `u64` in MiniRust): `max`, `min`, `cmp`, `==`, and `<`, `<=`, `==` through references, `clone`,
    `default` (`IntCmp.lean`); `+`, `+=`, `%` with references, `div_euclid`, `div_ceil` (`IntArith.lean`); `u8` to `char`
    and `u16`, `try_from` of `i64` to `u8` and `u64` to `u32` with the `unwrap` of their results (`IntConv.lean`);
    `Option::unwrap`, `is_some`, `is_none` (`OptionInt.lean`), `==`, `!=` (`OptionIntEq.lean`); `u64::pow` and `i64::pow` for
    every exponent whose power is in range (`IntPow.lean`); `str::contains::<char>` for an ASCII character and a string of
    fewer than 16 bytes (`StrContains.lean`, with `memchr_naive`); not covered, and needed for a full proof of
    CL-0123 and CL-0160, whose specifications range over any `String`: a character above ASCII, which takes `encode_utf8` and
    `<&str as Pattern>::is_contained_in` (the string searched is a literal of 10 or 5 bytes, so the bound of 16 is enough). `i64::{rem_euclid, abs, signum, unsigned_abs}`,
    `u64::{checked_div, checked_rem, saturating_sub}` and `Option::<u64>::unwrap_or` are in `IntOps.lean`, `IntOps2.lean`;
  - `mem::drop` of a value of any type aligned to 8 whose drop is known (`MemDrop.lean`); `?` on an `Option<Box<T>>` (`Try::branch`,
    `FromResidual::from_residual`) and `Option<&Box<T>>::is_some_and` with a closure that captures nothing, whose call is a
    hypothesis (`BoxTry.lean`);
  - `Option<Rc<RefCell<Node>>>`'s `take`, `is_some`, `is_none`, `as_ref` and `unwrap`s
    (`RcOption.lean`; bundles of `Library/rust/rc.rs` in `Library/BundlesRc.lean`).
  The summaries share the proof layer's call tactics (`minirust_call_side`), lookups
  (`minirust_lookup`, `Proof/Lookup.lean`) and field lemmas with their scoped simp sets
  (`Proof/Field.lean`). Most proofs take 0.1-5 min; the longest (`GrowImpl`) 45 min.
- **C5, layouts over shared chains** (`Proof/LayoutRc.lean`): `Rc<RefCell<_>>` chains, circular
  or not, `header`, `sentinel`, `ring`, `cursor`, `joins`, `nodeAt`, placed as `std` lays them
  out with the counts Rust keeps, the nodes an explicit list (`Seg`, `RcChainAt`) for proofs by
  induction; split, access, frame and counting lemmas.
- **C6.1, `Machine.init` of any program** (`Proof/Init.lean`): `init_spec_wf`, for every
  well-formed program whose globals have distinct names and valid sizes and whose start function
  returns a type ABI-compatible with `()`, `init` stops only without behaviour (an invalid oracle
  answer) or leaves `InitPost`: a `soloMachine` with one thread running the start function and
  every function at its pointer (`FnAt`), every global's bytes (relocations written in) in its
  allocation. Proved about `init` itself, not by symbolic execution.
- **C6.2, the call of the entry function** (`Proof/Entry.lean`): `call_spec`, for any program,
  derives `Entry.call` from a summary of the entry function. `run'_begin` proves that the machine
  right after the call is a `soloMachine` with the image's cells holding their values' encodings
  (`filledAlloc`), the return value's allocation, the entry function's locals with its arguments
  stored in them, and its frame (`entryFrame`) on top of the start function's: the form the
  summaries start from. Its parts (`run'_place`, `run'_create_frame`, `run'_startCall`) are
  proved about the interpreter's own functions; `reaches_runToReturn` turns the summary into a
  run of `runToReturn`. `entry_spec` adds `Machine.init` (`init_spec_wf`): `Entry.call` for
  every oracle, from the summary hypotheses for every machine `init` may leave (`InitAt`).
- **C6.3, the entry lemma from a summary** (`Proof/EntrySummary.lean`): a translation's proof is
  `EntrySummaryG B.Body fe rty lts img post`: for every program with the bodies of the entry
  function's bundle (`B.Body prog ns`), `EntrySummary prog (fe ns) …`, a summary of the entry
  function from the machine right after the call (`entryMachine`: any caller's allocations with
  the program's functions and globals at their pointers, its frame; the image's cells, the return
  place, the callee's locals) to its return (`entryReturned`: the caller's allocations unchanged,
  the cells, the return place holding the encoding of a value `v` with `post ps v cells`, every
  allocation the call made dead). It names no program, so the stub `main` and the function order
  play no role. `entry_spec_summary` (and `EntryFacts.call`, the program's facts in
  `EntryFacts`, a computation: under a second for a small translation, the image's in `ImageOk`) turns it into
  `Entry.call` returning in an `EntryExit` machine; `EntryExit.read_int`/`read_bool` read the
  result back. `ImageOk` is proved for arguments without cells (`ImageOk.args_only`,
  `valuesOk_scalar`) and for shared slices of integers with integer and `bool` arguments
  (`ImageOk.slices`: `valueOk_intArray`, `valueOk_slicePtr`).
  VerificationGym's half (its branch `c6-entry`, `adapters/rust/minirust/VGRustAdapterEntry/`):
  `Impl.Total` of a translation from its entry function's summary, for every layout the bindings use.
  Each parameter has an `ArgSpec` (the cells the adapter places, the Rust argument, the final value), each
  class of results a `total_of_summary_*` lemma; layouts without shared nodes are composed from one
  lemma per constructor (`Encs`, `Decs`; here `Proof/EntryOwned.lean`), chains, headers, sentinel lists, cursors and
  trees of `Rc<RefCell<_>>` likewise with their counts (`EncsC`, `DecsN`; here `Proof/LayoutRc.lean`,
  `LayoutRcTree.lean`, `EntryRc.lean`, `EntryRef.lean`), and parameters that share cells through `ParamOk` (a node of
  a list, a ring and its capacity, two joined lists: `Proof/LayoutRcJoined.lean`). `coverage.py` there names the
  lemma for each problem. The problems' MiniRust programs and type tables are committed
  (`Problems/<ID>/rust/{program,types}.json`, by `check_rust.py --write`, checked against the binding's
  types). `fits_of_admits` gives each integer argument its range; a summary in the standard call form
  (`ArgsSummaryG`) gives `EntrySummaryG` by `ArgsSummary.entry`; `minirust_types` makes the type table a
  Lean term. Tested end to end on CL-0159 (`vg-tests/CL0159/Proof.lean`: `Impl.Correct`, 7 min); the other
  `vg-tests` derive `Impl.Total` from a summary as a hypothesis, or check the layouts on the real type tables.
- **Summaries do not leave the callee before their target** (Javier, 2026-12-13). `Reaches` has
  a floor (`ReachesF o d`, `Proof/Total.lean`): it takes no step from a machine with fewer than
  `d` frames, and a statement `Reaches o I Q m` has the floor of `m`'s depth. So `Entry.call`,
  which stops at the first machine with one frame, stops in the summary's `I`
  (`reaches_runToReturn`, `call_spec`, `entry_spec` need no further hypothesis). The step tactic
  fixes the floor once (`minirust_floor`) and closes each step's `d ≤ depth` by `minirust_depth`;
  `Reaches.call` lowers a callee's summary to the caller's floor; a loop inside a function
  (`Reaches.cycleEx`) takes its rounds at the loop frame's depth and `minirust_inv_depth Inv`
  (the invariant's machine is above the floor), a whole program's loop (`Ends.cycleEx`) its
  rounds at the program's floor `1`, since they may return below the loop's frame.
- **No A/B benchmark until A6** (Javier, 2026-12-11). Full rebuilds only for fixes in the lower
  layers (Javier, 2026-12-12), otherwise only the library modules are built after each change.
  The last full rebuild (every library module and example, `check_trusted.sh` ok; 23 linter
  warnings, unused simp arguments in proved library modules) is that of the proof-layer batch
  (2026-12-14): `Proof/Drop.lean` (the drop helpers of `Library/DropList.lean`, `minirust_exit`,
  `minirust_junk_dead`, `minirust_alloc_facts`, side conditions read past a callee's junk and past
  `l.set`), the byte lengths in the executor's simp set, `Proof/Bytes.lean` without auto-bound
  implicits, the leftover UB branches of a step tagged `step_ub`, `minirust.showFinErrors`.
  Full rebuilds run with `scripts/parallel_build.py` (memory budget of the machine, measured
  costs in `docs/perf/build-costs.json`). An interleaved A/B run of every example proof (`build/c4/ab/`) is a first
  measurement for A6.
- **Composition helpers** (`Proof/Compose.lean`, imported by the modules written after it):
  `minirust_call_at`, `minirust_facts`, `LocalAddr`, `RetSlot.elim0`. The proved modules keep
  their hand-written forms until the cleanup (A7).
- **Proof-layer batch and full rebuild (done 2026-12-16; Javier: now, before the doubly linked
  and tree drop chains).** Every module rebuilt with `scripts/parallel_build.py` (wall time 5.5 h
  with restarts; the measured times and peaks are in `docs/perf/build-costs.json`, so the next
  rebuild schedules from them):
  - *Proof layer:* `minirust_length` simp set (`Proof/Attr.lean`; byte encodings, `List` lengths
    and the library's length lemmas tagged); the side-condition rules `RcDrop` had locally now in
    `Proof/Drop.lean` (`inst_mem` for `∉`/`∀ x ∈ S`, reading past a prefix, byte lengths,
    `BoxAddr`); `minirust_open hb hp` (`Proof/Compose.lean`, the preamble of a composed summary);
    `minirust_call_at` through `minirust_call'` (`CallExit` or `CallExitZ`); `minirust_exit` with
    the junk closer `minirust_junk_parts`; `signed64_emod_emod` in `minirust_simps`;
    `RetSlot.elim24` in `Proof/Call.lean`; `Frontend/Generic.lean` merged into
    `Frontend/Function.lean`.
  - *Library:* local copies of the rules and local `minirust_simps` attributes removed; imports
    reduced to what each module uses; `RawVecMemory` split out of `VecDrop`, `VecGrowEmpty` out
    of `VecGrow` (critical path of a full rebuild 3.6 h → 2.3 h).
  - *Generic `Rc<RefCell<T>>`:* the pointer-only methods (`Rc::inner`, `strong`, `dec_strong`,
    `deref`, `clone`, `Option<Rc>::clone`, `RefCell::borrow(_mut)`, the `Ref`/`RefMut` deref and
    drop, `Weak::inner`, `Layout::for_value_raw`, the last `Weak`'s drop) are proved once for
    every payload (`minirust_generic_library` bundles in `Library/BundlesRc.lean`, parameters:
    the payload's fields and the sizes of `T`, `RefCell<T>`, `RcInner<RefCell<T>>`, with size
    hypotheses that `decide` closes for a concrete layout); the `Weak` counters and the
    `Option<Rc>` helpers are payload-independent bundles.
  - *Build runner:* a memory kill by systemd (SIGTERM without a peak) is recognised and retried
    with 1.5× the cap; `--exclude`; while a higher-priority module waits for memory only modules
    of at most 10 min fill the gap.
  - *Left as warnings* (cleaned at the next rebuild of those modules): `simp` arguments the
    batch made unused in `GrowAmortized`, `GrowEmpty`, `VecGrow`; unneeded `try`s in `RcParts`
    (the linter wrongly calls `(simp only [hround]; skip)` in `layoutForValueRc_summary` a no-op).
  - *Not in the batch* (reasons): unfolding `u64Bytes` after every call (`RcDrop` compares the
    node's bytes folded in the next call's side conditions); the 101 hand-written bundle
    preambles and ~100 allocation facts of older modules as `minirust_open` / `minirust_facts`
    (readability only, A7); `LocalAddr` for the three address facts of every statement (A7);
    folders in `Library/` (the bundle commands compare dump paths as written, A7).
  - *Checks after the rebuild:* `check_trusted.sh` ok (51,927 roots), `check_constructs.sh` ok
    (149/149; `scripts/CheckConstructs.lean` no longer names a variable `fn`, a keyword of the
    bundle commands), `tests/minirust` 141/141 agree with `minirun` (no regression from
    `docs/perf/baseline-minirust.json`).
- **Proof-layer batch of 2026-12-18** (every module rebuilt 2026-12-19 with
  `scripts/parallel_build.py`, 2.5 h, no failure; `check_constructs.sh` ok, 152 constructs and
  methods; `tests/minirust` 141/141 agree with `minirun`):
  - *Summaries generic in the payload's type:* `RefCell::new`, `Box::<RcInner<_>>::new`, `Box::leak`
    and `Rc::new` are one summary each for every payload layout (`Library/RefCellNew.lean`,
    `Library/RcNew.lean`, bundles in `Library/BundlesRc.lean`). The executor keeps `Ty.decode`
    and `check_abi_compatibility` of a tuple with a variable field list folded; the hypothesis `TypedBytes ty v bytes` (`Proof/TypedCopy.lean`) rewrites them, and
    `minirust_typed_bytes` proves it for a concrete layout (`Proof/PayloadLayouts.lean`: the node
    types of `rust/rc.rs`). The scoped simp set `Simps.Payload` handles byte lists of variable length.
  - *Allocation freshness:* every allocation summary says that the new block overlaps no live
    allocation of the caller (`Fresh pre ah size`, `Proof/CallHeap.lean`); `minirust_fresh h`
    restates a callee's fact for the caller's own allocations.
  - *Executor:* a store writes its bytes as one list append when their number is symbolic
    (`storeBytes`, `reduceStoreBytes`), `/` and `%` of non-negative terms by literals, `&`, `|`, `^` of
    literals, struct sizes rounded up to their alignment, comparisons stored as `bool`s
    (`Proof/Unfold.lean`), the sign wrap of `i32` fields (`signed32_emod_emod`).
  - *Tactics:* `minirust_open hb hp` (a composed summary's preamble), `minirust_steps_to_block b s`,
    `minirust_return_eq` (a return whose stored integer is another expression of the same value).
  - *Bundles:* `B.ptrs_of_fns` (every function's pointer from the program's function table);
    `uses X` finds `X`'s dump from the module that declares `X`, so a file in any folder can use a
    library bundle.
- **`Weak` and the small `Rc` functions** (C4.3; modules added after the rebuild, nothing below them
  changed): `Rc::downgrade` (`Library/RcDowngrade.lean`), `Weak::upgrade` with its three outcomes (alive,
  value dropped, dangling; `RcUpgrade.lean`), `Weak::clone` and `Option<Weak<_>>`'s `clone`, `as_ref`,
  `unwrap` (`RcWeakClone.lean`; `Option::<&Weak<_>>::unwrap` is `optRcUnwrapRef_summary`),
  `Option::map(Rc::downgrade)` and `Option::and_then(Weak::upgrade)`, `RefMut`'s shared `deref` and
  `mem::drop` of a `RefMut` (`RcMemDrop.lean`); counters in
  `RcWeakCounts.lean`, bundles in `BundlesRcWeak.lean` (new dump `rust/rc4.rs`). Generic in the
  payload. Every bundle a problem calls is matched by the kernel (`minirust_generic_library_in`) in
  the programs of HS0070, HS0075, HS0077, SV0004, SV0024, SV0031, SV0034, SV0037, SV0038 and LS0023.
  - *Drop glue's return place:* programs call drop glue with a dangling zero-sized return place
    (`CallExitZ`). `refDropZ_summary` and `refMutDropZ_summary` (`RcMemDrop.lean`) are the guards'
    drops for those calls; `refDrop_summary` and `refMutDrop_summary` (`RcRef.lean`) assume a return
    slot, which no call of a guard's drop glue has (checked in the 25 `Rc` programs).
- **The drop of `Rc<RefCell<T>>` structures** (C4.3), generic in the node type: `DropRc.lean` has one
  `DropsTo` per function of the glue (an `Rc` that is not the last one, the last one, `Option<Rc<_>>`,
  `Option<Weak<_>>`, a value with 1 to 3 links: `rcGlue`, `valueGlue1`/`2`/`3`) and `mem::drop` of an `Rc`;
  `RcDrop.lean` the drop of any finite tree of handles (`RcDrop`: last handles, shared nodes, `Weak` links),
  by induction without execution, as a change of the counts (`recount`); `RcDropChain.lean` its cases for
  the layouts of the entry lemma (`RcChainAt`, `RcTreeAt`). Bundles: `BundlesRcDrop.lean`, matched by the
  kernel in every translated problem that drops such a node (the list is in `docs/PLAN-VG-SUPPORT.md`).
- **HS0070 end to end** (`vg-tests/HS0070/Proof.lean`, the test of C4.3): `Impl.Correct` of `delete` (a node taken out of a
  doubly linked list with `Weak` back links), from one execution per case (`delete_step`, `delete_some`,
  `delete_none`) over the library's summaries and the generic `Rc` drop, induction over the position, and the entry
  lemma. Check from the adapter's folder of `~/GitHub/c6/verification-gym` with `MEM=18G SECS=8000 scripts/capped.sh
  lake env lean …/vg-tests/HS0070/Proof.lean`: 68 min.
- **Next proof-layer batch (candidates):**
  - done on branch `proof-batch`, waiting for the rebuild: `except_bind_ok`, `except_bind_error`, `except_map_ok` and
    `except_map_error` (`Proof/Unfold.lean`) are not proved by `rfl`, which sent the kernel into a deep recursion in VE0045;
  - done on the same branch: every operation of `Vec` and every collect takes a size up to `2^63 - 8`
    (`<= 9223372036854775800`, was `< 2^62`; AV0055 needs it). The modules about a single object keep `< 2^62`, there the size
    of one type;
  - `is_zero` and `clone` of `vec![x; n]` take a reference to a constant of the program: `RefCallTo` (`Proof/RefCall.lean`)
    states them for a local of the caller only (the address bounds of the globals are in `GlobalsAt`);
  - `refDrop_summary` and `refMutDrop_summary` replaced by the `Z` forms (in `RcRef.lean`);
  - `callFrame2` (`RcWeakCounts.lean`) next to `callFrame1` in `Proof/Drop.lean`;
  - the side-condition rule of `RcWeakClone.lean` (a caller's local allocated after a callee's junk,
    its bytes literal) among `minirust_call_side_ext`'s rules;
  - `RcJoins` and `RcJoins.local_` deleted from `LayoutRc.lean` (unused; `RcJoined` of `LayoutRcJoined.lean` replaces them);
  - `OptRcDropNode` deleted from `BundlesRc.lean` (unused; `DropOptRc` and `DropRc` of `BundlesRcDrop.lean` replace it);
  - `minirust_facts` unfolds `u64Bytes` also inside a fact `(m.set k a)[j]? = …`, where the machine has it folded, so the
    fact does not match (workaround in `DropRc.lean`: `revert` the fact, or name the memory, before it);
  - the bundles of `Library/Bundles.lean` for `Node` and `Tree` that `Library/BundlesBox.lean` replaces
    (`BoxNewNode`, `OptionTakeNode`, `OptionIsSomeNode`, `OptionIsNoneNode`, `OptionAsRefNode`,
    `OptionAsMutNode`, `OptionUnwrapRefNode`, `OptionUnwrapMutNode`, `OptionUnwrapNode`): no proof uses
    them; deleting them makes most of `Library/` stale;
  - `replaceFrame` (`Library/Replace.lean`) is `callFrame2` at block 1;
  - from `vg-tests/HS0070/Proof.lean`: `minirust_split => tacs` (the rest of a long execution as an auxiliary theorem,
    so its term is instantiated and kernel-checked apart: without it the end of `delete_some` needs more than 18 GB);
    Javier, 2026-12-22: moved to the proof layer with the optimisations, or earlier if another proof needs it;
    `hs_walk` (a lookup whose index the stepper wrote in another order than the list of allocations, one cons or
    append at a time by `omega`); `set_next`/`set_prev` (a link written as 8 `List.set` at
    `Int.toNat (a + 24 + o - a) + i - 8 - 8`, which `rfl` does not reduce): the stepper could normalise
    `Int.toNat (a + c - a)` itself.
- **Work during rebuilds** (Javier, 2026-12-16): part of the memory budget goes to
  implementation in a worktree; that work is adapted to the rebuilt
  proof layer afterwards.
- **Next:** A5 items 4-7 (to discuss with Javier first); A6 with the full
  rebuild, `check_trusted.sh`, `check_constructs.sh` and the A/B comparison; A7.

### Previous state (2026-12-08)

On `main`. Heavy commands run through `scripts/capped.sh` (memory cap and time limit, one at a time).
- **Part C: C1-C3 done, C4 next** (`docs/PLAN-VG-SUPPORT.md` header table):
  - C2: `sumSlice_total`, `swapSlice_total` (VE-0185) and `kadane_total` (AV-0046,
    `src/Examples/Slice/Kadane.lean`): every non-empty `xs` whose elements and subarray sums fit in
    `i64` prints a value meeting AV-0046's postcondition. Both calls of `max` use its summary
    (`Slice/KadaneMax.lean`); the loop is two theorems, `kad_loop_step` (one iteration) and
    `kad_loop_exit`, so that each proof term stays small enough to check.
  - C3: HS-0108 `get_next` and AV-0009 BST `search` as total summaries over any list or tree in
    any caller's memory (`Proof/Heap.lean`, `src/Examples/Heap/`; the statement is explained in
    `docs/DECISIONS.md`, 2026-12-08). Whole-program theorems for their drivers wait for C4.
- **Proof layer:** `minirust_split_allocs` accepts any right spine of `::`/`++` ending in a list
  literal (a call inside a loop whose invariant has a symbolic `tail` of allocations);
  `TotallyCorrect.weaken`; lazy `Leads`/`Reaches` targets, the `omega` budget and memo check.
  A/B: no proof slower.
- **Build:** warning-free (`allowNonModules = true` in `lakefile.toml` for Mathlib's module-system
  warning; the linter warnings are fixed in the sources). A full `lake build` with several heavy
  examples stale is OOM-killed at 16 GB (Lake elaborates them in parallel): after a proof-layer
  change, build `Examples.Slice.Kadane` (about 15 min, peak about 12 GB),
  `Examples.Heap.BstSearch` (about 15 min, 9 GB), `Examples.Slice.SumSlice` and
  `Examples.Slice.SwapSlice` one at a time, then `lake build`.
- **Proof workflow on big files:** check with one capped `lake env lean` per batch of edits, with
  the finished theorems replaced by `sorry` to re-check only the end. The live Lean server's
  incremental re-checks of a 2000-line proof are OOM-killed (old and new snapshots together).
- **C4 first findings:** `Box::new(7)` followed by `print` translates to 80 MiniRust functions,
  all reachable from `main` (allocation, panic and unwind paths). `Machine.init` cost grows
  quickly with the number of functions (`docs/PERFORMANCE.md`: 48 functions take about 100 s),
  so C4 starts by measuring init at 80-90 functions.
- **Next:**
  1. C4: library summaries (`exchange_malloc`, the allocator shims, `drop_in_place<Box<T>>`,
     `RawVec` growth, the copy loops), with steps and time of `Box::new`/`Vec::push` with and
     without them; then whole-program theorems for the `get_next` and `search` drivers.
  2. A5 items 4-7 (after spec gap S1), A6 (final re-export, coverage, catalog), A7 (cleanup and
     documentation review), and at the end the question to Javier on optimisations vs general
     proof enablers (plan, A7).

### Earlier state (2026-12-05, session 12)

On `main`. Heavy commands run through `scripts/capped.sh` (memory cap and time limit, one at a time).
- **Plan C2: two examples over slices of any length, both total and partial**
  (`src/Examples/Slice/`):
  - `sumSlice_total`: `sum` over `static INPUT: &[i64]`, every `xs` including `[]`; prints the
    wrapping sum.
  - `swapSlice_total`: VerificationGym's VE-0185 `swap`, translated as its algorithm (both
    elements read, then both written). Holds for any `xs` and any `i`, `j` in bounds. The
    postcondition is on the slice's final contents by global ID (`globalData m ⟨1⟩ =
    i64Data ((xs.set i xs[j]).set j xs[i])`).
  - General lemmas are in `Proof/Slice.lean` (element load/store `i64Data_load`/`i64Data_set`,
    a symbolic-length global's initial store, `globalData`). `TotallyCorrect.partialCorrect`
    (`Proof/Total.lean`) gives each partial version.
- **Translation rule (Javier):** VerificationGym translations follow the original algorithm
  first, idiomatic second (`docs/VERIFICATIONGYM-KICKOFF.md`). The batch in
  `~/GitHub/verification-gym/translations/rust/` was written idiomatically and needs a fidelity
  review there (e.g. its VE0185 uses `arr.swap`).
- **Proof performance** (`docs/PERFORMANCE.md`, all measured with no proof slower):
  - signed integer loads decode in one rewrite (`Proof/SignedDecode.lean`);
  - `gen_picks` no longer uses `revert`;
  - `allocHint` stays folded.
  - Still open: `Machine.init` with many functions (about N^2.5). `slice::swap` through
    `ptr::swap` has 48 functions with debug `ub_checks`, and its init does not finish.
  - A run stopped by a limit now leaves its profile in `MINIRUST_PROFILE_FILE` (exec start
    lines, per-answer `gen_picks` lines, slow `omega` calls).
- **Plan:** step A7 (cleanup and documentation review, after A6) added at Javier's request.
- **Next:**
  1. C2's Kadane example.
  2. C3 (heap predicate for `Box` lists and trees), C4 (library summaries); these will need init
     with many functions (see the open item above).
  3. A5: the remaining features, items 1-7 in the plan's order (and spec gap S1 before items
     4-7), after part C (Javier).
  4. The final re-evaluation (A6), then A7.

### Earlier state (2026-12-05, session 11)

On `main` only (Javier: one session per checkout; the earlier `vg-support`, `minimize-patches`
and `upstream-bugs` branches are merged and deleted). Plan: `docs/PLAN-VG-SUPPORT.md` (its header
has the status of every part).
- **Done:** the re-exports of miri, rustc-mir-opt, rustc-ui and miri-test-libstd with patches
  01-10 (committed, interp not re-run yet); exporters record the patches in
  `build/minimize-src/.patches-applied`; part A (patches 11-13) and bug M14 (patch 14), each
  verified with `export_minirust_tests.py --verify` (141/141, interp 141/141); VerificationGym's
  batch now translates and stops normally 10/10; part B (total correctness), full build,
  `check_trusted.sh` (1911 roots), `check_constructs.sh` ok; upstream texts and branches for
  A1-A4 and M14.
- **In progress:** part C pilot, `sum` over a slice of any length
  (`src/Examples/rust/sum_slice.rs`; scratch proof in `build/vg-wip/lean/SumSlice.lean`): init with
  a symbolic input, the prefix, the loop invariant `SumInv` and the loop entry are proved; the
  loop body is being executed (element loads work).
- **Next:** finish the pilot (iteration, exit, then total version), move it to
  `src/Examples/Slice/` with the lemmas in `src/MiniRustLean/Proof/Slice.lean`; C3, C4; then the
  final re-evaluation (step 5 of Javier's instructions: re-export everything with patches 01-14,
  coverage, catalog, box-custom-alloc-dangling-ptr under M5, docs).
- Rules (Javier, 2026-12-05): patches 01-10 mirror upstream PRs, never edited; new patches go into
  `patches/minimize` only when ready for every export (develop under `build/vg-wip`,
  `build/minimize-dev`); keep `build/coverage-before-patches.json` and
  `build/FEATURES-before-patches.md`.

### Earlier state (2026-12-04, session 10)

Branch `feature-filter` (not merged yet). No Lean source changed: suites and proofs are as in
session 9.
- **Feature catalog and pre-filter (Javier's item 1):**
  - `tools/mir-census` (a rustc driver) records what each test reaches in MIR, std included,
    independently of `minimize`.
  - `docs/features.toml` is the catalog: 18 supported and 35 unsupported features, each with
    scope, cause (spec / minimize / out-of-scope / census) and the census facts that select it.
  - `scripts/feature_filter.py` runs the census on every suite with each exporter's own command
    (about 1 hour), writes `tests/<suite>/features.json`, and generates `docs/FEATURES.md`:
    per-feature impact per suite, the sole-blocker counts, a greedy unblock order and the
    cross-check with `minimize`.
  - `docs/COVERAGE.md` has a "Feature filter" section.
- **Results:** the filter and `minimize` agree on 8,385 of 8,394 tests: 0 filtered but
  translated; 5 pass the filter but fail in `minimize` (2 out of memory, 3 new bugs).
  Unblock order: 13 `minimize` gaps plus floats (spec) would unblock 4,702 of the 6,351
  filtered tests. Bit-manipulation intrinsics alone unblock 3,085 once std's allocator, the
  memory and hint intrinsics, slice patterns, fn pointers in constants and Miri's extern
  functions are done. Only floats, coroutines and thread-locals are gaps of the spec itself.
- **Upstream bugs, `docs/UPSTREAM-BUGS.md`:** 10 confirmed and 3 suspected bugs, all in
  `minimize`, each with evidence, cause and fix. Open semantic questions (MiniRust vs Miri) are
  listed separately. No bug found in the spec, `minirun` or Miri.
- **Prompts for two new sessions:**
  - `docs/MINIRUST-UPSTREAM-KICKOFF.md`: survey minirust/minirust's issues, clone it into
    `~/GitHub/minirust`, reproduce on master, draft issues and PRs for Javier's approval.
  - `docs/VERIFICATIONGYM-KICKOFF.md` (Javier's item 2): the language-agnostic `{Q} s {P}`
    API with one adapter per interpreter, checked against C, Rust, Python and JavaScript
    before any adapter; idiomatic Rust translations, never adapted to the interpreter. Work on
    branch `javier` of verification-gym, created from `joao`.
- **Follow-ups:**
  - Found by the census, fixed in our libstd exporter:
    - 8 `alloctests/fmt/*` roots are rejected by `fmt.rs`'s own `#![deny(warnings)]`
      (`dead_code` in a one-test root). `minimize` hid this by failing first. The fix is
      `--cap-lints=allow` in `BASE_FLAGS`; the census is re-run with it, while their
      `minimize` results stay from the last export.
    - The one `#[bench]` (`alloctests/alloc_test/alloc_owned_small`) cannot be called without
      libtest's harness. The exporter now skips benches with a reason; the manifest entry is
      patched to match, and the libstd suite has been re-run (369/369 agree).
  - Merge `feature-filter` into main after Javier's review.

### Earlier state (2026-12-04, session 9)

Nothing in the plan was open; Javier approved three items (branch `deliverable-audit`, merged
into main). No Lean source changed, so suites, proofs and `check_trusted.sh` are as in session 8.
- **Spec-lemma audit** (full deliverable, "every spec construct has a spec lemma"; rule 8):
  `scripts/check_constructs.sh` (`scripts/CheckConstructs.lean`) puts every constructor of
  the statements, terminators, value/place/argument expressions, constants, operators,
  intrinsics and types (`Ty.decode`, `Ty.layout`) into its evaluation function, and every
  method of both `Memory` instances, and checks that `simp only [minirust_unfold]` reduces it:
  **149/149**, nothing to add. It fails when an equation is removed from the set (tried).
  `docs/DECISIONS.md` 2026-12-04.
- **README** rewritten: status, all six suites with their numbers, the full module-to-spec map
  (well-formedness, locks, Tree Borrows, the proof layer).
- **Javier's answers (later the same day):** `unsupported` removed from `Outcome`, the runner
  and the report (an unparseable machine flag is now an `import-error`); `export_minirust_tests.py`
  installs `specr-transpile` with the pinned nightly; layout and the nondeterminism policy
  accepted; concurrency proofs deferred. Full build, `check_trusted.sh` (1878 roots),
  `check_constructs.sh` (149/149) ok; all six suites rerun: every number as before.
- **`vcgen` dropped** (Javier, question 7): the `vcgen`-only lemmas removed from `Proof/WP.lean`
  (full build ok, `check_trusted.sh` ok, 1879 roots). Question 9: no automatic summaries.
- **Open question 7 (WP layer), measured:** `vcgen` inside `print42_spec` (unfolding
  `Machine.step` and the evaluation functions) leaves the deadlock branch (closed) and the whole
  step as one raw monadic VC that the symbolic executor does not take. `vcgen` does the monadic
  glue, not the execution of a program. No example changed; options in question 7.
- **Step cost of long programs, measured** (`docs/PERFORMANCE.md`, "Step cost in long
  programs"): in `trait_object` a step costs 0.9 s with 20–39 allocations and 2.1 s with
  120–139, the same step kinds doubling; call depth matters little. Two general fixes measured
  without effect and not kept: replacing dead allocations' data by variables (the goal is a DAG,
  dead bytes are shared with live ones) and one-step list indexing (−5%). The same lemmas fire
  equally often early and late: the growth is `simp`'s cost per visit on a bigger machine. The
  structural fix is to run callees on a small machine, i.e. function summaries applied
  automatically (Next, 1d).

### Earlier state (2026-12-04, session 8)

**`int2ptr` ported (branch `int2ptr`)**, with the angelic `predict` as Javier chose
(`docs/DECISIONS.md` 2026-12-04): the oracle's `predict` stream in the one `interp`, the angelic
meaning on top (`Proof/Angelic.lean`: `AngelicRun`, `AngelicPartialCorrect`). No semantic gap of
the spec is left (`docs/DEVIATIONS.md`).
- Suites: nothing `unsupported` anywhere any more. The 53 tests that reach `int2ptr` have no
  `minirun` reference (libspecr's `predict` is unimplemented): new category `no-reference`,
  compared with the suite's expectation only, 43/53 match (the rest: Stacked Borrows tests,
  one test Miri does not support, rustc precondition checks MiniRust reports as UB).
  interp = suite: miri 180 → 218, rustc-ui 947 → 951, mir-opt 172 → 173. Agreement with
  `minirun` unchanged everywhere; no test stopped agreeing.
- Proof side: `run'_predict`, `minirust_step` splits on a prediction; example `int2ptr_spec`
  (16th example proof). Fixed on the way: two proofs of the same program in one file could
  deadlock on `minirust_exec`'s global lock; the `omega` state is now per thread and the lock is
  gone (15 common example proofs 644.9 → 593.3 s, same-session A/B).
- Gate: full build ok, `check_trusted.sh` ok (1882 roots).
- Open question 2 is answered (angelic oracle).

### Earlier state (2026-12-03, session 7)

**Function summaries (the last item, Javier): done on branch `function-summaries`**
(`docs/DECISIONS.md` 2026-12-03, "Function summaries"). `Leads` is partial correctness up to a
target, with the call rule `Leads.bind`; `Proof/Call.lean` has the summary vocabulary
(`soloMachine`, `RetSlot`, `CallExit`) and the tactics `minirust_call`, `minirust_return`,
`minirust_no_leak` (plus `minirust_split_allocs` in `Proof/Tactic.lean`). Two new example proofs:
- `sumTo_spec` (`Triples/SumTo.lean`, recursive `sum_to`): the summary `sumTo_summary` by
  induction, the hypothesis applied at the recursive call; `main` prints `n (n + 1) / 2` for
  every `n` without overflow.
- `maxTwice_spec` (`Triples/MaxTwice.lean`): `max_summary` proved once, used at both calls of
  `max(max(a, b), c)`; 34 s against 84 s by plain symbolic execution through both calls.
- Gate: full `lake build` ok (15 example proofs; the 13 old ones unchanged), `check_trusted.sh`
  ok (1766 roots). The interpreter did not change, so the suites did not either.
- Scope (smallest that keeps the options open): one thread, basic memory model, callees that do
  not stop the program, return place a whole local of the caller.

### Earlier state (2026-12-03, session 6)

**Step 7 (Tree Borrows): done, merged into main 2026-12-03 (branch `step7-tree-borrows`, fast-forward).** The memory model is
generic, as in the spec (`docs/DECISIONS.md` 2026-12-03, Javier): `class Memory` in
`Mem/Memory.lean`, the basic model and Tree Borrows (`Mem/TreeBorrows/`) as instances, `interp M
params`. The harness runs `--minirust-tree-borrows[-implicit-writes]` on the Tree Borrows model.
- Suites: **minirust 141/141 agree** (was 89, plus the 52 Tree Borrows tests); **miri 254/298**
  (was 217; the 44 left are `int2ptr`); minitest 343/343 non-skipped (was 341 + 2
  nondeterministic); rustc-ui and rustc-mir-opt unchanged. 0 real disagreements anywhere.
- The test oracle now schedules threads round-robin (the hint of `Machine::step`'s `pick`; no
  semantic change): four spin-waiting Tree Borrows tests ran out of fuel before. Side effect:
  interp finds the race in all five racy minitest `data_race` programs (each asserts
  `has_data_race`); the minitest exporter now runs `minirun` 32 times on such programs, as
  minitest does, and records its other results (`reference_alternatives`).
- Proof side: `Proof/TreeBorrows.lean` puts the Tree Borrows definitions and its instance's
  methods (one equation each) in `minirust_unfold`, and the lemmas they need in
  `minirust_simps`. Example `frozenWrite_spec` (13th example proof, 15 s): UB under Tree Borrows.
- `tests/miri-test-libstd` exported (the sixth and last suite): one program per `#[test]` of
  coretests/alloctests, 369 of 3369 translated; `interp` = `minirun` = libtest's expectation on
  all 369.
- Measured on the generic basic model before Tree Borrows: example proofs +0.7%, probe +5.3%
  wall (`docs/DECISIONS.md` 2026-12-03).
- Gate before the merge: suites against the results before Tree Borrows (no test stopped
  agreeing; minirust also against `docs/perf/baseline-minirust.json`: 86 → 141), full build,
  `check_trusted.sh` ok (1576 roots, both memory instances among them), the 12 basic-model
  proofs 426.2 s vs 436.7 s before (`docs/perf/HISTORY.md`).

### Earlier state (2026-12-02, session 5)

**Plan steps 1–4: done; step 5 done except `int2ptr` (open question 2); step 6 (wider corpora)
in progress (branch `step6`, merged into main 2026-12-02):** five suites exported and run (table under "Pass rates",
`interp` disagrees with `minirun` nowhere), and the proof side probed on suite programs (below).
The step sections further down are kept as history.

Step 1 (unchanged): spec port in `src/MiniRustLean/` (single-threaded, basic memory model; not
ported: `check_wf`, threads/locks/atomics, `int2ptr`, Tree Borrows, see `docs/DEVIATIONS.md`);
one `interp` (fuel, explicit oracle, `Outcome` = `TerminationInfo` +
`outOfFuel`/`noBehavior`/`unsupported`/`specPanic`); JSON importer; `minirust_program` elaborator.

Step 2 (unchanged; design in `docs/DECISIONS.md` 2026-11-29/30): step logic `Exec`/`Leads` with the
loop rule `Exec.of_cycle`; `Std.Do` `WP` instance proved adequate (`Proof/WP.lean`); lazy symbolic
execution tactics. Five triples (`src/Examples/Triples/`), CPU time of `lake build` on an idle
machine: `print42_spec` 107 s, `uncheckedAdd_spec` 173 s, `checkedAdd_spec` 289 s, `max_spec`
456 s, `count_spec` (loop) 790 s.

Step 3 (closed 2026-12-01; `docs/DECISIONS.md` 2026-12-01):
- The exporter stores `minirun`'s result and wall time per test as `reference`
  (`--reference-only` refreshes it without re-exporting).
- `lake exe minirust-lean test` runs each test in a child process with `--timeout`/`--jobs`
  (category `timeout`), and imports even the tests with unsupported machine flags.
- `scripts/coverage_report.py` adds interp vs minirun wall time.
- `tests/minirust`: **86 agree, 0 disagree, 55 unsupported (52 Tree Borrows, 3 threads/locks/
  atomics), 0 import errors**. interp import + run 0.8 s vs minirun 3.6 s (89 tests, 16 jobs);
  interp's process wall time is 5.2 s because of a ~20 ms start-up per test.

### First milestone (`docs/BRIEF.md`, Definition of done)

- [x] The importer accepts all 141 programs (the runner imports every one, 0 `import-error`).
- [x] `interp` = `minirun` on outcome and stdout on all 86 tests with implemented features; the
  other 55 are `unsupported` with the feature named.
- [x] Three triples, one with a loop (the WP layer is the step logic, Javier 2026-12-04): seven, three with a loop (`count_spec`, `factorial_spec`,
  `fibonacci_spec`). They are proved with
  the step logic (`Exec`/`Leads`), which is proved sound against `interp`. The `Std.Do` WP
  instance is proved adequate and `Leads.of_triple` connects it; `vcgen` is not used (dropped
  2026-12-04, question 7).
- [x] Trusted base: `scripts/check_trusted.sh` ok (961 roots; `propext`, `Quot.sound`,
  `Classical.choice` only; no `sorry`/`native_decide`; no `partial def` under `interp`).

### Step 6 (wider corpora): status (2026-12-02, branch `step6`)

- `tests/miri` exported and committed (`scripts/export_miri_tests.py`, `tests/miri/README.md`;
  decisions of 2026-12-02 in `docs/DECISIONS.md`): 1196 cases, 164 skipped (`-dep` suites,
  target gates), **298 of 1032 translated** (28.9%; `translation_cause` ranks `minimize`'s gaps:
  unsized types, `cttz_nonzero`, `__rust_alloc` and friends, `CopyNonOverlapping`, floats, …).
- `minirun` = Miri on 180/298; every mismatch classified (`mismatch_class`): 47 aliasing model,
  44 `minirun` crashes (libspecr `predict` = int2ptr), 15 MiniRust semantics, 8 Miri flags that
  disable a check, 4 `minimize` bugs (ill-formed).
- **`interp` = `minirun` on 217/298, 0 disagree, 81 unsupported** (67 Tree Borrows, 14 int2ptr).
  The first run had 19 disagreements, all fixed: the exact Rust `{:?}` of types in the
  `typed_load` UB message (also fixes minitest's one disagreement), test-oracle addresses spread
  like `minirun`'s random ones (`allocHint`), the ill-formed message, and `minirun`'s own
  randomness (10 runs per test, any of its results counts).
- Gate: minirust 89 agree; minitest 341 agree, 0 disagree; proofs build (bench 481.7 s);
  `check_trusted.sh` ok; run time unchanged.
- `tests/rustc-ui` exported (`scripts/export_rustc_ui_tests.py`; adaptation rules in
  `tests/rustc-ui/README.md`, `docs/DECISIONS.md` 2026-12-02): 4177 run cases, 602 skipped,
  **1021 of 3575 translated**; expectation = the native binary (outcome + stdout); `minirun` =
  native on 946 (52 of the rest: UB that rustc's run-time checks turn into a panic). **`interp` =
  `minirun` on 1012/1021**, 8 unsupported (int2ptr), 0 real disagreements (`long-while` has no
  `minirun` reference: > 1 h in `minirun`, 30 s in `interp`).
- `tests/rustc-mir-opt` exported (`scripts/export_mir_opt_tests.py`): 273 cases, **183 of 268
  translated**; **`interp` = `minirun` on 177/183**, 1 unsupported, 5 non-terminating programs
  (`out-of-fuel`; `minirun` times out too).
- Shared exporter code in `scripts/exportlib.py`; `scripts/construct_census.py` counts which
  constructs the translated programs use; `scripts/proof_probe.py` tries to prove `minirun`'s
  result for sample programs by symbolic execution (what the proof layer needs next).
- **Proof probe on suite programs** (`docs/DECISIONS.md` 2026-12-02, "Proof priorities from the
  suites"): for 55 agreeing programs from minirust, miri, rustc-ui and rustc-mir-opt (40 from
  the smaller half by size, 15 from the larger half), the theorem "every run with any oracle
  and fuel ends with `minirun`'s outcome and stdout", tried by plain `minirust_init; repeat'
  minirust_step`. First run: 50 of 55 proved. Fixed with general changes only: `minirust_init`
  branches like a step (globals with alignment > 1); `Int.land'` masks
  (`addr & (align - 1)` = `addr % align`, simproc `reduceIntLandMask`); `minirust_contra`
  closes branches with a contradictory small hypothesis; 15 general lemmas in
  `minirust_simps` (bytes, options, lists). **Now 53 of 55 prove**: 40/40 small (4–45 s each,
  561 s in all), 13/15 large (10–326 s; `two_pointers`, 121 steps, 326 s). Open: `locks`
  (after a spawn the scheduler's pick of a thread needs a rule over all interleavings) and
  `trait_object` (a `dyn` call; no result in 20 min). Example proofs: 12/12 build, no slower.
- **Where proof time goes** (census of the 1836 agreeing programs + probe profiles): the
  constructs in most programs are also the most expensive steps: `Call` (83% of programs),
  `Return`, `StorageLive`/`StorageDead`, `Assign Load`, with unwind blocks (`Catch` 82%,
  `Cleanup` 46%) and `Validate` (34%). A step costs 0.9 s on average below 1000 goal nodes and
  1.2 s above (p90 1.5 s / 2.2 s): the cost grows with the machine state, which keeps every
  allocation (also dead ones) and every frame's locals in the goal.

### Step 4: the remaining large optimisations (2026-12-02, later)

All 12 example proofs (`scripts/bench_proofs.py --jobs 4`, sum of wall times): **1145 s → ~490 s**.
The main change: `simp` was still simplifying unevaluated continuations generically (a
congruence lemma is ignored when the first computation does not change); the `lazyBindK` /
`lazyCatchK` simprocs stop that (1086 → 576 s). Also: `forIn`/`mapM` one element at a time,
an `omega` memo across steps, and only the hypotheses `omega` does not decide as `simp` rewrite
rules. `interp`: integer bounds without big-number remainders (`@[csimp]`, found with `perf`),
`fib_iter_1e5` 10.1 → 8.2 s, `loop_1e6` 85 → 72 s. Details and what was measured without
effect: `docs/PERFORMANCE.md`, "Lazy continuations, loops, `omega` memo, hypotheses" and 4.4.

### Step 4 addendum: benchmark set and `max3_spec` (2026-12-02)

Five new examples, each proved for **all `i32` inputs**, by symbolic execution only
(`src/Examples/Triples/`, programs in `rust/`):
- `max3_spec` (Javier's example): `max_3(a, b, c)` with `if`s returns a value `≥` each
  parameter and equal to one of them (three paths, split on the stored comparisons).
- `swap_spec` (`&mut` references), `point_spec` (a struct by value), `option_spec` (`match` on
  `Option<i32>`), `heap_spec` (`allocate`/`deallocate`, no leak): the step-4 benchmark set.
They exposed five general gaps of the proof layer, all fixed (`docs/PERFORMANCE.md`,
"Benchmark set"). `minirust_program … abstracting` takes several constants. Full build,
`check_trusted.sh` (1349 roots) and the per-test gate ok.

### Step 3 addendum: proofs over a program's input (2026-12-01)

Two new examples, proved for **every input whose result fits in a `u64`** (Javier's request):
- `factorial_spec` (`src/Examples/Triples/Factorial.lean`, `rust/factorial.rs`, iterative): for
  all `0 ≤ n ≤ 20`, `print(factorial(n))` stops normally and prints `n!`. `lake build`: 3156 s CPU.
- `fibonacci_spec` (`Fibonacci.lean`, `rust/fibonacci.rs`, dynamic programming keeping the last
  two values): for all `0 ≤ n ≤ 93`, it prints `fib n` (`lake build`: 7178 s CPU). The bound is exact: the loop never
  computes past `fib n` (`fibonacci(94)` aborts on overflow; `minirun` and `interp` agree).
Both quantify over `n` via `minirust_program … abstracting k as x` (the program with `main`'s
constant replaced by `n`), use the loop rule with invariants stated through `u64Bytes`, and need
the new `reduceIntByteRecompose` simproc (decoding an arbitrary `u64`). Both set
`Elab.async false` until the proof layer's lock lands (step 4): the `omega` simprocs' global
state broke under parallel elaboration. Decisions of 2026-12-01 in `docs/DECISIONS.md`.

### Step 4 (performance): status (2026-12-02)

Diagnosis and plan: `docs/PERFORMANCE.md`; run time: `docs/perf/RUNTIME.md`; decisions of
2026-12-01/02 in `docs/DECISIONS.md`. Done:
- 4.0: regression gate (`scripts/compare_results.py`, `docs/perf/baseline-minirust.json`),
  `minirust.profileSteps`/`collectSimp`/`fullSimp`, run-time benchmarks (`tests/bench`).
- `Std.Do` → `Std.WP` port of the WP bridge (`vcgen` evaluated: not competitive as the symbolic
  executor; it does not reduce on concrete program data).
- 4.1: curated simp set `minirust_simps` (~280 lemmas), `simp only`.
- 4.2 (first part): `step_run'_single`, the fixed part of `Machine.step` for one thread.
- A lock around `minirust_exec`; `omega`-decided `=` simprocs; `omega` gets only the arithmetic
  facts connected to the comparison (it was ~58% of a step in loop states).
- 4.2 (second part, 2026-12-02): per-statement step lemmas for `StorageLive`/`StorageDead`
  (`stepBody_storageLive_fresh`/`_live`, `stepBody_storageDead_live`/`_dead`, `Proof/Step.lean`),
  applied by `rw` with `rfl` side conditions in `minirust_exec`: a storage step 5.1 s → 0.3 s.
  `lake build`: `factorial` 666 → 364 s, `fibonacci` 1272 → 609 s. Then `stepBody_stmt` (any
  statement) and `stepBody_terminator`: `print42` 19 s, `uncheckedAdd` 46 s, `checkedAdd` 76 s,
  `max` 79 s, `count` 112 s, `factorial` 229 s, `fibonacci` 410 s.
- Run time (4.4, B1/B2): memory updated in place through proved `@[csimp]` replacements; O(1)
  allocation hint. An 8000-iteration loop 65 s → 9.6 s; the cheaper hint also helps proofs.

`lake build` per proof (s), end of step 3 → now: `print42` 163 → 45, `uncheckedAdd` 254 → 96,
`checkedAdd` 411 → 135, `max` 630 → 179, `count` 1062 → 327, `factorial` 3156 → 524,
`fibonacci` 7178 → 954 (3.2–7.5×). `check_trusted.sh` ok; per-test gate unchanged (86 agree).

Open: the cost of allocation steps in loop states (a `StorageLive` step ~14 s: the symbolic
`pick` and its validity predicate over the allocation list), typed lemmas for `u64` values held as
bytes, and B3 (the spec's overlap scan; needs a cached field visible in proofs, Javier to decide).

### Step 5 (faithful spec coverage): status (2026-12-02)

Developed in parallel with step 4 (Javier's request, branch `step5`), rebased onto it.
- `tests/minitest` exported (`scripts/export_minitest_tests.py`, `patches/minitest-export.patch`):
  344 assertions from 341 tests; duplicates merged on the canonical program (maps sorted), so
  the IDs are stable across exports. New harness category `nondeterministic` (a test whose
  repeated runs print different output, e.g. `concurrency/arbitrary_order`); `minirun` crashes
  (the `#[should_panic]` test `align/impossible_align`) are `skipped`.
- `check_wf` ported (`Lang/WellFormed.lean`, all of `well-formed.md`), run by `Machine.init`.
  Proofs get it from the `name.check_wf_eq` lemma `minirust_program` generates
  (`docs/DECISIONS.md` 2026-12-02); all example proofs build unchanged.
- minitest: **277 agree, 1 disagree** (`loading_uninhabited_enum_is_ub`: the type in the UB
  message, `docs/DEVIATIONS.md`), 1 nondeterministic, **64 unsupported** (threads, locks,
  atomics), 1 skipped. minirust unchanged (86 agree). `check_trusted.sh` ok.
- Threads, locks and atomics ported (`Spawn`, `Join`, `Lock`, the atomic intrinsics):
  minitest **339 agree**, 1 disagree (above), 3 nondeterministic (repeated-run assertions),
  0 unsupported, 1 skipped; minirust **89 agree**, 52 unsupported (all Tree Borrows).
  `int2ptr` stays unsupported (Javier, 2026-12-02).
- The new intrinsic helpers are in `minirust_unfold` (rule 8); full build and `check_trusted.sh` ok.

## Next (in order)

0. **VerificationGym support (Javier, 2026-12-05: the priority now).** Plan for review:
   `docs/PLAN-VG-SUPPORT.md` (part A: `minimize` provides the allocator shims and the memory,
   hint and bit intrinsics; part B: total correctness; part C: proofs over heap data of any
   size). Not started: waiting for Javier's go on its four questions.

1. **Proof side (main focus), from the probe** (`scripts/proof_probe.py`, priorities in
   `docs/DECISIONS.md` 2026-12-02):
   a. Step cost. **Done 2026-12-03 (branch `step6-proof`):** `omega` gets facts by shared atoms,
      with the facts' atoms cached and a shape memo; byte recomposition by lemmas; list-literal
      dsimprocs; the step lemma chosen by statement kind (`docs/perf/HISTORY.md`). Largest probed
      proof `two_pointers` 326 → 213 s; probe samples 561 → 436 s (40 small) and 1027 → 754 s
      (13 large), nothing lost; example proofs −13% and −12% in two same-time A/Bs.
      **Long programs (2026-12-03):** most of a long proof was outside the steps' `simp`
      (`trait_object`, 324 steps: 529 s of 2038 s). Fixed generally: `minirust_run`
      (checkpoint theorem every 24 steps; the kernel's check of one deeply nested term grew
      faster than the run) and close attempts only around the hypotheses a step adds
      (`docs/DECISIONS.md` 2026-12-03). `trait_object` 2038 → 763 s; probe samples 40/40 in
      436 → 408 s and **14/15** in 754 → 598 s on the 13 common ones (`trait_object` now within
      the limit: 786 s; only `locks`, threads, fails); example proofs −4%.
      **Left:** the steps' `simp` is now ~60% of a long proof (1–5 s per step on a 1500–2400-node
      goal, `Call`, `Assign AddrOf`, `Assign Load` the dearest, growing with the state), kernel
      ~17%. Function summaries (reusing a proved callee at each call) are deferred to the end
      (Javier, 2026-12-03).
   b. Thread scheduling: deferred. The brief puts "concurrency beyond what MiniRust's
      single-thread tests need" out of scope (`docs/BRIEF.md`, Scope); the options are kept in
      open question 8 for when it comes back.
   c. ~~`dyn` calls~~: no special cost; `trait_object` proves, see a.
   d. Last, after everything else (Javier): function summaries. **Done 2026-12-03** (branch
      `function-summaries`, `docs/DECISIONS.md` 2026-12-03).
      Possible follow-ups, if a program needs them: summaries for callees that stop the program
      (UB, panic), under Tree Borrows, or with a return place inside a local; applying them in
      the probe's long programs (`scripts/proof_probe.py`) to cut their step cost.
      **Measured 2026-12-04:** that last one is where long proofs would gain (step cost doubles
      with the machine's size; nothing cheaper helped). Done by hand it needs a stated summary per
      callee; for the probe it would have to be automatic: at a `Call`, prove the callee's run on
      a machine whose caller frames and allocations are variables (its result found by the
      execution), then apply it with `minirust_call`. Missing for that: callees that read or write
      the caller's memory through pointer arguments (every `&self`/`&mut` method, e.g. in
      `trait_object`), which today's summaries do not cover. Not done: at most ~2× on long
      programs (question 9, answered).
   Rerun the probe after each change; a program that stops proving is a regression.
2. **Step 6 leftovers:** none. `tests/miri-test-libstd` exported 2026-12-03
   (`scripts/export_libstd_tests.py`, `docs/DECISIONS.md` 2026-12-03): 3766 tests, 369
   translated, `interp` = `minirun` = expectation on all 369. `step6` was fast-forwarded into main on 2026-12-02 after the gate
   (minirust 89 agree vs baseline 86, minitest 341/0 disagree, `check_trusted.sh` ok, all 12
   proofs build, +2.4% proof time in a same-time A/B; `docs/perf/HISTORY.md`). `step6-proof`
   (the step-cost round) was fast-forwarded into main on 2026-12-03 after the gate (minirust
   89 agree vs baseline 86, `check_trusted.sh` ok, 12 proofs −13% in a same-time A/B, probe
   samples 53/55 as before).
3. Step 5: done, `int2ptr` included (2026-12-04, angelic `predict`). Tree Borrows (step 7): done
   (2026-12-03).
4. Function summaries: done (2026-12-03); `int2ptr`: done (2026-12-04); spec-lemma audit and
   README: done (2026-12-04). Questions 7 and 9 answered (2026-12-04): `vcgen`
   dropped; no automatic summaries. Questions 1, 3, 5, 6 answered and done, 8 deferred
   (2026-12-04). No open question left. The most common `minimize` gaps across the suites (`cttz_nonzero`,
   `compare_bytes`, `miri_promise_symbolic_alignment`, `is_val_statically_known`, unsized
   types, floats, `__rust_dealloc`) are MiniRust's, not ours.

## Open questions for Javier

1. ~~**`src/` layout.**~~ Answered 2026-12-04 (Javier): the layout is OK.
2. ~~**Invalid oracle answers and `int2ptr`.**~~ Answered 2026-12-04: angelic oracle
   (`docs/DECISIONS.md`).
3. ~~**`unsupported` outcome.**~~ Answered 2026-12-04 (Javier): removed (nothing raised it any
   more): from `Outcome`, the runner and the coverage report.
4. ~~Well-formedness deferred to step 5~~: ported (2026-12-02).
5. ~~**Thread scheduling and addresses in tests.**~~ Answered 2026-12-04 (Javier): the current
   policy is accepted (`minirun` run several times, any of its results counts; repeated-run
   assertions record all its results; output that varies between runs is `nondeterministic`).
6. ~~**specr-transpile install.**~~ Answered 2026-12-04 (Javier): `export_minirust_tests.py`
   installs it with the pinned nightly (as the minitest exporter already did).
7. ~~**WP layer in the milestone.**~~ Answered 2026-12-04 (Javier): `vcgen` dropped, option (a):
   the step logic plus the `Std.WP` adequacy theorem (`docs/DECISIONS.md`).
8. **Proofs of concurrent programs.** Deferred (Javier, 2026-12-04): revisit if the
   VerificationGym benchmark runs into it. Options recorded: (a) split on the scheduler's pick
   only, for tiny tests; (b) partial-order reduction, splitting only at synchronisation points
   (closest to the current tactics, keeps proofs automatic); (c) rely-guarantee / Owicki–Gries
   over the step logic.
9. ~~**Automatic summaries for long proofs.**~~ Answered 2026-12-04: only if the gain is big;
   estimated at most ~2× on long programs' steps, so not done (`docs/DECISIONS.md`).

## Environment (2026-12-01: x86_64 Linux under WSL, 16 cores; 2026-11-28: arm64 macOS)

- `elan` 4.2.3, Lean 4.36.0; Mathlib cache from `lake exe cache get`.
- `setup_toolchain.py`: ok. `PINS.toml` hashes are for x86_64 Linux; on other hosts the
  script checks only the commit.
- `export_minirust_tests.py --verify`: ok (141/141, `minirun` agrees 141/141) after installing
  specr-transpile with the nightly (question 6).
- `scripts/minimize.sh` now also sets `DYLD_LIBRARY_PATH` (it did not work on macOS).
- Re-exporting changes the JSON even as values (minimize numbers locals/blocks in hash order);
  the committed exports were kept; docs corrected.

## Pass rates

_From `docs/COVERAGE.md` (regenerate with `python3 -I scripts/coverage_report.py`)._

| Suite | Translated by minimize | minirun = suite expectation | interp = minirun (agreement) | interp = suite expectation |
| --- | --- | --- | --- | --- |
| minirust | 141/141 | 141/141 | 141/141 (0 disagree, 0 unsupported, 0 import errors) | 141/141 |
| minitest | 344/344 | 333/333 | 343/344 (0 disagree, 0 nondeterministic, 1 skipped) | 333/344 |
| miri | 573/1032 (164 skipped) | 390/573 | 504/573 (0 disagree, 67 no-reference: `minirun` crashes on int2ptr or times out, 2 nondeterministic) | 448/573 |
| rustc-ui | 2379/3575 (602 skipped) | 2221/2379 | 2362/2379 (0 disagree, 14 no-reference, 3 out-of-fuel) | 2231/2379 |
| rustc-mir-opt | 224/268 (5 skipped) | 212/224 | 218/224 (0 disagree, 1 no-reference, 5 non-terminating) | 213/224 |
| miri-test-libstd | 2556/3368 (398 skipped) | 2391/2556 | 2508/2556 (0 disagree, 45 no-reference: `minirun` times out, 3 out-of-fuel or timeout) | 2435/2556 |

Exports with `minimize` patches 01-24. 170 translated tests end in the UB of spec gap S1 in `minirun` and
`interp` alike (`docs/UPSTREAM-BUGS.md`). The `json/` of the last four suites is not in git
(`tests/README.md`).
