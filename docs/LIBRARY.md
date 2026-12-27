# The proved standard library

`src/MiniRustStd/` holds theorems about the functions of `std` that VerificationGym's translations call. A theorem here is a
**summary**: from the machine right after a call of the function, every run reaches the machine after its return, which the summary
describes. A proof uses a summary at the call (`minirust_call`) instead of stepping through the function's body.

A summary holds in every program that contains the function's body, for any caller and any order of the program's functions. The bodies
it needs are a **bundle** (`MiniRustStd/Bundles/`): the function with everything it calls, cut out of a small Rust program in
[`MiniRustStd/rust/`](../src/MiniRustStd/rust/README.md).
The kernel compares a bundle with a program's own functions when a proof uses it (`minirust_generic_library_in`).
A program can contain the same generic function twice, for two types or two closures: `… is IterFilter as IterFilter2`
names the second match.

To see which functions of a program the library covers, compare it with every bundle:

```lean
import MiniRustStd
import MiniRustTools.Bundles.Find
#minirust_find_bundles "program.json"   -- fn 7  <std::iter::Filter<…> as Iterator>::count  FilterCount
```

The modules are in one folder per topic: the tables name them from `MiniRustStd/`, and `import MiniRustStd.Vec` brings all of `Vec/`.
Theorems are named `<function>_summary`, with the case before the suffix where a function has several (`vecPush_grow_summary`,
`rangeNext_none_summary`). How to use one: [`PROOF-TACTICS.md`](PROOF-TACTICS.md).

What the names mean in the statements:

| Name | Meaning | Defined in |
| --- | --- | --- |
| `CallExit`, `CallExitZ`, `CallExitH` | the machine after the return: with a return slot, with a zero-sized dangling one (drop glue), with new heap allocations | `MiniRustCore/Logic/Call.lean`, `MiniRustTools/Calls/Frames.lean`, `MiniRustTools/Calls/Heap.lean` |
| `LocalAddr a al n`, `BoxAddr a n` | `a` is a valid address of a local, of a heap block: aligned, not null, in range | `MiniRustTools/Calls/Side.lean`, `MiniRustEntry/Layout/ListTree.lean` |
| `U64_MOD`, `I64_MAX`, `OBJECT_BYTES_SUP`, … | names of the literals `2^64`, `2^63 - 1`, `2^62`, … | `MiniRustCore/Values/Constants.lean` |
| `Fresh pre ah size` | a new block overlaps no live allocation of the caller | `MiniRustTools/Calls/Heap.lean` |
| `vecHdr`, `VecBuf` | a `Vec` in memory: its three words, its buffer | `MiniRustEntry/Layout/Basic.lean`, `MiniRustTools/Types/VecLayout.lean` |
| `SliceRef` | a slice: any part of an allocation | `MiniRustTools/Types/SliceRef.lean` |
| `Rep.…` | how a value lies in memory (`Rep.otree`: lists and trees of boxes; `Rep.rcChain`, `Rep.rcTree`: shared nodes) | `MiniRustEntry/Layout/` |
| `TypedAt`, `TypedBytes` | bytes that are a valid value of a type | `MiniRustTools/Types/TypedAt.lean`, `MiniRustTools/Types/TypedBytes.lean` |
| `CallExitO`, `CallExitL` | the machine after a function that took owned values: what is still alive of them and of its own allocations belongs to the values it returns; `CallExitL` for one that also changes a local of the caller | `MiniRustTools/Calls/Own.lean` |
| `Takes1`, `Takes2` | a function of the program that takes one or two owned values, as a hypothesis of its callers | `MiniRustTools/Closures/OwnedCall.lean` |
| `DropsTo`, `DropsV` | what a drop does to the memory, for a pointer and for an owned value | `MiniRustTools/Drop/Glue.lean`, `MiniRustStd/Drop/Owned.lean` |
| `ClosureTo`, `RefCallTo` | what one call of a closure, or of a function of the element type (`clone`, `is_zero`), does: a hypothesis of the summary | `MiniRustTools/Closures/Closure.lean`, `MiniRustTools/Closures/RefCall.lean` |

"Every `T`" below means every sized type of alignment 1, 2, 4 or 8, given by its size and alignment. A capacity or length in bytes goes
up to `2^63 - 8`; the size of a single object stays below `2^62`. Where a function has a variant for elements of alignment 1 (`…1`) or
elements that own memory (`…D`), the function's body differs for them.

## Memory and `Box`

| Rust | Modules | Conditions |
| --- | --- | --- |
| allocation path: `alloc`, `Global::allocate(_zeroed)`, `box_new_uninit`, `NonNull::new`, `slice_from_raw_parts` | `Memory/Alloc`, `Memory/AllocZeroed`, `Memory/BoxNewUninit`, `Memory/NonNull` | |
| `Global::deallocate`, `Global::grow`, `__rust_realloc` | `Memory/GlobalDealloc`, `Memory/GrowImpl`, `Memory/Realloc` | |
| `Layout` computations | `Memory/LayoutArray`, `Memory/UncheckedLayout`, `Memory/GrowHelpers` | |
| `ptr::copy_nonoverlapping`, `copy_to_nonoverlapping` | `Memory/CopyShim`, `Vec/CopyTo`, `Vec/Copy`, `Memory/CopyShim1` | |
| `ptr::copy` | `Memory/PtrCopyMem`, `Memory/PtrCopyMem1` | within one allocation |
| `mem::swap` | `Memory/MemSwap`, `Memory/MemSwapIn` | two allocations; two places of one |
| `mem::replace`, `mem::take` | `Memory/Replace` | `Box<T>`, `Option<Box<T>>` |
| `mem::drop` | `Drop/MemDrop`, `Drop/Box`, `Rc/Drop` | payload aligned to 8 |
| `Box::new` | `Memory/BoxNew` | payload aligned to 8 |
| `Option<Box<T>>`: `take`, `is_some`, `is_none`, `as_ref`, `as_mut`, `unwrap`, `as_deref`, `as_deref_mut` | `Option/Box`, `Option/BoxDeref` | |
| `?` on `Option<Box<T>>`, `is_some_and` | `Option/BoxTry` | the closure captures nothing |
| `Option::map(f)` for any two payload types | `Option/Map` | what `f` does is a hypothesis (`Fn2ToH`); it may allocate, free and write |

## Drops

| Value | Modules | Conditions |
| --- | --- | --- |
| lists and trees of `Box`es, any number of children | `Drop/BoxGlue`, `Drop/Box` | up to 3 fields that need a drop per node |
| any owned value built from structs, tuples, `Box`, `Option<Box>`, `Vec` | `Drop/Owned` (how to use it: its header; examples: `vg-tests/Drop/`) | up to 3 fields that need a drop per struct |
| any owned value, at the end of its scope in a function that owns several | `Drop/Own` (`glue_at`) | |
| enums | `Drop/Enum` | 2 or 3 variants with at most 1, 2 or 3 fields that need a drop, 8-byte aligned, tag read by a one-level discriminator |
| arrays of elements with a drop | `Drop/Array` | |
| `Vec<T>` | `Vec/DropAny`, `Drop/SliceNop` (`T` without a drop), `Drop/SliceGlue` (`T` with one), `Vec/CurrentMemory`, `Vec/RawVecDealloc` | |
| structures of `Rc<RefCell<T>>` (chains, trees, cycles, shared nodes, `Weak` links) | `Rc/Drop`, `Rc/DropGlue`, `Rc/DropChain`, `Rc/Parts`, `Rc/WeakDrop`, `Rc/WeakDropCount`, `Rc/WeakDropOwned` | node types with 1 to 3 links |

## `Vec<T>`

| Rust | Modules | Conditions |
| --- | --- | --- |
| `new`, `len`, `is_empty`, `as_ptr`, `as_mut_ptr`, `deref`, `deref_mut` | `Vec/Basic`, `Vec/Deref`, `Vec/DerefAt` | |
| `with_capacity`, `vec![a, ..]`, `vec![x; n]` | `Vec/WithCapacity`, `Vec/Zeroed`, `Vec/FromBox`, `Vec/FromBoxD`, `Vec/FromElem` | `vec![x; n]`: with `clone` and `is_zero` of integers, `bool`, `char`, `Option<usize>` from `Vec/ScalarFns` |
| `v[i]`, `v[lo..hi]`, `v[..hi]`, `v[lo..]`, shared and `&mut` | `Vec/Index`, `Vec/IndexRange`, `Vec/IndexRangeTo`, `Vec/IndexRangeFrom` | in bounds |
| `push`, `reserve` and the growth path | `Vec/Push`, `Vec/PushD`, `Vec/Reserve`, `Vec/ReserveGrow`, `Vec/GrowOne`, `Vec/GrowAmortized`, `Vec/FinishGrow` | |
| `insert`, `remove`, `pop` | `Vec/Insert`, `Vec/InsertGrow`, `Vec/Remove`, `Vec/TryRemove` (each also `…1` and `…D`), `Vec/Pop`, `Vec/OptionTy`, `Memory/MutPtrAddAt` | in bounds; `Option<T>` with its tag or niche at offset 0 |
| `truncate`, `resize`, `extend_with` | `Vec/Truncate`, `Vec/Resize`, `Vec/ExtendLoop`, `Vec/ExtendWith`, `Vec/ExtendGrow` | elements that own nothing |
| `extend_from_slice`, `extend` by a `Vec` | `Vec/ExtendFromSlice`, `Vec/Extend`, `Vec/Append`, `Vec/AppendGrow`, `Vec/AppendRun` | elements that own nothing |
| `to_vec`, `clone` | `Vec/ToVec`, `Vec/ToVecZero`, `Vec/ToVec1` | `T: Copy` |
| `to_vec`, `clone` of elements that own memory | `Vec/CloneD`, `Vec/ConvertToVecD` and its parts | alignment 8; the clone of one element is a hypothesis (`RefCloneTo`, `MiniRustTools/Closures/RefClone.lean`), and the theorem has the same form, for recursive types |
| `clone` of a type with a `Vec` of itself (`struct Node { children: Vec<Node> }`) and of the `Vec` | `Vec/CloneRec` | alignment 8; the induction over the value, from the clone of one node |
| `is_empty`, `len`, `v[0]`, `insert(0, x)`, `remove(0)` on a `Vec` that the caller owns, elements that own memory | `Vec/OwnedCalls` (example: `vg-tests/SB0023/`) | alignment 8; in the form of a hypothesis for the caller, with the ownership of `MiniRustTools/Calls/Own.lean` |
| `into_iter` of `&Vec` and of `Vec` | `Vec/Iter`, `Vec/IntoIterOwned`, `Vec/IntoIterParts`, `Vec/IntoIterSlice`, `Vec/IntoIterForget` | |

## Slices

For every `T`, on any part of an allocation.

| Rust | Modules | Conditions |
| --- | --- | --- |
| `len`, `is_empty`, `iter`, `into_iter` | `Slice/Basic` | |
| `slice::Iter::{next, size_hint, as_slice}` | `Slice/IterNext`, `Slice/SizeHint`, `Slice/IterAsSlice`, `Slice/FromRawParts`, `Memory/NonNullOffsetFrom` | |
| `s[lo..hi]`, `s[..hi]`, `s[lo..]`, shared and `&mut` | `Slice/IndexRange`, `Slice/IndexRangeTo`, `Slice/IndexRangeFrom` | in bounds |
| `get(i)` | `Slice/Get` | |
| `swap`, `reverse` | `Slice/Swap`, `Slice/Reverse`, `Slice/ReverseParts`, `Slice/RevSwap`, `Slice/RevSwapLoop` | |
| `split_at_mut`, `split_first` | `Slice/SplitAtMut`, `Slice/SplitAtMutBundle`, `Slice/SplitAtMutZero`, `Slice/SplitFirst` | `split_at_mut` in bounds |
| `copy_from_slice` | `Slice/CopyFromSlice`, `Slice/CopyFromSliceZero` | equal lengths |
| `==` | `Slice/Eq`, `Slice/CompareBytes` | integers and `char` |
| `contains` | `Slice/Contains`, `Slice/ContainsAny`, `Slice/ContainsChunks`, `Slice/ContainsEmpty` | `i64`, `u64` |
| `[a, b].concat()` of slices or `Vec`s | `Concat/Concat` and the other modules of `Concat/` | elements that are copied byte by byte |
| `iter().position(p)` | `Slice/Position`, `Slice/PositionLoop`, `Slice/PositionNil`, `Slice/PositionNilZero` | any closure |

## Ranges and iterator adaptors

The closure is a hypothesis (`ClosureTo`) for each of its calls. It may change its own environment, no other memory.

| Rust | Modules | Conditions |
| --- | --- | --- |
| `into_iter` of ranges and iterators, `RangeInclusive::new` | `Iter/RangeIntoIter` | |
| `Range::next` | `Iter/RangeNext`, `Iter/RangeNextInt` | `usize`, `u64`, `i64`, `i32` |
| `RangeInclusive::next` | `Iter/RangeInclusiveNext` | `usize`, `u64` |
| `(a..b).map(f).collect::<Vec<_>>()`, `s.iter().map(f).collect::<Vec<_>>()` | `Iter/CollectRange`, `Iter/CollectSlice`, `Iter/MapAdaptor`, `Iter/MapCollect`, `Iter/MapForEach`, `Iter/MapFoldCall`, `Iter/ExtendTrusted`, `Iter/RangeFold`, `Iter/SliceFold`, `Iter/SliceFoldLoop` | |
| `collect::<Vec<i64>>()`, `collect::<Vec<u64>>()` of an iterator without an exact length | `Iter/CollectNext`, `Iter/ExtendNext`, `Iter/NextRow`; with growth of the buffer: `Iter/CollectGrow` and its parts `Iter/FromIterGrow*`, `Iter/ExtendGrow*`, `Iter/GrowRow` | what `next` (and `size_hint`) does is a hypothesis |
| `s.iter().copied().filter(p).collect::<Vec<i64>>()` | `Iter/FilterCollect`, `Iter/FilterNext`, `Iter/FilterFold`, `Iter/FilterFoldStep`, `Iter/FilterFoldDefs` | the predicate is a hypothesis (`RefPredTo`) |
| `(a..b).rev()`, its `into_iter` and `next` | `Iter/RangeRev`, `Iter/RangeRevNext`, `Iter/RangeStepByU` | `usize`, `u64`, `i64` |
| `(a..b).step_by(k)`, its `into_iter` and `next` | `Iter/RangeStepByU`, `Iter/RangeStepNext` | `usize`, `u64` |
| `(a..b).step_by(k).collect::<Vec<i64>>()`, `(a..=b).rev().step_by(k).collect::<Vec<i64>>()` | `Iter/CollectStep`, `Iter/StepBySizeHint`, `Iter/StepByFold`, `Iter/RangeNthI64`; `Iter/CollectRevStep`, `Iter/RevStepNext*`, `Iter/RevStepSizeHint` | |
| `fold` of a range, a slice, or a `map` over them | `Iter/RangeFoldVal`, `Iter/SliceFoldVal`, `Iter/SliceFoldValLoop`, `Iter/SliceFoldValEmpty`, `Iter/SliceFoldValEnv`, `Iter/MapFoldVal` | an accumulator of 8 bytes |
| `sum` | `Iter/RangeSum`, `Iter/MapSum`, `Iter/SumCall` | `u64` ranges; `map` over a range or a slice, sums in `i64` or `u64` |
| `s.iter().map(f).max()` | `Iter/MapSliceMax`, `Iter/MapSliceNext`, `Iter/MaxByValCall`, `Iter/SliceMaxRow` | `i64`, `u64`, a slice with elements |
| `s.iter().max()`, `s.iter().min()` | `Iter/SliceMax`, `Iter/MaxCall`, `Iter/MinCall` | `i64`, `u64`, a slice with elements |
| `s.iter().filter(p).count()` | `Iter/FilterCount` | the predicate is a hypothesis (`RefPredTo`) |
| `fold` of a slice with a `bool` as accumulator | `Iter/SliceFoldBool` | a slice with elements |
| `fold` of a slice into a `Vec` | `Iter/SliceFoldVecLoop` and its parts, `Iter/SliceFoldVecNil`, `Iter/SliceFoldVecEmpty`; the closure that appends the elements not yet there: `Iter/PushNew`, `Iter/ContainsClosure` | |

## Integers, `Option`s of integers, strings

One theorem per instance; `usize` is `u64` in MiniRust. A theorem elsewhere in this file that holds for `i64` and `u64` takes the sign as an
argument `sg`: `IntIn sg v` says that `v` is a value of the type, and `intBytes sg v` are its bytes (`Int64.lean`; `intBytes .Signed` is
`i64Bytes` by `rfl`).

| Rust | Modules | Conditions |
| --- | --- | --- |
| `max`, `min`, `cmp`, `==`, `<`, `<=` (also through references), `clone`, `default` | `Int/Cmp` | |
| `+`, `+=`, `%` with references, `div_euclid`, `div_ceil` | `Int/Arith` | no overflow, no division by 0 |
| `i64::{rem_euclid, abs, signum, unsigned_abs}`, `u64::{checked_div, checked_rem, saturating_sub}`, `Option<u64>::unwrap_or` | `Int/Ops`, `Int/Ops2` | `rem_euclid`: positive divisor; `abs`: not of `i64::MIN` |
| `u64::pow`, `i64::pow` | `Int/Pow` | the power is in range |
| `u8` to `char` and `u16`, `u8::try_from(i64)`, `u32::try_from(u64)`, `unwrap` of the results | `Int/Conv` | |
| `Option::{unwrap, is_some, is_none}`, `==`, `!=` | `Option/Int`, `Option/IntEq` | |
| `str::contains::<char>` | `Str/Contains` (ASCII); above ASCII: `Str/ContainsWide`, `Str/EncodeUtf8*`, `Str/InStr*`, `Str/SimdContains*`, `Str/Windows*` | a string of fewer than 16 bytes |
| `str::chars`, `Chars::{next, size_hint}` | `Str/Chars`, `Str/CharsNext`, `Str/CharsSizeHint` | `next`: ASCII characters |
| `s.chars().collect::<Vec<char>>()` | `Iter/CollectChars`, `Iter/FromIterChars`, `Iter/ExtendChars` | ASCII strings, the empty one included |

## `Rc<RefCell<T>>` and `Weak`

For every payload `T` whose layout is given (`MiniRustStd/Rc/PayloadLayouts.lean`).

| Rust | Modules | Conditions |
| --- | --- | --- |
| `Rc::new`, `RefCell::new` | `Rc/New`, `Rc/RefCellNew` | |
| `Rc::{clone, deref, ptr_eq}`, `RefCell::{borrow, borrow_mut}`, the guards' `deref` and drop | `Rc/Clone`, `Rc/Ref`, `Rc/MemDrop` | the borrow flag allows it |
| `Rc::downgrade`, `Weak::{upgrade, clone}` | `Rc/Downgrade`, `Rc/Upgrade`, `Rc/WeakClone`, `Rc/WeakCounts` | `upgrade`: alive, dropped or dangling |
| `Option<Rc<_>>`, `Option<Weak<_>>`: `take`, `is_some`, `is_none`, `as_ref`, `unwrap`, `clone`; `map(Rc::downgrade)`, `and_then(Weak::upgrade)` | `Rc/Option`, `Rc/Clone`, `Rc/WeakClone`, `Rc/Downgrade`, `Rc/Upgrade` | |

## Not covered

- The drop of a struct with more than three fields that need one (AV0058), and of enums that drop other combinations of fields.
- `str::contains` in a string of 16 bytes or more.
- Closures that change memory outside their environment, except in `Option::map`.
- Panics: a summary's conditions exclude them (an index out of bounds, `unwrap` of `None`, an overflow).
