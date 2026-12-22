# Fixes for upstream `minimize` bugs

`minimize` (MiniRust's Rust-to-MiniRust translator) has bugs that give valid programs a wrong
verdict, crash it, or make it produce ill-formed programs (`docs/UPSTREAM-BUGS.md`). Each one is
reported upstream with a fix. Until they are merged, this repository builds `minimize` (and
`minirun`) with the fixes applied:

- `scripts/export_minirust_tests.py` copies `upstream/minirust` to `build/minimize-src` and
  applies these patches with `patch -p1`, in file-name order. Every other exporter and
  `scripts/minimize.sh` use that build. `upstream/minirust` stays byte-exact (CLAUDE.md, rule 1).
- The copy is made again only when the MiniRust commit or a patch changes.
- Every manifest records the applied patches in `minimize_patches`, next to `minirust_commit`.

The patches are a stack against MiniRust `d55ab41`: a later patch can depend on an earlier one,
since several fixes touch the same code (M1 and M9, M2 and M3, M5, M6 and M11). Each was made from
the diff of its upstream branch, and the whole stack passes MiniRust's own tests
(`./mini test`, with `RUSTFLAGS=-D warnings` and `cargo fmt --check`, as CI runs them). The
regression tests the fixes add (in `tooling/minimize/tests`) are part of the patches. The
`tests/minirust` suite still exports only upstream's own tests.

| Patch | Bug | Upstream |
|---|---|---|
| `01-M1-drop-unwind` | `Drop` terminators ignore their unwind action | issue #305, PR #306 |
| `02-M2-offset-from-inbounds` | `ptr_offset_from` does not check that the pointers are in bounds | issue #307 (a question), PR #308 |
| `03-M3-expose-provenance-int-types` | pointer-to-integer casts to types other than `usize` are UB | issue #309, PR #310 |
| `04-M4-supertrait-vtables` | trait objects whose supertraits have methods get ill-formed vtables | issue #311, PR #312 |
| `05-M5-box` | `Box` derefs are ill-formed; `Box` with a custom allocator does not translate | comment on #202, no PR yet |
| `06-M6-discriminant-non-enum` | `Rvalue::Discriminant` on a type that is not an enum is ill-formed | issue #313, PR #314 |
| `07-M7-enum-all-uninhabited` | panic on an enum whose variants are all uninhabited | issue #315, PR #316 |
| `08-M8-main-return-type` | a `main` that returns a value is reported as UB; now rejected | issue #319 (a question), PR #322 |
| `09-M9-drop-no-glue` | `Drop` of a type without drop glue can be UB | issue #320, PR #321 |
| `10-M11-reify-fn-item-local` | panic when a fn item that is not a constant becomes a fn pointer | issue #317, PR #318 |
| `11-A1-alloc-shims` | (feature) the global allocator's functions `__rust_alloc` & co., as MiniRust functions built on `Allocate`/`Deallocate` (`Box::new`, `Vec`); a program with its own `#[global_allocator]` is rejected | not reported yet (#202) |
| `12-A2-mem-intrinsics` | (feature) `copy_nonoverlapping`, `copy`, `write_bytes`, `compare_bytes`, `typed_swap_nonoverlapping` as MiniRust functions | not reported yet |
| `13-A3A4-hint-bit-intrinsics` | (feature) hints (`is_val_statically_known` → `false`, `black_box`, `likely`, `unlikely`, `select_unpredictable`), bit intrinsics (`cttz`, `ctlz`, `bswap`, `bitreverse`, rotations) as MiniRust code, and Miri's `miri_promise_symbolic_alignment` as a no-op | not reported yet |
| `14-M14-drop-unsized-place` | dropping an unsized place (`Box<[T]>` with elements that need drop) is ill-formed (thin pointer to `drop_in_place::<[T]>`) | not reported yet |
| `15-A5-1-arith-intrinsics` | (feature) `saturating_add`/`saturating_sub` as MiniRust functions; an intrinsic minimize does not translate whose fallback body is marked `#[miri::intrinsic_fallback_is_spec]` (`disjoint_bitor`, `carrying_mul_add`, the funnel shifts, `carryless_mul`) becomes a call of that body, as in Miri | not reported yet (#12) |
| `16-A5-2-slice-patterns` | (feature) slice patterns: `ConstantIndex` becomes an `Index` (from the end: the length minus the offset), `Subslice` a dereference of the first element's address at the subslice's type (with the remaining length for a slice) | not reported yet |
| `17-M15-union-wide-ptr` | a wide pointer in a union (`MaybeUninit<&dyn Trait>`, `MaybeUninit<&[T]>`) loses its metadata when the union is copied: the union's chunks cover only the pointer's first 8 bytes | not reported yet |
| `18-A5-3-custom-dst` | (feature) structs with an unsized last field become tuples with an unsized tail (field access, `size_of_val`, drops, `Rc<[T]>`, `Rc<str>`, `Cell<[T]>`, `array::IntoIter`); unsizing such a struct unsizes its tail (`struct_lockstep_tails_for_codegen`) | not reported yet (#258) |
| `19-C4-deterministic-output` | (feature) the same program gives the same JSON: functions are translated in the order of their names and blocks in MIR order (fresh blocks, locals, vtables and globals get the same names every time), every map is written sorted by key; `MINIMIZE_FN_NAMES=<file>` writes each function's Rust name. A library function then has the same body in every program, up to the names of the functions and globals it refers to, which is what a summary proved once for every program needs (plan C4) | ours, not a bug |
| `20-C6-type-dump` | (feature) `MINIMIZE_TYPES=<file>` with `MINIMIZE_ENTRY=<function>` writes the types of that function's signature and every type they reach, as JSON: each type's MiniRust `Type`, with what a `Type` leaves out, the names of fields and variants, each enum variant's discriminant, the type a pointer points to and an ADT's generic arguments. The program's JSON does not change. VerificationGym's Rust adapter lays the entry function's arguments out in memory with it, and reads the results back (plan C6) | ours, not a bug |
| `21-A5-8-simd` | (feature) SIMD on integer vectors: a vector type (`#[repr(simd)]`) becomes a tuple whose only field is the array of its lanes at offset 0, with the size and alignment of rustc's vector layout; the platform-independent intrinsics (list: feature `simd` of `docs/features.toml`) become MiniRust functions that work lane by lane. `str::contains(&str)` uses them on x86-64 (`simd_contains`), and `str::contains(char)` reaches that code | not reported yet |
| `22-M16-dyn-auto-trait-drop` | dropping a trait object without a principal trait (`Box<dyn Send>`) is ill-formed (its vtable has no drop glue) | not reported yet |
| `23-M17-niche-discriminant` | niche-encoded enums with uninhabited variants: a variant is read as an uninhabited one, or `minimize` panics (more than 256 variants) | not reported yet |
| `24-M18-wrapping-offset` | `wrapping_offset`/`wrapping_add`/`wrapping_sub` is UB when the offset in bytes overflows `isize`; now it wraps | not reported yet |

Patches 11-13, 15, 16 and 18-21 add missing features rather than fix bugs (`docs/PLAN-VG-SUPPORT.md`, part A):
`minimize` provides functions that have no MIR as MiniRust code built from existing operations
and intrinsics, or translates MIR constructs it rejected, without spec changes. Their regression
tests are in the patches too. Where the translation checks less than Miri:
- `16-A5-2`: Miri also makes a slice-pattern projection UB when the length is below the
  pattern's minimum length. rustc's MIR always checks that before the projection, so only
  hand-written (`custom_mir`) MIR can reach the difference.

`21-A5-8` checks everything Miri does on the intrinsics it provides, with other UB messages: an
invalid mask lane is a violated `Assume`, an index out of bounds an out-of-bounds place access.
A vector's size, alignment, padding and lanes are all expressed by the tuple, so no spec change is
needed and `docs/DEVIATIONS.md` has no entry for it.

Two of them may still change upstream: M5 (the PR waits for the maintainer's view on the
validity of a custom-allocator `Box`'s pointer) and M8 (rejecting such a `main`, or adding an
exit status to MiniRust). M12 needs no patch: the rustc-ui exporter works around it.

When a fix is merged upstream and the MiniRust pin moves past it (ask Javier before bumping),
delete its patch; regenerate the later ones if they no longer apply.
