# Upstream bugs found (MiniRust, minimize, minirun, Miri)

Bugs only: places where an upstream tool gives a *wrong* answer or crashes on valid input. Missing
features are in `docs/FEATURES.md`, and semantic choices are listed below as open questions.
Each entry gives the evidence, the root cause where it was confirmed by reading the code, and a
fix. Javier reports them upstream, one issue and one pull request per bug, after they are reproduced on upstream's `master`:
[minirust/minirust](https://github.com/minirust/minirust) for the spec, `minimize`, `minirun` and
libspecr, and [rust-lang/miri](https://github.com/rust-lang/miri) for Miri. Nothing under
`upstream/` is edited (CLAUDE.md, rule 1): a fix goes in `patches/` and is applied to a copy, or
goes directly into the upstream PR. `patches/minimize/README.md` says which of them this repository's `minimize` has.

Status words:
- **confirmed**: the root cause was read in the code at the pinned commit (MiniRust `d55ab41`)
  and matches every failing test;
- **suspected**: the symptom is real, the cause is not yet established.

Found so far: 19 confirmed in `minimize` (M10 turned out not
to be a bug), 1 in the MiniRust spec (S2; S1 is a known gap), 0 in `minirun` (beyond libspecr's missing `predict`, a
known gap), 0 in Miri.

## Upstream status

Every issue and pull request linked here was open on 2026-12-25. Each item was first classified: a bug in minimize, a bug in the spec (S2),
or a deliberate, documented deviation (none of M1 to M21). Issues and PRs are on
[minirust/minirust](https://github.com/minirust/minirust); fixes are one branch and one PR per bug.

| Item | Issue | PR | Note |
|---|---|---|---|
| M1 | [#305](https://github.com/minirust/minirust/issues/305) | [#306](https://github.com/minirust/minirust/pull/306) | |
| M2 | [#307](https://github.com/minirust/minirust/issues/307) | [#308](https://github.com/minirust/minirust/pull/308) | issue asked as a question |
| M3 | [#309](https://github.com/minirust/minirust/issues/309) | [#310](https://github.com/minirust/minirust/pull/310) | |
| M4 | [#311](https://github.com/minirust/minirust/issues/311) | [#312](https://github.com/minirust/minirust/pull/312) | |
| M5 | [#202](https://github.com/minirust/minirust/issues/202) (existing) | waits for an answer | [comment](https://github.com/minirust/minirust/issues/202#issuecomment-7424807754) with both fixes |
| M6 | [#313](https://github.com/minirust/minirust/issues/313) | [#314](https://github.com/minirust/minirust/pull/314) | |
| M7 | [#315](https://github.com/minirust/minirust/issues/315) | [#316](https://github.com/minirust/minirust/pull/316) | |
| M8 | [#319](https://github.com/minirust/minirust/issues/319) | [#322](https://github.com/minirust/minirust/pull/322) | issue asked as a question (reject, or an exit status?) |
| M9 | [#320](https://github.com/minirust/minirust/issues/320) | [#321](https://github.com/minirust/minirust/pull/321) | |
| M10 | not reported | | not a bug: spec value representation |
| M11 | [#317](https://github.com/minirust/minirust/issues/317) | [#318](https://github.com/minirust/minirust/pull/318) | |
| M12 | not reported | | rustc test-only variable; workaround on this side |
| M13 | [#209](https://github.com/minirust/minirust/issues/209) (existing) | | same program, reported by the maintainer |
| M14 | not reported yet | | found 2026-12-05; local fix `patches/minimize/14-M14-drop-unsized-place.patch` |
| M15 | not reported yet | | found 2026-12-06, reproduced on upstream `master` (d55ab41) 2026-12-07; local fix `patches/minimize/17-M15-union-wide-ptr.patch`; upstream fix + test as a named stash in `~/GitHub/minirust-fork` |
| M16 | not reported yet | | found 2026-12-22 (`pass/issues/issue-26709`); local fix `patches/minimize/22-M16-dyn-auto-trait-drop.patch` |
| M17 | not reported yet | | found 2026-12-22 (`pass/enums`); local fix `patches/minimize/23-M17-niche-discriminant.patch` |
| M18 | not reported yet | | found 2026-12-22 (Miri `pass/ptr_offset`); local fix `patches/minimize/24-M18-wrapping-offset.patch` |
| M19 | not reported yet | | unsized arguments; a missing feature reported as an ill-formed program |
| M20, M21 | not reported yet | | two panics found 2026-12-22 in rustc-ui; not fixed here (5 tests) |
| S2 | not reported yet | | found 2026-12-22 (rustc-ui `macros/macro-tt-followed-by-seq`); a spec change, not made here |
| S1 formatting UB (`repr(transparent)` ABI) | not reported yet | | known spec FIXME; blocks `to_string`/`format!` of runtime values |
| Q1 overlapping assignment | not raised | | the MIR rule itself is unsettled (rust-lang/rust#68364) |
| Q2 read-only statics | not raised | | Tree Borrows already reports it |
| Q3 `SetDiscriminant` niche | [#178](https://github.com/minirust/minirust/issues/178) (existing) | | |
| Q4 `char`, pattern types | [#191](https://github.com/minirust/minirust/issues/191) (existing) | | |

## minimize (Rust MIR → MiniRust translator)

### M1. `Drop` terminators drop their unwind action (confirmed)

- **Symptom:** a panic inside drop glue becomes UB in MiniRust ("unwinding from a function where
  the caller did not specify an unwind_block"), where Rust continues unwinding or aborts.
- **Evidence:** Miri `fail/panic/double_panic` (expected: abort; minirun: UB).
- **Cause:** `tooling/minimize/src/bb.rs`, `translate_terminator`, the `TerminatorKind::Drop`
  arm builds `Terminator::Call { …, unwind_block: None }` and ignores the MIR terminator's
  `unwind` field. Calls do it right (`translate_unwind_action`).
- **Fix:** `unwind_block: Some(self.translate_unwind_action(*unwind, bb))`, as for calls.
- **Upstream:** issue [#305](https://github.com/minirust/minirust/issues/305), PR [#306](https://github.com/minirust/minirust/pull/306).

### M2. `ptr_offset_from` loses its in-bounds precondition (confirmed)

- **Symptom:** `offset_from` between pointers into different allocations, from integers, or out
  of bounds runs normally. Rust and Miri say UB.
- **Evidence:** Miri `fail/intrinsics/ptr_offset_from_different_allocs`,
  `…_different_ints`, `…_oob` (expected UB; minirun: stop).
- **Cause:** `bb.rs`, `translate_rs_intrinsic`, the `ptr_offset_from | ptr_offset_from_unsigned`
  arm emits `BinOp::PtrOffsetFrom { inbounds: false, … }`. The intrinsic's documented
  precondition is the in-bounds, same-allocation case, which MiniRust has
  (`inbounds: true`, spec/lang/syntax.md).
- **Fix:** `inbounds: true`.
- **Upstream:** issue [#307](https://github.com/minirust/minirust/issues/307) (asked as a question: the `inbounds: false` may be deliberate), PR [#308](https://github.com/minirust/minirust/pull/308).

### M3. `ptr as isize` (and other non-`usize` widths) becomes spurious UB (confirmed)

- **Symptom:** "invalid return type for `PointerExposeProvenance` intrinsic" on a valid
  program.
- **Evidence:** rustc-mir-opt `dead-store-elimination/provenance_soundness`
  (`let _y = p as isize;`, native: stop; minirun: UB).
- **Cause:** `bb.rs`, `translate_stmt`, maps `CastKind::PointerExposeProvenance` straight to
  the intrinsic with the cast's destination. The spec requires the intrinsic's return type to
  be `usize` (spec/lang/step/intrinsics.md, `PointerExposeProvenance`), but MIR's cast target
  can be any integer type.
- **Fix:** expose into a `usize` temporary, then an int-to-int cast to the destination type.
- **Upstream:** issue [#309](https://github.com/minirust/minirust/issues/309), PR [#310](https://github.com/minirust/minirust/pull/310).

### M4. Trait objects with supertraits get ill-formed vtables (confirmed)

- **Symptom:** ill-formed program: "vtable has not the right set of methods".
- **Evidence:** rustc-ui `const-generics/dyn-supertraits`, `issues/issue-34503`,
  `traits/issue-26339`,
  `unboxed-closures/unboxed-closures-infer-arg-types-from-expected-object-type`; Miri
  `fail/validity/dyn-transmute-inner-binder`.
- **Cause:** `tooling/minimize/src/vtable.rs`. `generate_trait` declares the trait's methods
  from `own_existential_vtable_entries` (the principal trait's own methods, from
  `first_method_vtable_slot`). `generate_vtable` fills the vtable from `tcx.vtable_entries`,
  which also contains the supertraits' methods. The two sets differ as soon as a supertrait has
  methods.
- **Fix:** derive both sets from `vtable_entries` (every `VtblEntry::Method` index), or
  declare the supertraits' entries in the trait too.
- **Upstream:** issue [#311](https://github.com/minirust/minirust/issues/311), PR [#312](https://github.com/minirust/minirust/pull/312).

### M5. `Box` derefs, and `Box` with a custom allocator, do not translate (confirmed; diagnosis corrected)

- **Symptom:** a deref of any `Box<T>` gives an ill-formed program ("PlaceExpr::Field:
  expression does not match type"); `Box::new_in` with a custom allocator crashes minimize
  ("Invalid aggregate type: Ptr(Box …)").
- **Evidence:** Miri `fail/dangling_pointers/deref_dangling_box`,
  `fail/validity/box-custom-alloc-dangling-ptr`, `fail/validity/box-custom-alloc-invalid-alloc`.
- **Cause** (the first diagnosis, "a non-ZST allocator field is dropped", was wrong):
  `ty.rs`, `translate_ty`, translates every `Box<T, A>` as MiniRust's `Box` pointer type, which
  has no fields. (1) `ElaborateBoxDerefs` turns `*b` into a read of `b.0.0` (the `NonNull` inside
  the `Unique`), a field projection on that pointer type. (2) The library builds and drops a
  `Box<T, A>` through its struct fields (`Box::new_in` is an aggregate), for any allocator.
  rustc and Miri treat only `Box<T, Global>` as a pointer (`is_box_global`: the call ABI check,
  `PointerKind::Box { global }`, retagging).
- **Fix:** (1) translate a field projection on a `Box<T, Global>` place as a read of the box's
  bytes at the field's offset and type; (2) use `PtrType::Box` only when `is_box_global`, and
  translate other boxes as the struct they are. With both, the three Miri tests report UB as in
  Miri. One difference remains: Miri gives the pointer of every `Box` box validity, so a dangling
  `Box<T, MyAlloc>` is UB at construction; with (2) it is not (asked upstream).
- **Upstream:** a known gap, [#202](https://github.com/minirust/minirust/issues/202) ("minimize: Add support for `Box`"; its
  allocation shims are a separate, open problem). No new issue: a comment with both fixes and the
  validity question, [#202 comment](https://github.com/minirust/minirust/issues/202#issuecomment-7424807754). The fix is on a
  branch (two commits); the PR waits for the maintainer's answer.

### M6. `Rvalue::Discriminant` on a non-enum type gives an ill-formed program (confirmed)

- **Symptom:** ill-formed program: "ValueExpr::GetDiscriminant: invalid type".
- **Evidence:** rustc-ui `enum-discriminant/discriminant_value-wrapper` (native: stop).
- **Cause:** `rvalue.rs` translates `Rvalue::Discriminant(place)` as
  `ValueExpr::GetDiscriminant` for any type. MIR allows it on non-enum types, where its value is
  0 (`discriminant_value::<T>` for a struct `T`), but the spec defines `GetDiscriminant` only
  for enums.
- **Fix:** for a non-enum place, emit the constant 0 of the discriminant type
  (`ty.discriminant_ty`).
- **Upstream:** issue [#313](https://github.com/minirust/minirust/issues/313), PR [#314](https://github.com/minirust/minirust/pull/314).

### M7. Enums whose variants are all uninhabited crash minimize (confirmed)

- **Symptom:** minimize panics: "internal error: entered unreachable code".
- **Evidence:** 126 failed translations across the suites (`translation_cause`
  "minimize panic in enums.rs"). For example, Miri `pass/format` and rustc-ui
  `autoref-autoderef/auto-ref` reach one while minimize translates std's
  `OnceLock::get_or_try_init::<…, !>` (behind `println!`). The census fact
  `ty:enum:uninhabited-with-variants` finds these tests without minimize.
- **Cause:** `enums.rs`, `translate_enum`, the `Variants::Empty` arm says "These have no
  variants... right?" and loops `unreachable!()` over the variants. rustc gives `Variants::Empty`
  to an enum *with* variants when all of them are uninhabited.
- **Fix:** translate the variants (each one uninhabited) with `Discriminator::Invalid`, as the
  `Variants::Single` arm does for its uninhabited variants.
- **Upstream:** issue [#315](https://github.com/minirust/minirust/issues/315), PR [#316](https://github.com/minirust/minirust/pull/316). Related: [#179](https://github.com/minirust/minirust/issues/179) (with the fix, reading the discriminant of such an enum is UB, its discriminator being `Invalid`).

### M8. A `main` that returns a value is called with the wrong return type (confirmed)

- **Symptom:** UB, "call ABI violation: return types are not compatible", on valid programs.
- **Evidence:** Miri `pass/main_result`; 5 rustc-ui tests (`mismatch_class` "main returning a
  value").
- **Cause:** `program.rs`, `mk_start_fn` calls the entry function with a unit return place. It
  ignores `main`'s return type (`Result<(), E>`, `ExitCode`, any `Termination`). A silent
  mistranslation is worse than a refusal: the program gets a wrong verdict.
- **Fix:** support needs what MiniRust lacks: an exit status (`Exit` has none, so
  `ExitCode::FAILURE` could not be told from success), and `Termination::report` for `Result`
  does not translate (its `eprintln!` reaches the function-pointer-in-constant gap). So minimize
  rejects a `main` whose (normalized) return type is not `()`, with an error.
- **Upstream:** issue [#319](https://github.com/minirust/minirust/issues/319) (asked as a question: reject, or add an exit status to
  MiniRust?), PR [#322](https://github.com/minirust/minirust/pull/322) (the rejection, with a new `tests/fail` directory).

### M9. `Drop` of a type without drop glue can be UB (confirmed)

- **Symptom:** UB "Value::Ptr: null safe pointer". In MIR a `Drop` of a type without drop glue
  is a no-op, and Miri passes.
- **Evidence:** Miri `pass/drop_type_without_drop_glue` (custom MIR: `Drop(*ptr)` with `ptr`
  null and then 1, type `i32`). Ordinary Rust reaches it too, not only custom MIR: in generic
  code `*ptr = val` first drops the old value, so `write::<()>(null_mut(), ())` (valid: zero-sized
  accesses are allowed through any pointer; Miri passes with SB and TB) is UB in minirun.
- **Cause:** `bb.rs`, the `Drop` arm, always calls `drop_in_place::<T>` (since [#216](https://github.com/minirust/minirust/pull/216), which
  fixed `Drop` being ignored, [#172](https://github.com/minirust/minirust/issues/172)). For a type without drop glue the shim's body reborrows
  its argument (`_2 = &mut *_1; validate(_2, true)`), which is UB for a null or dangling pointer.
  Miri treats `Drop` with `InstanceKind::DropGlue(_, None)` as a no-op: it evaluates the place
  and goes to the target.
- **Fix:** do the same: `PlaceMention(place)` and `Goto(target)`.
- **Upstream:** issue [#320](https://github.com/minirust/minirust/issues/320), PR [#321](https://github.com/minirust/minirust/pull/321).

### M10. Memory blow-up on a huge array of ZSTs (not a bug: spec value representation)

- **Symptom:** minimize exceeds 8 GiB and is killed.
- **Evidence:** Miri `pass/stacked_borrows/zst-field-retagging-terminates`
  (`[(); usize::MAX]`; Miri's test checks that this terminates, which "relies on a fast path").
- **Cause:** two layers. minimize (`rvalue.rs`, `Rvalue::Repeat`) expands `[x; n]` into an
  n-operand tuple expression, since MiniRust has no repeat expression. And the spec represents an
  array value as a list with one entry per element (`Value::Tuple`), which `decode`, `encode` and
  `check_value` walk element by element, so execution is linear in `n` whatever the translation.
  Cost: `[(); 10^6]` 9 s and 6.8 GB, `[(); 10^7]` 122 s and 30 GB in minirun; also
  `[0u8; 10^6]` 7.9 s and 6.4 GB. `interp` ports the same representation.
- **Upstream:** not reported: a property of the spec's deliberately simple value
  representation, the same family as [#209](https://github.com/minirust/minirust/issues/209).

### M11. Reifying a non-constant fn item panics minimize (confirmed)

- **Symptom:** minimize panics ("explicit panic" at `rvalue.rs:336`).
- **Evidence:** rustc-ui `coercion/coerce-many-with-ty-var`: `let _ = if false { foo } else
  { bar };`, coerced to a fn pointer. The feature filter passes this test; the
  filter-vs-minimize cross-check found it.
- **Cause:** `rvalue.rs`, the `CastKind::PointerCoercion(ReifyFnPointer)` arm requires the
  operand to be a constant (`let smir::Operand::Constant(f1) = operand else { panic!() }`). A
  fn-item value can also be in a local (the result of an `if`/`match` over fn items); its
  zero-sized type still names the function.
- **Fix:** take the `FnDef` from the operand's *type* (`operand.ty(...)`), whatever the
  operand.
- **Upstream:** issue [#317](https://github.com/minirust/minirust/issues/317), PR [#318](https://github.com/minirust/minirust/pull/318).

### M12. A test's `RUSTC_OVERRIDE_VERSION_STRING` breaks minimize's sysroot setup (confirmed)

- **Symptom:** minimize fails before translating: "rustc 1.50.3 is not supported by the following
  packages" (cargo's MSRV check on the sysroot's dependencies).
- **Evidence:** rustc-ui `cfg/cfg-version/cfg-version-expand` (`//@ rustc-env:
  RUSTC_OVERRIDE_VERSION_STRING=1.50.3`, which is meant for the compiled crate). Found by the
  cross-check.
- **Cause:** `sysroot.rs`, `setup_sysroot`, runs on every invocation and starts cargo
  (through `rustc-build-sysroot`) with minimize's whole environment, so the variable reaches
  cargo's version check.
- **Fix:** remove `RUSTC_OVERRIDE_VERSION_STRING` (and similar compiler-only variables) from the
  environment of the sysroot build. Better still, skip the check when the sysroot is up to date.
- **Upstream:** not reported: it needs a rustc test-only variable. Worse than the symptom: the
  failed rebuild *deletes* the existing sysroot (`rustc-build-sysroot` hashes `rustc -vV`, which
  the variable changes). Workaround on this side: run minimize with
  `MINIMIZE_BUILD_SYSROOT=off` and `--sysroot=<prebuilt sysroot>`; the test then translates and
  runs, and the variable still reaches the translated crate.

### M13. Deeply nested enums take exponential time (confirmed: already upstream)

- **Symptom:** minimize does not finish within 120 s.
- **Evidence:** rustc-ui `enum/issue-42747`: 28 nested enums, each with 4 variants holding the
  previous one (rust-lang/rust#42747 was the same exponential blow-up in rustc).
- **Cause:** MiniRust types are trees with no names (spec/lang/types.md), so each level holds
  four copies of the previous one. Measured: time, memory and JSON size grow 4x per level
  (depth 8: 3.6 s, 2.9 GB, 66 MB; 9: 15 s, 11 GB, 264 MB; 10: 121 s, 30 GB, 1 GB). The test needs
  depth 28. MiniRust-to-Lean's JSON importer would meet the same blow-up.
- **Upstream:** already [#209](https://github.com/minirust/minirust/issues/209) ("Rust-to-MiniRust translation can blow up exponentially",
  the same program); the discussion there proposes hash-consing and memoization in specr.

### M14. Dropping an unsized place gives an ill-formed program (confirmed)

- **Symptom:** `program not well-formed (this is a bug in minimize): ValueExpr::AddrOf:
  mismatched metadata kind`.
- **Evidence:** `let b: Box<[Box<u8>]> = Box::new([Box::new(1)]);` and `vec![vec![1], vec![2]]`
  (VerificationGym AV-0003, BFS over `Vec<Vec<usize>>`), with patch 11 (allocation) applied:
  before it, these programs stopped earlier, at `__rust_alloc`.
- **Cause:** `bb.rs`, `TerminatorKind::Drop`, the statically resolved case: the pointer passed
  to `drop_in_place::<T>` is `addr_of(place, raw_void_ptr_ty())`, always thin. For an unsized
  `T` (the `[T]` inside a `Box<[T]>`, dropped by the box's drop glue when `T` needs drop),
  `drop_in_place::<[T]>` takes a wide `*mut [T]`, and `AddrOf` of a slice place with a thin
  pointer type is ill-formed. (The `dyn Trait` case already builds a wide pointer.)
- **Fix:** use a raw pointer with the metadata kind of the dropped type
  (`raw_ptr_ty(translate_ty(ty).meta_kind())`). With it, the programs above run as natively.
- **Upstream:** not reported yet. An upstream regression test cannot use `Box::new` (allocation is
  not translated upstream); a custom-MIR `Drop` of a slice place would do.

### M15. A wide pointer in a union loses its metadata (confirmed)

- **Symptom:** `UB: load at type Ptr(Ref { … TraitObject … }) but the data in memory violates the
  language invariant` on valid programs.
- **Evidence:** `let m: MaybeUninit<&dyn Shape> = MaybeUninit::new(&s); m.assume_init()` (Miri:
  runs). Every `for x in [a, b]` over wide pointers reaches it (`array::IntoIter` stores its
  elements as `MaybeUninit<T>`); custom DSTs (patch 18) made that iterator translatable.
- **Cause:** `chunks.rs`, `mark_used_bytes`: a `Type::Ptr` field marks `PTR_SIZE` bytes, so the
  metadata half of a wide pointer (length or vtable pointer) falls outside the union's chunks and
  is lost (uninitialized) when the union is copied.
- **Fix:** mark the pointer type's size (`ty.layout::<DefaultTarget>()`), 16 bytes for a wide
  pointer. Regression test `pass/union_wide_ptr.rs` (`MaybeUninit<&dyn Trait>`,
  `MaybeUninit<&[u8]>`, a union with a `&[u8]` field).
- **Upstream:** not reported yet.

### M16. Dropping a `dyn Send` gives an ill-formed program (confirmed)

- **Symptom:** `program not well-formed: UnOp::VTableMethodLookup: invalid operand: method doesn't
  exist in trait` when a trait object without a principal trait (`Box<dyn Send>`,
  `Box<Wrapper<dyn Send + Sync>>`) is dropped.
- **Evidence:** Miri's `pass/issues/issue-26709`; `let _b: Box<dyn Send> = Box::new(x);`.
- **Cause:** `vtable.rs`: `generate_trait` and `generate_vtable` give a trait object type without a
  principal trait no methods at all, but its vtable has the drop glue (rustc's
  `TyCtxt::COMMON_VTABLE_ENTRIES`), and `Drop` calls it.
- **Fix:** add the drop glue in both. Regression test `pass/drop_dyn_auto_trait.rs`.
- **Upstream:** not reported yet.

### M17. Niche-encoded enums with uninhabited variants get wrong discriminants (confirmed)

- **Symptom:** two related ones, for enums that store the tag in a niche and have uninhabited
  variants: the wrong variant is read (`enum Few { First(bool), Uninhabited(!), Last, Beyond }`:
  `First(true)` is read as `Uninhabited`), and `minimize` panics with `something is wrong with this
  enum` when a variant with index 256 or more is built.
- **Evidence:** Miri's `pass/enums` (`more_discriminant_overflow`): a `bool` field gives the niche,
  256 uninhabited variants take no tag value, and the variants after them have a tag in range.
- **Cause:** `enums.rs`, niche encoding: the discriminant is computed with the tag's type
  (`int_from_bits(discr.val, tag_ty)`, here `u8`) instead of the discriminant's type (`isize`), so
  that variant 257 gets discriminant 1 and replaces variant 1 in the map.
  And every tagged variant gets a branch for its tag, including the uninhabited variants outside
  `niche_variants`, whose computed tag is the encoding of another variant.
- **Fix:** use the discriminant's type, as for the other encodings; only the tag is wrapped to the
  tag's type, and only the variants in `niche_variants` get a branch in the discriminator. Regression
  test `pass/enum_niche_uninhabited.rs`.
- **Upstream:** not reported yet.

### M18. `wrapping_offset` that overflows is UB (confirmed)

- **Symptom:** `UB: overflow in unchecked mul` for `ptr.wrapping_offset(isize::MAX)` on a pointer to
  a type of 2 bytes or more. Miri runs it.
- **Evidence:** Miri's `pass/ptr_offset`, `ptr_arith_offset_overflow`.
- **Cause:** `bb.rs`, `arith_offset`: the offset in bytes is computed with `mul_unchecked`, as for
  `offset`, whose overflow is UB. `arith_offset` wraps.
- **Fix:** `build::mul`. It changes the MiniRust program of every caller of `arith_offset`, by that one
  operator. Regression test `pass/wrapping_offset_overflow.rs`.
- **Upstream:** not reported yet.

### M19. Unsized arguments give an ill-formed program (missing feature)

- **Symptom:** `program not well-formed: Terminator::Call: unsized argument type`,
  `ValueExpr::Load: unsized value type` or `Function: unsized local variable`.
- **Evidence:** rustc-ui `unsized-locals/box-fnonce`, `fn/dyn-fn-alignment`,
  `unsized-locals/unsized-exprs-rpass`; mir-opt `inline/unsized_argument`. Calling a
  `Box<dyn FnOnce()>` passes the closure by value as `dyn FnOnce()`.
- **Cause:** MiniRust has no unsized arguments and locals; `minimize` should reject them.
- **Upstream:** not reported yet.

### M20. A trait object's method as a function pointer panics minimize (confirmed)

- **Symptom:** `InstanceKind::Virtual(..) is for direct calls only` for `<dyn Trait>::method` used as
  a `fn` pointer or through a shim.
- **Evidence:** rustc-ui `attributes/fn-align-dyn`, `cast/codegen-object-shim`,
  `const_prop/dont-propagate-generic-instance`.
- **Cause:** a virtual instance has no MIR; rustc reifies it with a `ReifyShim`.
- **Upstream:** not reported yet.

### M21. A constant as the argument tuple of a "rust-call" panics minimize (confirmed)

- **Symptom:** `Expected Move or Copy operand for rust-call tuple argument` (`bb.rs`).
- **Evidence:** rustc-ui `moves/bycopy_untupled` (a closure called with a promoted argument tuple).
- **Upstream:** not reported yet.

## MiniRust spec

No confirmed bug. The interpreter port reads every line of the spec and turns every spec panic
into `Outcome.specPanic` (`docs/DEVIATIONS.md`). No well-formed test has reached one.

### S1. Formatting a runtime value is UB: `repr(transparent)` is not ABI-compatible (known spec gap)

- **Symptom:** UB "call ABI violation: argument types are not compatible" on valid programs
  that format a value at run time: `x.to_string()`, `format!("{}", x)`, `format!("{:?}", v)`.
  `minirun` and `interp` agree (the port is faithful). A literal argument is fine
  (`format!("{}", 7)`), since rustc inlines it into the string and calls no formatter.
- **Evidence:** idiom probes `display_format`, `debug_format`, `to_string_format`
  (`tools/idiom-probes/`, 2026-12-05). In the suites, 170 translated tests end in this UB: 115 of
  coretests/alloctests, 47 of rustc-ui, 8 of Miri; 163 of them should run normally. With a scratch
  `minirun` that treats a struct whose only sized field is `T` like `T`, tried on 168 of them, 90 give the
  suite's result, 68 do not finish in 120 s, and 10 differ for another reason: 9 are rustc-ui's
  `codegen/equal-pointers-unequal` (they compare addresses), and one is Miri's
  `abi_mismatch_repr_C`, which is UB because the struct is `repr(C)`. So the rule needs the
  attribute, not only the shape of the type.
- **Cause:** `core::fmt::rt::ArgumentType::Placeholder` (rust-src at `f53b654a8`,
  `core/src/fmt/rt.rs`) stores `formatter: unsafe fn(NonNull<()>, &mut Formatter<'_>) -> Result`,
  transmuted from `fn(&T, &mut Formatter<'_>) -> Result`, and calls it with a `NonNull<()>`.
  Rust guarantees this is ABI-compatible (`NonNull` is `repr(transparent)` over a pointer), and
  Miri accepts it. The spec's `check_abi_compatibility` (`spec/lang/step/terminators.md`)
  compares a `Tuple` (the struct `NonNull`) with a `Ptr` (`&T`) and says no. Its own FIXME
  says: "we do not reflect `repr(transparent)`, let alone `Option<&T>` being compatible with
  `*const T`".
- **Fix (upstream's choice):** in the spec, treat a struct whose only non-1-ZST field is `T` as
  ABI-compatible with `T` (Rust's rule for `repr(transparent)`; the type would need to record
  the attribute, or MiniRust accepts every such struct). A spec change, so it would be ported
  to Lean after upstream accepts it. No minimize workaround is planned.
- **Upstream:** no existing issue (searched 2026-12-05). Not reported (one or two
  issues at a time, after the open ones are resolved).

Open questions, which are semantic choices to raise as *issues*, not bugs. MiniRust and Miri
disagree on these, and the Rust reference arguably sides with Miri:

| Test(s) | Miri | MiniRust | Question |
|---|---|---|---|
| Miri `fail/overlapping_assignment`, `…_aggregate` | UB | runs | Should an assignment whose source and destination overlap be UB, as MIR says? **Not raised:** the MIR rule itself is "Needs clarification" (rustc's `StatementKind::Assign` docs, rust-lang/rust#68364), only custom MIR produces such an assignment, and MiniRust's `Assign` (evaluate the value, then store) is a coherent choice for that open question. |
| Miri `fail/static_memory_modification2`, `…3` | UB | runs | Should immutable statics be read-only memory? MiniRust's `Global` has no mutability. **Not raised:** with Tree Borrows MiniRust reports these (MIR reaches statics and literals through `&T` constants: "local write of Frozen reference"), also a direct write to an immutable `static` through `&raw const X as *mut i32`. Only the basic model, which has no aliasing UB by design, runs them. |
| Miri `fail/enum-set-discriminant-niche-variant-wrong` | UB | runs | Should `SetDiscriminant` check that the variant's data is consistent with its niche? **Already upstream:** [#178](https://github.com/minirust/minirust/issues/178) (also [#179](https://github.com/minirust/minirust/issues/179), [#288](https://github.com/minirust/minirust/issues/288)). |
| Miri `fail/validity/invalid_char`, `nonzero`; rustc-ui `precondition-checks/char-from_u32_unchecked`, `nonnull` | UB / abort | runs | `char` and pattern types (`NonZero`, `NonNull`) are translated without their validity ranges (FIXMEs in minimize's `ty.rs`). A known minimize gap, listed in docs/FEATURES.md. **Already upstream:** [#191](https://github.com/minirust/minirust/issues/191) ("Add support for 'char'"). |

### S2. A zero-sized field after a field at the same offset is "overlapping" (confirmed)

- **Symptom:** `program not well-formed: Type::Tuple: overlapping fields` for
  `enum J { Keep(i32, ()), Skip(i32, ()) }` (rustc-ui `macros/macro-tt-followed-by-seq`).
- **Cause:** `spec/lang/well-formed.md`, `Type::check_wf`: the fields are sorted by offset only and
  each must start after the end of the one before. rustc puts both fields at offset 4, so the `()`
  comes after an `i32` that ends at 8, though it has no bytes. The order of the fields in the
  tuple is their index, so `minimize` cannot swap them.
- **Fix:** skip zero-sized fields in the overlap check, or sort by offset and size. `interp` has
  the same check, as a port of the spec.
- **Upstream:** not reported yet.

## minirun

No bug found. Its crash on int-to-pointer casts (libspecr's `predict` is not implemented in the
Rust backend: 44 Miri, 8 rustc-ui and 1 mir-opt tests) is a known gap, not a wrong answer.
`interp` implements `predict` (angelic choice).

## Miri

No bug found. This project uses Miri's expected results (its `.stderr`/`.stdout` files) as an
oracle, and has not yet compared Miri with an independent oracle (the native binary, or
`interp` on the same program). Every Miri-vs-MiniRust difference found so far is either a model
difference (Stacked vs Tree Borrows, 47 tests), a Miri flag that MiniRust has no counterpart
for, or one of the questions above.
