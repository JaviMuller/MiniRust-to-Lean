# Upstream bugs found (MiniRust, minimize, minirun, Miri)

Bugs only: places where an upstream tool gives a *wrong* answer or crashes on valid input. Missing
features are in `docs/FEATURES.md`, and semantic choices are listed below as open questions.
Each entry gives the evidence, the root cause where it was confirmed by reading the code, and a
fix to propose. The aim is to fix them later and open pull requests or issues upstream:
[minirust/minirust](https://github.com/minirust/minirust) for the spec, `minimize`, `minirun` and
libspecr, and [rust-lang/miri](https://github.com/rust-lang/miri) for Miri. Nothing under
`upstream/` is edited (CLAUDE.md, rule 1): a fix goes in `patches/` and is applied to a copy, or
goes directly into the upstream PR.

Status words:
- **confirmed**: the root cause was read in the code at the pinned commit (MiniRust `d55ab41`)
  and matches every failing test;
- **suspected**: the symptom is real, the cause is not yet established.

Found so far (2026-12-04): 10 confirmed in `minimize`, 3 suspected in `minimize`, 0 in the
MiniRust spec, 0 in `minirun` (beyond libspecr's missing `predict`, a known gap), 0 in Miri.

## minimize (Rust MIR → MiniRust translator)

### M1. `Drop` terminators drop their unwind action (confirmed)

- **Symptom:** a panic inside drop glue becomes UB in MiniRust ("unwinding from a function where
  the caller did not specify an unwind_block"), where Rust continues unwinding or aborts.
- **Evidence:** Miri `fail/panic/double_panic` (expected: abort; minirun: UB).
- **Cause:** `tooling/minimize/src/bb.rs`, `translate_terminator`, the `TerminatorKind::Drop`
  arm builds `Terminator::Call { …, unwind_block: None }` and ignores the MIR terminator's
  `unwind` field. Calls do it right (`translate_unwind_action`).
- **Fix:** `unwind_block: Some(self.translate_unwind_action(*unwind, bb))`, as for calls.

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

### M5. `Box` with a non-ZST allocator gives an ill-formed program (confirmed)

- **Symptom:** ill-formed program: "PlaceExpr::Field: expression does not match type".
- **Evidence:** Miri `fail/dangling_pointers/deref_dangling_box`,
  `fail/validity/box-custom-alloc-dangling-ptr`, `fail/validity/box-custom-alloc-invalid-alloc`.
- **Cause:** `ty.rs`, `translate_ty`, translates every `Box<T, A>` as MiniRust's `Box` pointer
  type, so the allocator field is dropped. MIR still projects the fields of the `Box` struct
  (`.0`, `.1`), which MiniRust rejects on a pointer type.
- **Fix:** translate `Box<T, A>` with a non-ZST `A` as a struct (pointer field plus
  allocator), or reject it with a clear error.

### M6. `Rvalue::Discriminant` on a non-enum type gives an ill-formed program (confirmed)

- **Symptom:** ill-formed program: "ValueExpr::GetDiscriminant: invalid type".
- **Evidence:** rustc-ui `enum-discriminant/discriminant_value-wrapper` (native: stop).
- **Cause:** `rvalue.rs` translates `Rvalue::Discriminant(place)` as
  `ValueExpr::GetDiscriminant` for any type. MIR allows it on non-enum types, where its value is
  0 (`discriminant_value::<T>` for a struct `T`), but the spec defines `GetDiscriminant` only
  for enums.
- **Fix:** for a non-enum place, emit the constant 0 of the discriminant type
  (`ty.discriminant_ty`).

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

### M8. A `main` that returns a value is called with the wrong return type (confirmed)

- **Symptom:** UB, "call ABI violation: return types are not compatible", on valid programs.
- **Evidence:** Miri `pass/main_result`; 5 rustc-ui tests (`mismatch_class` "main returning a
  value").
- **Cause:** `program.rs`, `mk_start_fn` calls the entry function with a unit return place. It
  ignores `main`'s return type (`Result<(), E>`, `ExitCode`, any `Termination`). A silent
  mistranslation is worse than a refusal: the program gets a wrong verdict.
- **Fix:** call `std::rt::lang_start` (or the `Termination::report` of the return type) the way
  rustc's entry point does, or reject `main` with a non-unit return type.

### M9. Drop of a type without drop glue through a null pointer is UB (suspected)

- **Symptom:** UB "Value::Ptr: null safe pointer". Rust says a `Drop` of a type without drop
  glue is a no-op, and Miri passes.
- **Evidence:** Miri `pass/drop_type_without_drop_glue` (custom MIR: `Drop(*ptr)` with `ptr`
  null and then 1, type `i32`).
- **Likely cause:** `bb.rs`, the `Drop` arm, always emits a call of
  `drop_in_place::<T>(&raw *place)`, even when `T` has no drop glue. The error says a safe
  pointer is null somewhere on that path. To establish: whether the shim's argument or the
  place evaluation carries the safe-pointer type. The fix is probably to emit a `Goto` when
  `!ty.needs_drop()`.

### M10. Memory blow-up on a huge array of ZSTs (suspected)

- **Symptom:** minimize exceeds 8 GiB and is killed.
- **Evidence:** Miri `pass/stacked_borrows/zst-field-retagging-terminates`
  (`[(); usize::MAX]`; Miri's test checks that this terminates).
- **Likely cause:** some step in minimize is linear in the array length. To find: run it
  without the memory limit under a profiler, and check `cells_in_sized_ty`, whose
  `vec![0; count]` is only reached for non-empty cells, and the constant translation of the
  array.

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

### M13. Deeply nested enums take exponential time (suspected)

- **Symptom:** minimize does not finish within 120 s.
- **Evidence:** rustc-ui `enum/issue-42747`: 28 nested enums, each with 4 variants holding the
  previous one (rust-lang/rust#42747 was the same exponential blow-up in rustc).
- **Likely cause:** MiniRust types are trees with no names (spec/lang/types.md), and the JSON
  format writes them inline. Any traversal without sharing, such as serialisation, layout or
  the well-formedness check, visits 4^27 nodes. To establish: which traversal it is. If it is
  the representation itself, this is an issue for the spec (named or shared types), not a
  one-line fix. MiniRust-to-Lean's JSON importer would meet the same blow-up.

## MiniRust spec

No confirmed bug. The interpreter port reads every line of the spec and turns every spec panic
into `Outcome.specPanic` (`docs/DEVIATIONS.md`). No well-formed test has reached one.

Open questions, which are semantic choices to raise as *issues*, not bugs. MiniRust and Miri
disagree on these, and the Rust reference arguably sides with Miri:

| Test(s) | Miri | MiniRust | Question |
|---|---|---|---|
| Miri `fail/overlapping_assignment`, `…_aggregate` | UB | runs | Should an assignment whose source and destination overlap be UB, as MIR says? |
| Miri `fail/static_memory_modification2`, `…3` | UB | runs | Should immutable statics be read-only memory? MiniRust's `Global` has no mutability. |
| Miri `fail/enum-set-discriminant-niche-variant-wrong` | UB | runs | Should `SetDiscriminant` check that the variant's data is consistent with its niche? |
| Miri `fail/validity/invalid_char`, `nonzero`; rustc-ui `precondition-checks/char-from_u32_unchecked`, `nonnull` | UB / abort | runs | `char` and pattern types (`NonZero`, `NonNull`) are translated without their validity ranges (FIXMEs in minimize's `ty.rs`). A known minimize gap, listed in docs/FEATURES.md. |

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
