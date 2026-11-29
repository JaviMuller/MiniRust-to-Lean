import MiniRustLean.Proof.Attr
import MiniRustLean.Proof.Monad

/-!
# The `minirust_unfold` simp set

Registers the defining equations of the interpreter (and of the libspecr helpers it uses) in
the simp set `minirust_unfold`. Unfolding with this set and the `MachineM.run'` equations of
`MiniRustLean.Proof.Monad` executes a concrete program symbolically, with the oracle and the
fuel left abstract.
-/

namespace MiniRust
open Machine

attribute [minirust_unfold]
  -- interpreter loop
  runProgram runSteps
  -- prelude / target
  T x86_64 Target.valid_size Int.inBounds Int.bringInBounds Size.bits Size.alignTo
  Align.isAligned Size.fromBytes? Align.fromBytes? IntDistribution.contains
  throwUB throwAbort throwMachineStop throwMemoryLeak throwDeadlock specPanic unsupported
  unwrapOr ensureElseUB Map.get? Map.contains Map.remove Map.insert Map.keys
  -- memory
  AbstractByte.data AbstractByte.provenance_frag Option.bind
  ConcurrentMemory.new BasicMemory.new ConcurrentMemory.allocate BasicMemory.allocate
  BasicMemory.allocDistr BasicMemory.allocHint ConcurrentMemory.deallocate BasicMemory.deallocate
  ConcurrentMemory.store BasicMemory.store ConcurrentMemory.load BasicMemory.load
  ConcurrentMemory.deinit ConcurrentMemory.dereferenceable BasicMemory.dereferenceable
  BasicMemory.check_ptr ConcurrentMemory.leak_check BasicMemory.leak_check
  ConcurrentMemory.reset_accesses ConcurrentMemory.check_data_races Allocation.size
  IntPtrCast.new
  -- types and layout
  Ty.layout Ty.expectSize Ty.expectAlign TupleHeadLayout.head_size_and_align
  LayoutStrategy.size? LayoutStrategy.align? LayoutStrategy.is_sized unit_type unit_value
  PtrType.meta_kind PtrType.safe_pointee PtrType.as_wide_pair LayoutStrategy.meta_kind
  IntType.can_represent IntType.bring_in_bounds IntType.align
  -- machine helpers
  Machine.empty activeThread curFrame Thread.curFrame getCurFrame mutateActiveThread
  setCurFrame tryMutateCurFrame pushFrame popFrame StackFrame.jumpToBlock withMem memAllocate
  memDeallocate memStore memLoad memDeinit fn_from_ptr compute_size compute_align
  compute_size_and_align
  -- representation
  Ty.encode Ty.decode encodeInt decodeInt encodePtr decodePtr encode_ptr decode_ptr
  check_value check_ptr check_ptr_metadata typed_store typed_load transmute
  writeSubsliceAtIndex subsliceWithLength
  -- operators, expressions, statements, intrinsics, terminators
  eval_un_op eval_bin_op eval_int_un_op eval_int_bin_op eval_cast_op eval_rel_op
  eval_constant place_load ptrOffsetInbounds eval_value eval_place
  place_store retag_val storage_live storage_dead eval_statement
  exit eval_print eval_intrinsic
  check_abi_compatibility jump_to_block prepare_for_inplace_passing eval_argument create_frame
  eval_call terminate_active_thread deallocate_locals eval_terminator
  -- machine
  new_thread init reset_data_race_tracking step
  -- equality
  Ty.beq Discriminator.beq Map.beqUnordered
  -- pointers, layout and helpers used by the step functions
  ThinPointer.widen ThinPointer.wrapping_offset TupleHeadLayout.tail_offset
  TupleHeadLayout.full_size_and_align TupleHeadLayout.capped_tail_align
  PointerMetaKind.ty PointerMetaKind.decode_value PointerMetaKind.encode_as_value
  IntType.usize_ty IntType.with_overflow IntType.I8 IntType.I32 Ty.meta_kind
  vtable_lookup vtable_from_ptr findVariant findChild decode_discriminant encode_discriminant
  ptr_offset_inbounds ptr_offset_wrapping ConcurrentMemory.signed_dereferenceable
  BasicMemory.signed_dereferenceable compare_ptr compareBool eval_count_ones
  Endianness.encode Endianness.decode decodeMetaField load_raw_data
  Int.rdiv Int.rrem Int.remEuclid

attribute [minirust_unfold] MachineM.run'_pick_start1 MachineM.run'_pick_zero

/-- `==` from a `DecidableEq` instance is `decide (a = b)`; `simp` then decides equalities of
concrete names with the `injEq` lemmas. -/
@[minirust_unfold] theorem beq_of_decEq {α : Type} [DecidableEq α] (a b : α) :
    (a == b) = decide (a = b) := rfl

/-! ### The `Result` (`Except Outcome`) monad -/

section ExceptLemmas
variable {α β : Type}

@[minirust_unfold] theorem except_pure (a : α) : (pure a : Result α) = .ok a := rfl
@[minirust_unfold] theorem except_bind_ok (a : α) (f : α → Result β) :
    (Except.ok a >>= f) = f a := rfl
@[minirust_unfold] theorem except_bind_error (e : Outcome) (f : α → Result β) :
    (Except.error e >>= f : Result β) = .error e := rfl
@[minirust_unfold] theorem except_throwThe (e : Outcome) :
    (throwThe Outcome e : Result α) = .error e := rfl
@[minirust_unfold] theorem except_throw (e : Outcome) : (throw e : Result α) = .error e := rfl
@[minirust_unfold] theorem except_map_ok (a : α) (f : α → β) :
    (f <$> (Except.ok a : Result α)) = .ok (f a) := rfl
@[minirust_unfold] theorem except_map_error (e : Outcome) (f : α → β) :
    (f <$> (Except.error e : Result α)) = .error e := rfl
@[minirust_unfold] theorem except_bind_ite (c : Prop) [Decidable c] (x y : Result α)
    (f : α → Result β) : ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

end ExceptLemmas

/-- The hand-written equalities behind `==` on types and discriminators. -/
@[minirust_unfold] theorem Ty.beq_eq (a b : Ty) : (a == b) = Ty.beq a b := rfl
@[minirust_unfold] theorem Discriminator.beq_eq (a b : Discriminator) :
    (a == b) = Discriminator.beq a b := rfl

/-- Printing integers (`format!("{}\n", i)`): `toString` on `Int` is `Int.repr`. -/
@[minirust_unfold] theorem int_repr_ofNat (n : Nat) : Int.repr (n : Int) = Nat.repr n := rfl

/-- Casts of small numerals (core has no simp lemma for these without Mathlib). -/
@[minirust_unfold] theorem natCast_zero_int : ((0 : Nat) : Int) = 0 := rfl
@[minirust_unfold] theorem natCast_one_int : ((1 : Nat) : Int) = 1 := rfl

/-- Array literals: evaluate `any` element by element (instead of `Array.any_eq_true`'s `∃`). -/
@[minirust_unfold] theorem array_any_toArray {α : Type} (l : List α) (p : α → Bool) :
    l.toArray.any p = l.any p := by
  simp

-- list helpers that the interpreter uses on concrete lists
attribute [minirust_unfold] List.lookup List.find? List.findSome? List.filter

end MiniRust

/-! ## Evaluation of ground list and array constructors

`Endianness.encode` and `BasicMemory.store` iterate over `List.range n` and start from
`Array.replicate n x`; with a literal `n` these are evaluated to literals so that `simp` can run
the iteration. -/

namespace MiniRust.Simprocs
open Lean Meta

/-- `List.range n` for a literal `n`, as a list literal. -/
dsimproc [minirust_unfold] reduceListRange (List.range _) := fun e => do
  let_expr List.range n ← e | return .continue
  let some n ← Nat.fromExpr? n | return .continue
  if n > 4096 then return .continue
  let l ← mkListLit (mkConst ``Nat) ((List.range n).map mkNatLit)
  return .done l

/-- `Array.replicate n x` for a literal `n`, as an array literal. -/
dsimproc [minirust_unfold] reduceArrayReplicate (Array.replicate _ _) := fun e => do
  let_expr Array.replicate α n x ← e | return .continue
  let some n ← Nat.fromExpr? n | return .continue
  if n > 4096 then return .continue
  let l ← mkListLit α (List.replicate n x)
  return .done (← mkAppM ``List.toArray #[l])

end MiniRust.Simprocs
