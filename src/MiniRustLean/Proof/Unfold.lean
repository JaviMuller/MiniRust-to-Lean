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
  Ty.encode Ty.decode decodeBool encodeInt decodeInt encodePtr decodePtr encode_ptr decode_ptr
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

/-! ## Facts about oracle answers

The validity condition of an allocation address (`BasicMemory.allocPred`) is opened into
arithmetic facts, so that the hypotheses produced by symbolic execution can be used by `omega`
(for instance, to show that `addr + offset` does not wrap around). -/

namespace MiniRust

/-- Offsets of a pointer into its allocation: `ptr.addr - alloc.addr` with `ptr.addr =
alloc.addr + k`. -/
@[minirust_unfold] theorem int_add_sub_cancel_left (a b : Int) : a + b - a = b := by omega
@[minirust_unfold] theorem int_add_sub_add_left (a b c : Int) : a + b - (a + c) = b - c := by omega
@[minirust_unfold] theorem int_sub_add_cancel_left (a b : Int) : a - (a + b) = -b := by omega

/-- `Int.inBounds x .Unsigned sz` is `x == x % 2 ^ bits`: state it as linear bounds, which
`omega` (and the `x % n` simproc below) can use. -/
@[minirust_unfold] theorem eq_emod_self_iff (x m : Int) (hm : 0 < m) :
    (x = x % m) ↔ 0 ≤ x ∧ x < m := by
  constructor
  · intro h
    have h1 := Int.emod_nonneg x (Int.ne_of_gt hm)
    have h2 := Int.emod_lt_of_pos x hm
    omega
  · intro ⟨h1, h2⟩
    exact (Int.emod_eq_of_lt h1 h2).symm

@[minirust_unfold] theorem emod_eq_self_iff (x m : Int) (hm : 0 < m) :
    (x % m = x) ↔ 0 ≤ x ∧ x < m := by
  rw [eq_comm]; exact eq_emod_self_iff x m hm

/-- The new allocation does not overlap a live one (kept folded: proofs about addresses only
need the arithmetic facts of `allocPred_eq_true`, and unfolding this costs a case split per
allocation). -/
def noOverlap (mem : BasicMemory) (a : Int) (size : Size) : Bool :=
  !mem.allocations.any (fun x => x.live && x.overlaps a size)

@[minirust_unfold] theorem allocPred_eq_true (T : Target) (mem : BasicMemory) (size : Size)
    (align : Align) (a : Int) :
    BasicMemory.allocPred T mem size align a = true ↔
      0 < a ∧ Align.isAligned align a = true ∧ Int.inBounds (a + size) .Unsigned T.PTR_SIZE = true ∧
        noOverlap mem a size = true := by
  unfold BasicMemory.allocPred noOverlap
  by_cases h1 : a ≤ 0
  · simp only [h1, ite_true, Bool.false_eq_true, false_iff, not_and]; intro h; omega
  · have h1' : 0 < a := by omega
    simp only [h1, ite_false, h1', true_and]
    cases Align.isAligned align a <;> cases Int.inBounds (a + size) .Unsigned T.PTR_SIZE <;>
      cases mem.allocations.any (fun x => x.live && x.overlaps a size) <;> simp

end MiniRust

namespace MiniRust.Simprocs
open Lean Meta

/-- The hypotheses the `omega`-backed simprocs may use: the top-level hypotheses of the goal,
set by `minirust_exec` for the duration of its `simp` call. Restricting the facts to these (and
not the local context at the simproc's position) keeps the simprocs' results independent of the
position, which `simp`'s cache assumes; with local binders as facts, a cached proof could mention
a variable that is out of scope where the result is reused. -/
initialize omegaFacts : IO.Ref (Array FVarId) ← IO.mkRef #[]

/-- Prove the proposition `p` with `omega` from the facts in `omegaFacts`; `none` if it fails. -/
def proveByOmega (p : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let facts := (← omegaFacts.get).filter lctx.contains |>.map mkFVar
  if facts.isEmpty then return none
  let g ← mkFreshExprSyntheticOpaqueMVar p
  try
    let some g' ← g.mvarId!.falseOrByContra | return none
    g'.withContext do
      -- `falseOrByContra` may add the negated goal as a hypothesis: use it too.
      let extra := (← getLocalHyps).filter fun h => !lctx.contains h.fvarId!
      Lean.Elab.Tactic.Omega.omega (facts ++ extra).toList g'
    -- As the `omega` tactic does: the proof may mention `let` variables created by `omega`, so
    -- close it into an auxiliary theorem with `zetaDelta`.
    return some (← mkAuxTheorem p (← instantiateMVars g) (zetaDelta := true))
  catch _ => return none

/-- `x % n = x` for an integer literal `n > 0` when `0 ≤ x < n` follows from the hypotheses by
`omega` (pointer arithmetic modulo `2 ^ 64` on addresses that are known to be in range). -/
simproc [minirust_unfold] reduceIntEmodBounded ((_ : Int) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ x n ← e | return .continue
  let some nv := n.int? | return .continue
  if nv ≤ 0 || x.int?.isSome then return .continue
  let zero := mkIntLit 0
  let some h1 ← proveByOmega (← mkAppM ``LE.le #[zero, x]) | return .continue
  let some h2 ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := x, proof? := some (← mkAppM ``Int.emod_eq_of_lt #[h1, h2]) }

/-- Decide the proposition `p` with `omega` from the local hypotheses: `some (true, proof of p)`,
`some (false, proof of ¬p)`, or `none`. -/
def decideByOmega (p : Expr) : MetaM (Option (Bool × Expr)) := do
  if let some h ← proveByOmega p then return some (true, h)
  if let some h ← proveByOmega (mkNot p) then return some (false, h)
  return none

/-- Rewrite a comparison to `True`/`False` when `omega` decides it from the hypotheses. -/
def omegaCmpStep (e : Expr) : MetaM Simp.Step := do
  unless e.hasFVar do return .continue
  match ← decideByOmega e with
  | some (true, h) => return .done { expr := mkConst ``True, proof? := some (← mkAppM ``eq_true #[h]) }
  | some (false, h) => return .done { expr := mkConst ``False, proof? := some (← mkAppM ``eq_false #[h]) }
  | none => return .continue

/-- Integer `≤` between terms with variables (addresses, offsets), decided by `omega` from the
hypotheses about oracle answers. -/
simproc [minirust_unfold] reduceIntLeByOmega ((_ : Int) ≤ _) := fun e => omegaCmpStep e

/-- Integer `<`, as `reduceIntLeByOmega`. -/
simproc [minirust_unfold] reduceIntLtByOmega ((_ : Int) < _) := fun e => omegaCmpStep e

end MiniRust.Simprocs
