import MiniRustLean.Proof.Attr
import MiniRustLean.Proof.Monad
import Std.Sync.Mutex
import Mathlib.Tactic.SplitIfs

/-!
# The `minirust_unfold` simp set

Registers the defining equations of the interpreter (and of the libspecr helpers it uses) in
the simp set `minirust_unfold`. Unfolding with this set and the `MachineM.run'` equations of
`MiniRustLean.Proof.Monad` executes a concrete program symbolically, with the oracle and the
fuel left abstract.
-/

namespace MiniRust
variable {M : Type} [Memory M]
open Machine

/-! ### `Ty.Tuple` with a field list that is a variable

The executor decodes a tuple and compares two tuples' ABI field by field, which needs the field
list to be a literal. For a struct whose fields are a parameter (a summary for every payload type,
`Proof/TypedCopy.lean`) the two functions must stay folded, so that the summary's hypotheses about
the payload's type rewrite them: their equations for `Ty.Tuple` are given per list constructor. -/

/-- `Ty.decode` of a tuple without sized fields. -/
theorem Ty.decode_tuple_nil {P : Type} [DecidableEq P] (h : TupleHeadLayout) (u : Option Ty)
    (bytes : List (AbstractByte P)) :
    (Ty.Tuple [] h u).decode bytes = (do
      if u.isSome then specPanic "decode of Type::Tuple with unsized field"
      let (size, _) := h.head_size_and_align
      if bytes.length != size then specPanic "decode of Type::Tuple with invalid length"
      pure (some (.Tuple []))) := by
  rw [Ty.decode]; rfl

/-- `Ty.decode` of a tuple with a field (`Ty.decode`'s equation, for `::`). -/
theorem Ty.decode_tuple_cons {P : Type} [DecidableEq P] (p : Offset × Ty) (fs : List (Offset × Ty))
    (h : TupleHeadLayout) (u : Option Ty) (bytes : List (AbstractByte P)) :
    (Ty.Tuple (p :: fs) h u).decode bytes = (do
      if u.isSome then specPanic "decode of Type::Tuple with unsized field"
      let (size, _) := h.head_size_and_align
      if bytes.length != size then specPanic "decode of Type::Tuple with invalid length"
      let vals ← (p :: fs).attach.mapM fun ⟨(offset, ty), _⟩ => do
        let sz ← ty.expectSize "WF ensures all sized tuple fields are sized"
        ty.decode (subsliceWithLength bytes offset sz)
      pure ((vals.mapM id).map .Tuple)) := Ty.decode.eq_4 ..

/-- `check_abi_compatibility` of two tuples, the first without sized fields. -/
theorem check_abi_tuple_nil (fs : List (Offset × Ty)) (h h' : TupleHeadLayout) (u u' : Option Ty) :
    check_abi_compatibility (Ty.Tuple [] h u) (Ty.Tuple fs h' u') =
      (([] : List (Offset × Ty)).length == fs.length &&
        h.head_size_and_align.1 == h'.head_size_and_align.1 &&
        h.head_size_and_align.2 == h'.head_size_and_align.2) := by
  rw [check_abi_compatibility]; simp

/-- `check_abi_compatibility` of two tuples, the first with a field. -/
theorem check_abi_tuple_cons (p : Offset × Ty) (ps fs : List (Offset × Ty)) (h h' : TupleHeadLayout)
    (u u' : Option Ty) :
    check_abi_compatibility (Ty.Tuple (p :: ps) h u) (Ty.Tuple fs h' u') =
      ((p :: ps).length == fs.length &&
        ((p :: ps).attach.zip fs).all (fun (⟨(co, cty), _⟩, (eo, ety)) =>
          co == eo && check_abi_compatibility cty ety) &&
        h.head_size_and_align.1 == h'.head_size_and_align.1 &&
        h.head_size_and_align.2 == h'.head_size_and_align.2) := check_abi_compatibility.eq_4 ..

attribute [minirust_unfold]
  -- interpreter loop
  runProgram runSteps
  -- prelude / target
  T x86_64 Target.valid_size Int.inBounds Int.bringInBounds Size.bits Size.alignTo
  Align.isAligned Size.fromBytes? Align.fromBytes? IntDistribution.contains
  throwUB throwAbort throwMachineStop throwMemoryLeak throwDeadlock specPanic
  unwrapOr ensureElseUB Map.get? Map.contains Map.remove Map.insert Map.keys
  -- memory
  AbstractByte.data AbstractByte.provenance_frag Option.bind
  ConcurrentMemory.new BasicMemory.new BasicMemory.allocate
  -- the allocation list: push/set unfold to `ofArray` of the updated array; `ofArray` itself stays
  -- folded (its cached top is never computed in proofs)
  AllocList.push AllocList.set AllocList.ofArray_arr
  -- `allocHint` stays folded: it is only advice for the test oracle, a proof never needs its value
  -- (the whole oracle answer becomes a variable, `minirust_gen_picks`), and unfolded it holds the
  -- previous allocation's address, i.e. the previous answer, so the answers nest in each other
  BasicMemory.allocDistr ConcurrentMemory.deallocate BasicMemory.deallocate
  -- `BasicMemory.store` through `BasicMemory.store_eq` (its byte loop as `storeBytes`)
  ConcurrentMemory.store ConcurrentMemory.load BasicMemory.load
  ConcurrentMemory.deinit ConcurrentMemory.dereferenceable
  ConcurrentMemory.retag_ptr ConcurrentMemory.end_call Memory.signed_dereferenceable
  BasicMemory.check_ptr ConcurrentMemory.leak_check BasicMemory.leak_check
  ConcurrentMemory.reset_accesses ConcurrentMemory.check_data_races Allocation.size
  IntPtrCast.new IntPtrCast.expose IntPtrCast.int2ptr
  -- types and layout
  Variant.ty Variant.tagger Ty.layout Ty.expectSize Ty.expectAlign TupleHeadLayout.head_size_and_align
  LayoutStrategy.size? LayoutStrategy.align? LayoutStrategy.is_sized unit_type unit_value
  PtrType.meta_kind PtrType.safe_pointee PtrType.as_wide_pair LayoutStrategy.meta_kind
  IntType.can_represent IntType.bring_in_bounds IntType.align
  -- machine helpers
  Machine.empty activeThread curFrame Thread.curFrame getCurFrame mutateActiveThread
  setCurFrame tryMutateCurFrame pushFrame popFrame StackFrame.jumpToBlock
  retagPtr fn_from_ptr compute_size compute_align
  compute_size_and_align
  -- representation
  Ty.encode Ty.decode.eq_1 Ty.decode.eq_2 Ty.decode.eq_3 Ty.decode_tuple_nil Ty.decode_tuple_cons
  Ty.decode.eq_5 Ty.decode.eq_6 Ty.decode.eq_7 Ty.decode.eq_8 Ty.decode.eq_9 encodeInt decodeInt encodePtr decodePtr encode_ptr decode_ptr
  check_value check_ptr check_ptr_metadata typed_store typed_load transmute
  writeSubsliceAtIndex subsliceWithLength
  -- operators, expressions, statements, intrinsics, terminators
  eval_un_op eval_bin_op eval_int_un_op eval_int_bin_op eval_cast_op eval_rel_op
  eval_constant place_load ptrOffsetInbounds eval_value eval_place
  place_store retag_val storage_live storage_dead eval_statement
  exit eval_print eval_intrinsic syncThread spawn join lock_create lock_acquire
  lock_release expectInt
  check_abi_compatibility.eq_1 check_abi_compatibility.eq_2 check_abi_compatibility.eq_3
  check_abi_tuple_nil check_abi_tuple_cons check_abi_compatibility.eq_5 check_abi_compatibility.eq_6
  check_abi_compatibility.eq_7 check_abi_compatibility.eq_8 jump_to_block prepare_for_inplace_passing eval_argument create_frame
  eval_call terminate_active_thread deallocate_locals eval_terminator
  -- machine
  new_thread init reset_data_race_tracking step
  -- equality
  Ty.beq Ty.fieldsBeq Ty.optBeq Ty.variantsBeq Variant.beqLookup Discriminator.beq
  Discriminator.childrenBeq Map.beqUnordered
  -- pointers, layout and helpers used by the step functions
  ThinPointer.widen ThinPointer.wrapping_offset TupleHeadLayout.tail_offset
  TupleHeadLayout.full_size_and_align TupleHeadLayout.capped_tail_align
  PointerMetaKind.ty PointerMetaKind.decode_value PointerMetaKind.encode_as_value
  IntType.usize_ty IntType.with_overflow IntType.I8 IntType.I32 Ty.meta_kind
  vtable_lookup vtable_from_ptr findVariant findChild decode_discriminant encode_discriminant
  ptr_offset_inbounds ptr_offset_wrapping ConcurrentMemory.signed_dereferenceable
  compare_ptr compareBool eval_count_ones
  Endianness.encode Endianness.decode decodeMetaField load_raw_data
  Int.rdiv Int.rrem Int.remEuclid

attribute [minirust_unfold] MachineM.run'_pick_start1 MachineM.run'_pick_zero MachineM.run'_predict
  Oracle.withPredict_pick Oracle.withPredict_predict

/-! Running memory operations (`MiniRustLean.Proof.Monad`): `MemM` code, `allocate` in
`NdMemM`, and putting the final memory back into its owner (`mapK`). -/
attribute [minirust_unfold] MachineM.mapK_mk MachineM.mapK_ite
  MemM.run'_pure MemM.run'_bind MemM.run'_map MemM.run'_seqRight MemM.run'_throw MemM.run'_throw'
  MemM.run'_get MemM.run'_set MemM.run'_modify MemM.run'_modifyGet MemM.run'_ofResult
  MemM.run'_liftResult MemM.run'_ite
  ConcurrentMemory.run'_onMemory Machine.run'_withMem
  NdMemM.ndK_ok NdMemM.ndK_error NdMemM.ndK_ite NdMemM.run'_pure NdMemM.run'_bind NdMemM.run'_map NdMemM.run'_seqRight
  NdMemM.run'_throw NdMemM.run'_get NdMemM.run'_modify NdMemM.run'_ite NdMemM.run'_pick
  ConcurrentMemory.run'_allocate Machine.run'_memAllocate
  Machine.run'_memDeallocate Machine.run'_memStore Machine.run'_memLoad Machine.run'_memDeinit
  Machine.run'_memEndCall_basic Machine.run'_memEndCall

/-! The methods of the basic memory model's `Memory` instance, one equation each (unfolding the
instance itself would put its whole record wherever it appears, types included). -/

section
variable {m : Type → Type} [Monad m] [MonadPick m] (kind : AllocationKind) (size : Size)
  (align : Align) (ptr : ThinPointer BasicProvenance) (mem : BasicMemory)

@[minirust_unfold] theorem basicMemory_new (p : Unit) :
    Memory.new (M := BasicMemory) p = BasicMemory.new := rfl
@[minirust_unfold] theorem basicMemory_allocate :
    (Memory.allocate (M := BasicMemory) kind size align : NdMemM BasicMemory m _) =
      BasicMemory.allocate kind size align () () := rfl
@[minirust_unfold] theorem basicMemory_deallocate :
    Memory.deallocate (M := BasicMemory) ptr kind size align =
      BasicMemory.deallocate ptr kind size align fun extra _ => pure extra := rfl
@[minirust_unfold] theorem basicMemory_store (bytes : Array (AbstractByte BasicProvenance)) :
    Memory.store (M := BasicMemory) ptr bytes align =
      BasicMemory.store ptr bytes align fun extra _ _ => pure extra := rfl
@[minirust_unfold] theorem basicMemory_load :
    Memory.load (M := BasicMemory) ptr size align =
      BasicMemory.load ptr size align fun extra _ _ => pure extra := rfl
@[minirust_unfold] theorem basicMemory_dereferenceable :
    Memory.dereferenceable mem ptr size = (do let _ ← mem.check_ptr ptr size; pure ()) := rfl
@[minirust_unfold] theorem basicMemory_retag_ptr (frame_extra : Unit)
    (p : Pointer BasicProvenance) (ty : PtrType) (fn_entry iw : Bool)
    (lookup : ThinPointer BasicProvenance → Result VTable) :
    Memory.retag_ptr (M := BasicMemory) frame_extra p ty fn_entry iw lookup =
      pure (p, frame_extra) := rfl
@[minirust_unfold] theorem basicMemory_new_call :
    Memory.new_call (M := BasicMemory) = () := rfl
@[minirust_unfold] theorem basicMemory_end_call (extra : Unit) :
    Memory.end_call (M := BasicMemory) extra = pure () := rfl
@[minirust_unfold] theorem basicMemory_leak_check :
    Memory.leak_check mem = mem.leak_check := rfl

end

/-- The byte loop of `BasicMemory.store`: `bytes` written over `data` from `off`. A definition of its
own, so that the executor can choose how to run it (`Simprocs.reduceStoreBytes`): byte by byte for
a literal byte list, as one `List` append when the length of `bytes` is symbolic. -/
def storeBytes {α : Type} [Inhabited α] (data : Array α) (off : Nat) (bytes : Array α) : Array α :=
  (List.range bytes.size).foldl (fun d i => d.set! (off + i) bytes[i]!) data

/-- `BasicMemory.store` with its byte loop folded (`storeBytes`). -/
@[minirust_unfold] theorem BasicMemory.store_eq {PE AE : Type} (ptr : ThinPointer (BasicProvenance PE))
    (bytes : Array (AbstractByte (BasicProvenance PE))) (align : Align)
    (handle_extra : AE → PE → Offset → Result AE) :
    BasicMemory.store ptr bytes align handle_extra = (do
      if !Align.isAligned align ptr.addr then throwUB "store to a misaligned pointer"
      let some (id, prov_extra, offset) ← MemM.ofResult (BasicMemory.check_ptr (← get) ptr bytes.size)
        | return
      let some allocation := (← get).allocations.arr[id.id]? | specPanic "invalid AllocId"
      let extra ← MemM.ofResult (handle_extra allocation.extra prov_extra offset)
      let data := storeBytes allocation.data offset bytes
      modify fun mem =>
        { mem with allocations := mem.allocations.set id.id { allocation with data, extra } }) := rfl

/-- Writing `n` bytes of `B` at offset `off` of an array: the positions `off .. off + n` get them,
the others stay. -/
theorem foldl_set_range {α : Type} [Inhabited α] (A B : Array α) (off : Nat) :
    ∀ n, off + n ≤ A.size → n ≤ B.size →
    ((List.range n).foldl (fun d i => d.set! (off + i) B[i]!) A).size = A.size ∧
    ∀ j, j < A.size → ((List.range n).foldl (fun d i => d.set! (off + i) B[i]!) A)[j]! =
      if off ≤ j ∧ j < off + n then B[j - off]! else A[j]!
  | 0, _, _ => by
    refine ⟨rfl, fun j _ => ?_⟩
    rw [ite_eq_right (by omega)]; rfl
  | n + 1, h1, h2 => by
    obtain ⟨hs, hg⟩ := foldl_set_range A B off n (by omega) (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fun d i => d.set! (off + i) B[i]!) A (List.range n) = F at hs hg ⊢
    rw [Array.set!_eq_setIfInBounds]
    refine ⟨by rw [Array.size_setIfInBounds, hs], fun j hj => ?_⟩
    have hj' : j < F.size := by omega
    rw [getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj'), Array.getElem_setIfInBounds hj']
    by_cases hjn : off + n = j
    · subst hjn; simp
    · rw [ite_eq_right hjn, ← getElem!_pos _ j hj', hg j hj]
      by_cases hlt : off ≤ j ∧ j < off + n
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- Writing the bytes `mid'` over the block `mid` (as long) of `pre ++ mid ++ post`. -/
theorem foldl_set_block {α : Type} [Inhabited α] (pre mid mid' post : List α) (h : mid'.length = mid.length) :
    (List.range mid'.toArray.size).foldl (fun d i => d.set! (pre.length + i) mid'.toArray[i]!)
      (pre ++ mid ++ post).toArray = (pre ++ mid' ++ post).toArray := by
  obtain ⟨hs, hg⟩ := foldl_set_range (pre ++ mid ++ post).toArray mid'.toArray pre.length mid'.toArray.size
    (by simp only [List.size_toArray, List.length_append, h]; omega) (Nat.le_refl _)
  apply Array.ext
  · rw [hs]; simp only [List.size_toArray, List.length_append, h]
  · intro j hj1 hj2
    have hj : j < (pre ++ mid ++ post).toArray.size := by rw [← hs]; exact hj1
    have := hg j hj
    rw [getElem!_pos _ j hj1] at this
    rw [this]
    have hm : mid'.toArray.size = mid'.length := List.size_toArray
    rw [hm]
    simp only [List.size_toArray, List.length_append] at hj hj2
    by_cases hb : pre.length ≤ j ∧ j < pre.length + mid'.length
    · rw [ite_eq_left hb, getElem!_pos _ _ (by rw [hm]; omega)]
      simp only [List.getElem_toArray]
      rw [List.getElem_append_left (by simp only [List.length_append, List.size_toArray] at *; omega), List.getElem_append_right (by omega)]
    · rw [ite_eq_right hb, getElem!_pos _ _ (by simp only [List.size_toArray, List.length_append]; omega)]
      simp only [List.getElem_toArray]
      by_cases hlt : j < pre.length
      · simp only [List.getElem_append, List.length_append, hlt, dite_true,
          show j < pre.length + mid.length by omega, show j < pre.length + mid'.length by omega]
      · rw [List.getElem_append_right (by simp only [List.length_append, List.size_toArray] at *; omega), List.getElem_append_right (by simp only [List.length_append, List.size_toArray] at *; omega)]
        simp only [List.length_append, h]

/-- The bytes written, between the data before and after them. -/
theorem storeBytes_toList {α : Type} [Inhabited α] (data bytes : Array α) (off : Nat)
    (h : off + bytes.size ≤ data.size) :
    storeBytes data off bytes =
      (data.toList.take off ++ bytes.toList ++ data.toList.drop (off + bytes.size)).toArray := by
  have hl : (data.toList.take off).length = off := by
    rw [List.length_take, Array.length_toList]; omega
  have hd : data = (data.toList.take off ++ (data.toList.drop off).take bytes.size ++
      data.toList.drop (off + bytes.size)).toArray := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop,
      Array.toArray_toList]
  have := foldl_set_block (data.toList.take off) ((data.toList.drop off).take bytes.size)
    bytes.toList (data.toList.drop (off + bytes.size))
    (by simp only [List.length_take, List.length_drop, Array.length_toList]; omega)
  rw [Array.toArray_toList, hl, ← hd] at this
  exact this

/-- A store over a whole allocation replaces its data (`Simprocs.reduceStoreBytes`, with the sizes
as `simp` left them). -/
theorem storeBytes_whole {α : Type} [Inhabited α] (data bytes : Array α) (off n m : Nat)
    (hn : bytes.size = n) (hm : data.size = m) (ho : off = 0) (h : m = n) :
    storeBytes data off bytes = bytes := by
  subst ho
  rw [storeBytes_toList _ _ _ (by omega), List.take_zero, List.nil_append, List.drop_of_length_le
    (by rw [Array.length_toList]; omega), List.append_nil, Array.toArray_toList]

/-- A store inside an allocation, as an append (`Simprocs.reduceStoreBytes`, with the sizes as
`simp` left them). -/
theorem storeBytes_append {α : Type} [Inhabited α] (data bytes : Array α) (off n m : Nat)
    (hn : bytes.size = n) (hm : data.size = m) (h : off + n ≤ m) :
    storeBytes data off bytes =
      (data.toList.take off ++ (bytes.toList ++ data.toList.drop (off + n))).toArray := by
  subst hn hm; rw [storeBytes_toList _ _ _ h, List.append_assoc]

/-- `memAllocate` of the basic memory model in one equation: the size check, the address `pick`
(on the machine without its memory, as `memAllocate` runs it), and the new allocation. Tried
before the generic `Machine.run'_memAllocate`, it saves `simp` the layers in between
(`ConcurrentMemory.allocate`, `NdMemM`, `BasicMemory.allocate`). -/
@[minirust_unfold high] theorem run'_memAllocate_basic (kind : AllocationKind) (size : Size) (align : Align) (o : Oracle)
    (m : Machine BasicMemory) :
    (memAllocate kind size align).run' o m =
      if T.valid_size size = false then (.error (.term (.Ub "asking for a too large allocation")), m)
      else MachineM.bindK
        ((MonadPick.pick (BasicMemory.allocDistr T align) (BasicMemory.allocHint m.mem.memory align)
          (BasicMemory.allocPred T m.mem.memory size align) : MachineM BasicMemory Int).run' o
            { m with mem := default })
        (fun addr m' => (.ok { addr, provenance := some (⟨m.mem.memory.allocations.arr.size⟩, ()) },
          { m' with mem := { m.mem with memory := { allocations := (m.mem.memory.allocations.push
            { addr, align, kind, live := true, data := Array.replicate size .Uninit, extra := () }) } } })) := by
  rw [run'_memAllocate, ConcurrentMemory.run'_allocate, basicMemory_allocate]
  unfold BasicMemory.allocate
  by_cases hv : T.valid_size size = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false, NdMemM.run'_bind,
      NdMemM.run'_pure, NdMemM.run'_get, MachineM.bindK_ok, NdMemM.ndK_ok, NdMemM.run'_pick,
      NdMemM.run'_modify]
    rcases (MonadPick.pick (BasicMemory.allocDistr T align) (BasicMemory.allocHint m.mem.memory align)
          (BasicMemory.allocPred T m.mem.memory size align) : MachineM BasicMemory Int).run' o
            { m with mem := default } with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl
  · simp only [Bool.not_eq_true] at hv
    simp only [hv, Bool.not_false, ite_true, NdMemM.run'_bind, NdMemM.run'_throw,
      NdMemM.run'_pure, MachineM.bindK_ok, NdMemM.ndK_error, throwUB, MachineM.mapK_mk]

/-- `memDeallocate` of the basic memory model in one equation, with the checks of
`BasicMemory::deallocate` as one `if`/`else` chain. In the `do` code each `if c then throwUB …`
without `else` puts the rest of the operation in both branches, which `simp` may go through for every
copy (2⁵ for the five checks). -/
@[minirust_unfold high] theorem run'_memDeallocate_basic (ptr : TPtr BasicMemory) (kind : AllocationKind) (size : Size)
    (align : Align) (o : Oracle) (m : Machine BasicMemory) :
    (memDeallocate ptr kind size align).run' o m =
      match ptr.provenance with
      | none => (.error (.term (.Ub "deallocating invalid pointer")), m)
      | some (id, _) =>
        match m.mem.memory.allocations.arr[id.id]? with
        | none => (.error (.specPanic "invalid AllocId"), m)
        | some allocation =>
          if !allocation.live then (.error (.term (.Ub "double-free")), m)
          else if ptr.addr != allocation.addr then
            (.error (.term (.Ub "deallocating with pointer not to the beginning of its allocation")), m)
          else if kind != allocation.kind then
            (.error (.term (.Ub s!"deallocating {allocation.kind.debug} memory with {kind.debug} deallocation operation")), m)
          else if size != allocation.size then
            (.error (.term (.Ub "deallocating with incorrect size information")), m)
          else if align != allocation.align then
            (.error (.term (.Ub "deallocating with incorrect alignment information")), m)
          else (.ok (), { m with mem := { m.mem with memory :=
            { allocations := m.mem.memory.allocations.set id.id { allocation with live := false } } } }) := by
  rw [run'_memDeallocate, basicMemory_deallocate]
  unfold BasicMemory.deallocate
  rcases ptr with ⟨addr, _ | ⟨id, pe⟩⟩
  · rfl
  · simp only [MemM.run'_bind, MemM.run'_get, MachineM.bindK_ok]
    cases h : m.mem.memory.allocations.arr[id.id]? with
    | none => rfl
    | some allocation =>
      simp only [MemM.run'_ite, MemM.run'_bind, MemM.run'_ofResult, MemM.run'_modify, throwUB,
        MemM.run'_throw, MachineM.bindK_error, MachineM.mapK_ite, MachineM.mapK_mk]
      split_ifs <;> rfl

/-- `==` from a `DecidableEq` instance is `decide (a = b)`; `simp` then decides equalities of
concrete names with the `injEq` lemmas. -/
@[minirust_unfold] theorem beq_of_decEq {α : Type} [DecidableEq α] (a b : α) :
    (a == b) = decide (a = b) := rfl

/-! ### The `Result` (`Except Outcome`) monad -/

section ExceptLemmas
variable {α β : Type}

@[minirust_unfold] theorem except_pure (a : α) : (pure a : Result α) = .ok a := rfl

/-! `bind` and `map` on a known result are not proved by `rfl`: `simp` leaves no trace of an `rfl` lemma in the proof term, so the
kernel has to find the reduction on its own when it compares the two sides, and on a wide pointer (the tail of a slice) it runs out of
stack ("deep recursion detected"). Proved this way, the lemma is a step of the proof term. -/

@[minirust_unfold] theorem except_bind_ok (a : α) (f : α → Result β) :
    (Except.ok a >>= f) = f a := (Eq.refl (f a)).trans rfl
@[minirust_unfold] theorem except_bind_error (e : Outcome) (f : α → Result β) :
    (Except.error e >>= f : Result β) = .error e := (Eq.refl (Except.error e : Result β)).trans rfl
@[minirust_unfold] theorem except_throwThe (e : Outcome) :
    (throwThe Outcome e : Result α) = .error e := rfl
@[minirust_unfold] theorem except_throw (e : Outcome) : (throw e : Result α) = .error e := rfl
@[minirust_unfold] theorem except_map_ok (a : α) (f : α → β) :
    (f <$> (Except.ok a : Result α)) = .ok (f a) := (Eq.refl (Except.ok (f a) : Result β)).trans rfl
@[minirust_unfold] theorem except_map_error (e : Outcome) (f : α → β) :
    (f <$> (Except.error e : Result α)) = .error e := (Eq.refl (Except.error e : Result β)).trans rfl
@[minirust_unfold] theorem except_bind_ite (c : Prop) [Decidable c] (x y : Result α)
    (f : α → Result β) : ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

end ExceptLemmas

/-! `decodeBool` is not in `minirust_unfold`: it is evaluated by the following post lemmas of
`minirust_simps`, which need the shape of the byte list. Unfolded as a definition, it would be
unfolded too early (on a byte list not loaded yet, in code `simp` simplifies generically), and
`decodeBool_ite` could no longer apply once the bytes are known. -/

/-- `decodeBool` of the byte that `Ty.encode .Bool` writes for a boolean that is still symbolic
(e.g. a comparison of two symbolic integers stored in a `bool` local): the boolean again,
without a case split. Higher priority than `decodeBool_singleton`. -/
@[minirust_simps high] theorem decodeBool_ite {P : Type} (c : Prop) [Decidable c]
    (f : Option (ProvenanceFrag P)) :
    decodeBool [AbstractByte.Init (if c then 1 else 0) f] = pure (some (Value.Bool (decide c))) := by
  by_cases h : c <;> simp [h, decodeBool]

@[minirust_simps] theorem decodeBool_singleton {P : Type} (x : AbstractByte P) :
    decodeBool [x] = pure (match x with
      | .Init 0 _ => some (.Bool false)
      | .Init 1 _ => some (.Bool true)
      | _ => none) := by
  simp only [decodeBool, List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ite_false]
  congr 1
  rcases x with _ | ⟨b, f⟩
  · rfl
  · by_cases h0 : b = 0
    · subst h0; rfl
    by_cases h1 : b = 1
    · subst h1; rfl
    split <;> simp_all

@[minirust_simps] theorem decodeBool_nil {P : Type} :
    decodeBool ([] : List (AbstractByte P)) = specPanic "decode of Type::Bool with invalid length" :=
  rfl

@[minirust_simps] theorem decodeBool_cons_cons {P : Type} (x y : AbstractByte P)
    (l : List (AbstractByte P)) :
    decodeBool (x :: y :: l) = specPanic "decode of Type::Bool with invalid length" := by
  have h : ((x :: y :: l).length != 1) = true := by simp
  simp only [decodeBool, h, ite_true]; rfl

/-- The bound check of a decoded byte, e.g. of a stored comparison `if c then 1 else 0` read
back as an integer. -/
@[minirust_simps] theorem uint8_toNat_cast_lt (x : UInt8) : (((x.toNat : Nat) : Int) < 256) = True :=
  eq_true (by have := x.toNat_lt; omega)

/-- `liftResult` in a monad other than `MachineM` (which has `MachineM.run'_liftResult`), e.g. the
`StateT` over the bytes that `Ty.encode` writes an enum's discriminant with. -/
@[minirust_simps] theorem liftResult_ok {m : Type → Type} {α : Type} [Monad m]
    [MonadExceptOf Outcome m] (a : α) : (liftResult (.ok a) : m α) = pure a := rfl

@[minirust_simps] theorem liftResult_error {m : Type → Type} {α : Type} [Monad m]
    [MonadExceptOf Outcome m] (e : Outcome) : (liftResult (.error e) : m α) = throwThe Outcome e :=
  rfl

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

/-- `n + a + b` with literals `a`, `b` (`n` anything) as `n + c`, `c = a + b`, so that additions of
numerals to a term fold (`Nat.reduceAdd` folds only when both sides are numerals). The id of a new
allocation is the length of the allocation list; when that list contains a variable `tail` (a loop
invariant), the length is `tail.length + 4 + 1 + 1 + …`, one `+ 1` per allocation: in Kadane's
loop every frame and pointer of an iteration carried a chain of ~60 additions. A simproc, not a
lemma: a lemma with `no_index` numerals `OfNat.ofNat a` also matches non-numerals (for `Nat`,
`OfNat.ofNat a` unifies with any term), so it would reassociate every addition. -/
simproc [minirust_unfold] reduceNatAddLitAssoc ((_ : Nat) + _) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ lhs b ← e | return .continue
  let some bv ← Nat.fromExpr? b | return .continue
  let_expr HAdd.hAdd _ _ _ _ n a ← lhs | return .continue
  let some av ← Nat.fromExpr? a | return .continue
  let e' ← mkAppM ``HAdd.hAdd #[n, mkNatLit (av + bv)]
  return .visit { expr := e', proof? := some (mkApp3 (mkConst ``Nat.add_assoc) n a b) }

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

/-- Byte-level arithmetic of integer encode/decode (`Endianness.encode`/`decode`) on symbolic
values: shifts as divisions (then decided by the `omega` simprocs below), `compare` as `<`,
`UInt8` round trips. -/
theorem uint8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat, UInt8.ofNat]

attribute [minirust_unfold] uint8_toNat_ofNat Nat.shiftRight_eq_div_pow Int.shiftRight_eq_div_pow
  Int.compare_eq_lt Int.compare_eq_gt Int.compare_eq_eq Int.toNat_of_nonneg

/-- `a ≤ b` as `Rel Le` computes it (`Machine::eval_rel_op`), when the `Bool` itself is stored or
combined with another. -/
@[minirust_simps] theorem int_compare_ne_gt (a b : Int) :
    (compare a b != Ordering.gt) = decide (a ≤ b) := by
  rw [bne, beq_of_decEq, ← decide_not, decide_eq_decide, Int.compare_eq_gt]; omega

/-- `b ≤ a` as `Rel Ge` computes it (`int_compare_ne_gt`). -/
@[minirust_simps] theorem int_compare_ne_lt (a b : Int) :
    (compare a b != Ordering.lt) = decide (b ≤ a) := by
  rw [bne, beq_of_decEq, ← decide_not, decide_eq_decide, Int.compare_eq_lt]; omega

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
  !mem.allocations.arr.any (fun x => x.live && x.overlaps a size)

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
      cases mem.allocations.arr.any (fun x => x.live && x.overlaps a size) <;> simp

/-- For non-negative operands, `BigInt` `&` (`Int.land'`, computed in a `BitVec` wide enough for
both operands) is `Nat`'s `&&&`. -/
theorem Int.land'_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Int.land' a b = ((a.toNat &&& b.toNat : Nat) : Int) := by
  unfold Int.land' Int.bitwise
  generalize hw : Int.bitwiseWidth a b = w
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have hm : 2 * m < 2 ^ w := by
    have := @Nat.lt_log2_self m
    have : m.log2 + 2 ≤ w := by
      rw [← hw]; unfold Int.bitwiseWidth; simp only [Int.natAbs_natCast]; omega
    calc 2 * m < 2 * 2 ^ (m.log2 + 1) := by omega
      _ = 2 ^ (m.log2 + 2) := by rw [Nat.pow_succ 2 (m.log2 + 1), Nat.mul_comm]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) this
  have hm' : m < 2 ^ w := by omega
  have hn : n < 2 ^ w := by
    have hl := @Nat.lt_log2_self n
    have hw' : n.log2 + 2 ≤ w := by
      rw [← hw]; unfold Int.bitwiseWidth; simp only [Int.natAbs_natCast]; omega
    calc n < 2 ^ (n.log2 + 1) := hl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_of_lt]
  · simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hn,
      Int.toNat_natCast]
  · simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hn]
    have := @Nat.and_le_left m n
    omega

/-- One level of a byte recomposition collapses, for any integer `x` (`Simprocs.reduceIntByteRecompose`):
`x / (a * 256) * 256 + x / a % 256 = x / a`. -/
theorem Int.ediv_mul_add_emod_step (x a b : Int) (ha : 0 < a) (hb : b = a * 256) :
    x / b * 256 + x / a % 256 = x / a := by
  subst hb
  rw [← Int.ediv_ediv_of_nonneg (Int.le_of_lt ha)]
  omega

/-- The last level of a byte recomposition: `x / 256 * 256 + x % 256 = x`. -/
theorem Int.ediv_mul_add_emod_256 (x : Int) : x / 256 * 256 + x % 256 = x := by omega

/-- `BigInt` `&` with a mask `n = 2 ^ k - 1` on a non-negative integer is `% 2 ^ k` (alignment
checks `addr & (align - 1)`); the form `Simprocs.reduceIntLandMask` uses. -/
theorem Int.land'_mask (x n m : Int) (k : Nat) (hx : 0 ≤ x) (hn : n + 1 = m) (hm : m = 2 ^ k) :
    Int.land' x n = x % m := by
  subst hm
  have hn0 : 0 ≤ n := by
    have : (1 : Int) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_two_pow
    omega
  rw [Int.land'_of_nonneg hx hn0, ← hn]
  have : n.toNat = 2 ^ k - 1 := by
    have h : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
    omega
  rw [hn, this, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  simp only [Int.toNat_natCast]
  push_cast; rfl

end MiniRust

namespace MiniRust.Simprocs
open Lean Meta

/-- A mutable cell per thread. Lean elaborates the theorems of a file in parallel, each proof in
its own task, and a task runs on one thread from start to end; the state of one symbolic step
(`omegaFacts`, `omegaCache`, `omegaCands`, `omegaStats`) is kept per thread, so parallel proofs
neither see each other's state nor wait for each other. (Until 2026-12-04 the state was global
behind a mutex held for the whole `simp` of a step; two proofs of the same program could then
deadlock: one held the mutex while its `simp` waited for work of the other, blocked on it.) -/
structure ThreadRef (α : Type) where
  cells : IO.Ref (Std.HashMap UInt64 α)
  init : α

instance {α : Type} [Inhabited α] : Nonempty (ThreadRef α) :=
  ⟨⟨Classical.ofNonempty, default⟩⟩

def ThreadRef.new {α : Type} (init : α) : BaseIO (ThreadRef α) := do
  return { cells := ← IO.mkRef {}, init }

/-- This thread's value. -/
def ThreadRef.get {α : Type} (r : ThreadRef α) : BaseIO α := do
  let t ← IO.getTID
  return (← r.cells.get).getD t r.init

def ThreadRef.set {α : Type} (r : ThreadRef α) (a : α) : BaseIO Unit := do
  let t ← IO.getTID
  r.cells.modify (·.insert t a)

def ThreadRef.modify {α : Type} (r : ThreadRef α) (f : α → α) : BaseIO Unit := do
  let t ← IO.getTID
  r.cells.modify fun m => m.insert t (f (m.getD t r.init))

/-- The hypotheses the `omega`-backed simprocs may use: the top-level hypotheses of the goal,
set by `minirust_exec` for the duration of its `simp` call. Restricting the facts to these (and
not the local context at the simproc's position) keeps the simprocs' results independent of the
position, which `simp`'s cache assumes; with local binders as facts, a cached proof could mention
a variable that is out of scope where the result is reused. -/
initialize omegaFacts : ThreadRef (Array FVarId) ← ThreadRef.new #[]

/-- Results of `proveByOmega` during one `minirust_exec` (cleared with `omegaFacts`): the same
comparison is met many times during one symbolic step. -/
initialize omegaCache : ThreadRef (Std.HashMap Expr (Option Expr)) ← ThreadRef.new {}


/-- Results of `omega` across symbolic steps (and proofs), keyed by the whole problem: the
proposition and the facts given to `omega` (each fact's free variable and type). The same
problem has the same answer, so a failure is reused anywhere; a proof only where its auxiliary
theorem is in the environment (proofs are elaborated in parallel, each in its own environment).
`omegaCache` (keyed by the proposition alone) is valid for one `minirust_exec` only, as the facts
change from step to step; this memo lets the next steps skip the comparisons that `omega` already
failed on, e.g. the bytes `x.toNat / 256 ^ k % 256` of a symbolic value stored in memory, met
again by every step. -/
initialize omegaMemo : IO.Ref (Std.HashMap (Expr × Array (FVarId × Expr)) (Option Expr)) ←
  IO.mkRef {}

/-- `Int`, `Nat` or one of the spec's abbreviations of them (`Address`, `Size`, `Offset`, `Align`):
a type `omega` reasons about once `unfoldNumAbbrevs` has restated it. -/
def isNumType (t : Expr) : Bool :=
  t.isConstOf ``Int || t.isConstOf ``Nat || t.isConstOf ``MiniRust.Address ||
    t.isConstOf ``MiniRust.Size || t.isConstOf ``MiniRust.Offset || t.isConstOf ``MiniRust.Align

/-- Whether `omega` may say something about `e`: it mentions a variable of a numeric type
(`isNumType`: an oracle answer, a loop counter, an address) or the length of a list that mentions
a variable (`xs`, or `xs.flatMap i64LE`: the bounds check of `a[0]` asks only
`8 ≤ (xs.flatMap i64LE).length`). Other terms with free variables (e.g. lists of allocations that
mention addresses) are skipped: `omega` would fail on them, twice per comparison. -/
def omegaRelevant (e : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  return (e.find? fun s =>
    match s with
    | .fvar id => match lctx.find? id with
      | some d => isNumType d.type
      | none => false
    | _ => s.isAppOfArity ``List.length 2 && s.appArg!.hasFVar).isSome

/-- Is `ty` a fact `omega` can use: `=`, `≠`, `≤`, `<`, `≥`, `>` over a numeric type
(`isNumType`), possibly negated. (Other hypotheses, e.g. `noOverlap … = true` about allocation
arrays, only cost `omega` preprocessing time.) -/
def isArithFact (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  let ty := if ty.isAppOfArity ``Not 1 then ty.appArg!.consumeMData else ty
  if ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Ne 3 then isNumType ty.getAppArgs[0]!
  else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GE.ge 4 ||
      ty.isAppOfArity ``GT.gt 4 then isNumType ty.getAppArgs[0]!
  else false

/-- An arithmetic fact (`isArithFact`: `=`, `≠`, `≤`, `<`, `≥`, `>` over `Int`/`Nat`, possibly
negated) other than an equation with a free variable on one side. The `omega` simprocs decide
every such proposition from the hypotheses, so `minirust_exec` does not also give these
hypotheses to `simp` as rewrite rules: as such they only rewrite that exact proposition (or, for
an equation like `a % 4 = 0`, that exact left side), and were tried, and failed, at each
comparison `simp` visited. Equations `x = e`/`e = x` stay rewrite rules: they substitute. -/
def isArithComparison (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  isArithFact ty && !(ty.isAppOfArity ``Eq 3 &&
    ((ty.getArg! 1).consumeMData.isFVar || (ty.getArg! 2).consumeMData.isFVar))

/-- Heads of the arithmetic and logical structure that `omega` looks through (operators,
literals, casts, comparisons, connectives); `omegaAtoms` descends into their arguments. -/
def omegaStructural : Std.HashSet Name := Std.HashSet.ofList
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``Neg.neg,
   ``Nat.cast, ``NatCast.natCast, ``Int.ofNat, ``IntCast.intCast, ``Int.cast, ``Int.toNat,
   ``Int.natAbs, ``Nat.succ, ``Nat.sub, ``Nat.add, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Int.emod,
   ``Int.ediv, ``Int.sub, ``Int.add, ``Int.mul, ``Int.neg, ``Min.min, ``Max.max, ``min, ``max,
   ``Dvd.dvd, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff,
   ``ite, ``OfNat.ofNat, ``instOfNatNat, ``instOfNat, ``Int.instNegInt]

/-- The atoms of an arithmetic proposition as `omega` sees them: the maximal subterms that are
not arithmetic or logical structure (`omegaStructural`) and that contain a free variable, e.g.
`a_5`, `xs.length`, or a whole oracle answer `o.pick k … pred` (`omega` cannot look inside it,
however many addresses its predicate mentions). Subterms without free variables are skipped.
Below depth `depth` a subterm counts as one atom (fewer connections, so only fewer facts). -/
def omegaAtoms (e : Expr) (acc : Std.HashSet Expr := {}) (depth : Nat := 64) :
    Std.HashSet Expr :=
  let e := e.consumeMData
  if !e.hasFVar then acc
  else match depth with
    | 0 => acc.insert e
    | d + 1 => match e.getAppFn with
      | .const c _ =>
        if omegaStructural.contains c then
          e.getAppArgs.foldl (fun acc a => omegaAtoms a acc d) acc
        else acc.insert e
      | _ => acc.insert e

/-- The arithmetic facts among `omegaFacts` with their atoms (`omegaAtoms`), for the current fact
set; recomputed when `omegaFacts` changes. -/
initialize omegaCands : ThreadRef (Option (Array FVarId × Array (FVarId × Std.HashSet Expr))) ←
  ThreadRef.new none

/-- Compute and store `omegaCands` for `facts`. -/
private def build (lctx : LocalContext) (facts : Array FVarId) :
    MetaM (Array (FVarId × Std.HashSet Expr)) := do
  let mut cands : Array (FVarId × Std.HashSet Expr) := #[]
  for h in facts do
    let some d := lctx.find? h | continue
    let ty ← instantiateMVars d.type
    unless isArithFact ty do continue
    cands := cands.push (h, omegaAtoms ty)
  omegaCands.set (some (facts, cands))
  return cands

/-- The facts `omega` gets for `p` (step 4): the arithmetic facts among `omegaFacts`, restricted to
those connected to `p` through shared atoms (`omegaAtoms`; closure: a fact is taken if it shares
an atom with `p` or with a fact already taken). Giving `omega` fewer facts can only make it prove
less, never something false; a fact left out shares no atom with the problem, so `omega` could
not use it. Atoms rather than free variables: the question whether an oracle answer
`o.pick k … pred` is positive mentions every address in `pred` (the overlap check), yet facts
about those addresses say nothing about the answer; with free variables each such question got
every address fact (150–260, 15–40 ms per call). -/
def omegaFactsFor (p : Expr) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let facts ← omegaFacts.get
  -- the facts' atoms, computed once per fact set (one `minirust_exec`), not per question
  let cands ← match ← omegaCands.get with
    | some (fs, cs) => if fs == facts then pure cs else build lctx facts
    | none => build lctx facts
  let mut seen : Std.HashSet Expr := omegaAtoms (← instantiateMVars p)
  let mut taken : Std.HashSet FVarId := {}
  let mut changed := true
  while changed do
    changed := false
    for (h, as) in cands do
      if taken.contains h then continue
      if as.toList.any seen.contains then
        taken := taken.insert h
        for a in as.toList do seen := seen.insert a
        changed := true
  return cands.filterMap fun (h, _) => if taken.contains h then some (mkFVar h) else none

/-- Append `line` to the file named by `MINIRUST_PROFILE_FILE`, if set, at once: Lean shows
messages only when a declaration is done, so a run stopped by a time or memory limit
(`scripts/capped.sh`) shows nothing; the file says how far it got. -/
def profileAppend (line : String) : IO Unit := do
  if let some path ← IO.getEnv "MINIRUST_PROFILE_FILE" then
    try
      let h ← IO.FS.Handle.mk path .append
      h.putStrLn line
      h.flush
    catch _ => pure ()

/-- An `omega` question for the profile: printed if it is shallow, else only its depth. A deep
question (e.g. about an oracle answer, whose predicate holds the whole memory) printed in full
unfolds every shared subterm: exponential, and the printer never checks the heartbeat limit. -/
def ppOmegaQuestion (p : Expr) (n : Nat) : MetaM String := do
  if p.approxDepth > 16 then return s!"(depth {p.approxDepth})"
  return ((← Meta.ppExpr p).pretty 100000 |>.take n).toString

/-- Profile of the `omega` calls in one `minirust_exec` (`minirust.profileSteps`): calls that ran
`omega`, how many succeeded, cache hits, nanoseconds in `omega`. Reset with `omegaFacts`. -/
initialize omegaStats : ThreadRef (Nat × Nat × Nat × Nat) ← ThreadRef.new (0, 0, 0, 0)

/-- `e` with the spec's abbreviations of `Int` and `Nat` (`Address`, `Size`, `Offset`, `Align`)
replaced by `Int`/`Nat`, definitionally equal: `omega` recognises comparisons by their type, so
`a = 0` at type `Address` (the null-pointer test of a pointer value) would be an unknown atom. -/
def unfoldNumAbbrevs (e : Expr) : Expr :=
  e.replace fun s => match s with
    | .const ``MiniRust.Address _ => some (mkConst ``Int)
    | .const ``MiniRust.Size _ | .const ``MiniRust.Offset _ | .const ``MiniRust.Align _ =>
      some (mkConst ``Nat)
    | _ => none

/-- Results of `omega` on propositions that no fact is connected to (`omegaFactsFor` empty),
keyed by the proposition with its free variables abstracted (`∀ x₁ … xₙ, p`, the variables in
order of first occurrence): without facts the answer depends only on that shape. Most such
questions come from code under binders (`a < allocation.addr` inside a `find?` predicate) and
mention fresh variables each time, so `omegaMemo` never matched them; ~3 ms each, thousands per
proof. A success is stored as an auxiliary theorem of the closed statement and applied to the
current variables. -/
initialize omegaShapeMemo : IO.Ref (Std.HashMap Expr (Option Name)) ← IO.mkRef {}

/-- `omega` on `p` without facts, through `omegaShapeMemo`; `none` (not decided here) when `p`'s
variables cannot be abstracted into a closed statement. -/
def proveByOmegaShape (p : Expr) : MetaM (Option (Option Expr)) := do
  -- The atoms that are not variables (`omegaAtoms`: e.g. a whole oracle answer
  -- `o.pick k … pred`, whose predicate holds the memory with the earlier answers) become
  -- variables first. `omega` cannot look inside them, but it traverses them as trees: during
  -- `Machine.init` each answer holds the previous one several times, and the time of `omega` on
  -- `1 ≤ o.pick k …` grew 3× per allocation (78 s at the 12th). Abstracted, the question is
  -- `∀ x, 1 ≤ x`, decided once and then found in `omegaShapeMemo`.
  let atoms := (omegaAtoms p).toArray.filter fun a => !a.isFVar
  let decls ← atoms.mapM fun a => return ((`x : Name), fun _ => inferType a)
  withLocalDeclsD decls fun avs => do
  let amap : Std.HashMap Expr Expr := (atoms.zip avs).foldl (fun m (a, v) => m.insert a v) {}
  let p := if atoms.isEmpty then p else
    p.replace fun s => amap.get? s.consumeMData
  let fvs := (collectFVars {} p).fvarIds
  let xs := fvs.map mkFVar
  let closed ← try mkForallFVars xs p catch _ => return none
  if closed.hasFVar || closed.hasMVar then return none
  -- the proof is applied to the atoms themselves, not to their temporary variables
  let vmap : Std.HashMap FVarId Expr :=
    (atoms.zip avs).foldl (fun m (a, v) => m.insert v.fvarId! a) {}
  let args := xs.map fun x => (vmap.get? x.fvarId!).getD x
  let apply (c : Name) : Expr := mkAppN (mkConst c) args
  if let some r := (← omegaShapeMemo.get).get? closed then
    match r with
    | none => return some none
    | some c =>
      -- the constant must still be the theorem stored (see `memoProofUsable`)
      if let some info := (← getEnv).find? c then
        if info.type == closed then return some (some (apply c))
  if minirust.traceOmega.get (← getOptions) then
    profileAppend s!"MINIRUST_OMEGA_START (shape) {← ppOmegaQuestion closed 400}"
  -- proved in an empty local context: the closed statement alone, none of the proof's hypotheses
  let r ← withLCtx {} {} do
    let g ← mkFreshExprSyntheticOpaqueMVar closed
    try
      let (_, g1) ← g.mvarId!.introN xs.size
      let some g2 ← g1.falseOrByContra | pure none
      g2.withContext do
        Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g2
      let pf ← mkAuxTheorem closed (← instantiateMVars g) (zetaDelta := true)
      pure pf.getAppFn.constName?
    catch _ => pure none
  omegaShapeMemo.modify (·.insert closed r)
  return some (r.map apply)

/-- Whether a result of `omegaMemo` for the question `p` can be used: a failure always; a proof
(an auxiliary theorem applied to the question's variables) if its constant exists and still states
`p`. The memo outlives the elaboration of a declaration (it is global): in an editor, a theorem
elaborated again creates its auxiliary theorems again, under the same names, for other questions;
the name alone then gave a proof of another statement, which the kernel rejected. -/
def memoProofUsable (p : Expr) : Option Expr → MetaM Bool
  | none => pure true
  | some pr => do
    let some c := pr.getAppFn.constName? | return false
    unless (← getEnv).contains c do return false
    return (← instantiateMVars (← inferType pr)) == p

/-- `proveByOmega` on a question already over `Int`/`Nat`. -/
private def proveByOmegaCore (p : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  if (← omegaFacts.get).isEmpty then return none
  unless ← omegaRelevant p do return none
  if let some r := (← omegaCache.get).get? p then
    omegaStats.modify fun (c, ok, h, t) => (c, ok, h + 1, t)
    return r
  let t0 ← IO.monoNanosNow
  let factVars ← omegaFactsFor p
  let tF ← IO.monoNanosNow
  if factVars.isEmpty then
    if let some r ← proveByOmegaShape p then
      omegaCache.modify (·.insert p r)
      let dt := (← IO.monoNanosNow) - t0
      if minirust.traceOmega.get (← getOptions) then
        IO.eprintln s!"OMEGA {dt / 1000000} ms (shape) n=0 ok={r.isSome} \
          {← ppOmegaQuestion p 200}"
      omegaStats.modify fun (c, ok, h, t) => (c + 1, ok + (if r.isSome then 1 else 0), h, t + dt)
      return r
  let key := (p, ← factVars.mapM fun f => return (f.fvarId!, ← instantiateMVars (← inferType f)))
  if let some r := (← omegaMemo.get).get? key then
    if ← memoProofUsable p r then
      omegaCache.modify (·.insert p r)
      omegaStats.modify fun (c, ok, h, t) => (c, ok, h + 1, t)
      return r
  -- facts stated with `Address`/`Size`/…: restated over `Int`/`Nat` (see `unfoldNumAbbrevs`)
  let facts ← factVars.mapM fun f => do
    let ty ← instantiateMVars (← inferType f)
    let ty' := unfoldNumAbbrevs ty
    if ty' == ty then pure f else mkExpectedTypeHint f ty'
  -- with `minirust.traceOmega`, the question before `omega` runs: a call that never ends is the
  -- last `MINIRUST_OMEGA_START` line of the profile file
  if minirust.traceOmega.get (← getOptions) then
    profileAppend s!"MINIRUST_OMEGA_START n={factVars.size} {← ppOmegaQuestion p 400}"
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let r ← try
    let some g' ← g.mvarId!.falseOrByContra | pure none
    g'.withContext do
      -- `falseOrByContra` may add the negated goal as a hypothesis: use it too.
      let extra := (← getLocalHyps).filter fun h => !lctx.contains h.fvarId!
      Lean.Elab.Tactic.Omega.omega (facts ++ extra).toList g'
    -- As the `omega` tactic does: the proof may mention `let` variables created by `omega`, so
    -- close it into an auxiliary theorem with `zetaDelta`.
    pure (some (← mkAuxTheorem p (← instantiateMVars g) (zetaDelta := true)))
  catch _ => pure none
  omegaCache.modify (·.insert p r)
  omegaMemo.modify (·.insert key r)
  let dt := (← IO.monoNanosNow) - t0
  if dt ≥ 1000000000 then
    profileAppend s!"MINIRUST_OMEGA_SLOW {dt / 1000000} ms (facts {(tF - t0) / 1000000} ms) \
      n={factVars.size} ok={r.isSome} {← ppOmegaQuestion p 300}"
  if minirust.traceOmega.get (← getOptions) then
    IO.eprintln s!"OMEGA {dt / 1000000} ms (facts {(tF - t0) / 1000000} ms) n={factVars.size} \
      ok={r.isSome} {← ppOmegaQuestion p 200}"
  omegaStats.modify fun (c, ok, h, t) => (c + 1, ok + (if r.isSome then 1 else 0), h, t + dt)
  return r

/-- Prove the proposition `p` with `omega` from the facts in `omegaFacts`; `none` if it fails.
The spec's abbreviations (`Address`, `Size`, …) are restated over `Int`/`Nat` first
(`unfoldNumAbbrevs`): `omega` recognises `=` and `<` by their type, so `max a 0 = a` at type
`Address` (a simproc's question about a decoded address) was not a problem it saw at all. -/
def proveByOmega (p : Expr) : MetaM (Option Expr) := do
  let p' := unfoldNumAbbrevs p
  if p' == p then return ← proveByOmegaCore p
  let some h ← proveByOmegaCore p' | return none
  return some (← mkExpectedTypeHint h p)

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

/-- `Int.tdiv`/`Int.tmod` (`f`, the integer `/` and `%` of `Machine::eval_int_bin_op`) of a term that
is non-negative by `omega`, by a positive literal: `/`/`%` (`g`), which the other simprocs and
`omega` know. Alignment checks and slot counts of addresses (`ptr.is_aligned()`, `offset_from`). -/
def intTruncStep (f g th : Name) (e : Expr) : SimpM Simp.Step := do
  unless e.isAppOfArity f 2 do return .continue
  let x := e.appFn!.appArg!
  let n := e.appArg!
  let some nv := n.int? | return .continue
  if nv ≤ 0 || x.int?.isSome then return .continue
  let some h ← proveByOmega (← mkAppM ``LE.le #[mkIntLit 0, x]) | return .continue
  return .visit { expr := ← mkAppM g #[x, n], proof? := some (← mkAppOptM th #[x, n, h]) }

/-- `x.tdiv n = x / n` for `0 ≤ x` and a literal `n > 0` (`intTruncStep`). -/
simproc [minirust_unfold] reduceIntTdivNonneg (Int.tdiv _ _) :=
  intTruncStep ``Int.tdiv ``HDiv.hDiv ``Int.tdiv_eq_ediv_of_nonneg

/-- `x.tmod n = x % n` for `0 ≤ x` and a literal `n > 0` (`intTruncStep`). -/
simproc [minirust_unfold] reduceIntTmodNonneg (Int.tmod _ _) :=
  intTruncStep ``Int.tmod ``HMod.hMod ``Int.tmod_eq_emod_of_nonneg

/-- `Int.land' x n = x % (n + 1)` for an integer literal `n` with `n + 1 = 2 ^ k`, when
`0 ≤ x` follows from the hypotheses by `omega` (`Int.land'_mask`): alignment checks
`addr & (align - 1)` on symbolic addresses, which `omega` cannot see through as a bitwise `&`. -/
simproc [minirust_unfold] reduceIntLandMask (Int.land' _ _) := fun e => do
  unless e.isAppOfArity ``Int.land' 2 do return .continue
  let x := e.appFn!.appArg!
  let n := e.appArg!
  let some nv := n.int? | return .continue
  if nv < 0 || x.int?.isSome then return .continue
  let m := (nv + 1).toNat
  unless m &&& (m - 1) == 0 do return .continue
  let some hx ← proveByOmega (← mkAppM ``LE.le #[mkIntLit 0, x]) | return .continue
  let mE := mkIntLit (m : Int)
  let k := mkNatLit m.log2
  let hn ← mkDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[n, mkIntLit 1]) mE)
  let hm ← mkDecideProof (← mkEq mE (← mkAppM ``HPow.hPow #[mkIntLit 2, k]))
  return .done { expr := ← mkAppM ``HMod.hMod #[x, mE],
                 proof? := some (mkAppN (mkConst ``Int.land'_mask) #[x, n, mE, k, hx, hn, hm]) }

/-- The `BigInt` bitwise operation `e = f x n` (`f` one of `Int.land'`, `Int.lor'`, `Int.xor'`) of two
integer literals, computed (`MiniRust.Prelude`), with the kernel's evaluation as the proof. -/
def intBitLitStep (f : Int → Int → Int) (e : Expr) : MetaM Simp.Step := do
  let some x := e.appFn!.appArg!.int? | return .continue
  let some n := e.appArg!.int? | return .continue
  let r := mkIntLit (f x n)
  return .done { expr := r, proof? := some (← mkDecideProof (← mkEq e r)) }

/-- `&` of two integer literals, e.g. of two `bool`s as `u8`s (`a == b && c == d` as `minimize`
lowers it, or the condition of a shim's `Assume`); `reduceIntLandMask` leaves two literals alone. -/
simproc [minirust_unfold] reduceIntLandLit (Int.land' _ _) := fun e => do
  unless e.isAppOfArity ``Int.land' 2 do return .continue
  intBitLitStep Int.land' e

/-- `|` of two integer literals (`reduceIntLandLit`). -/
simproc [minirust_unfold] reduceIntLorLit (Int.lor' _ _) := fun e => do
  unless e.isAppOfArity ``Int.lor' 2 do return .continue
  intBitLitStep Int.lor' e

/-- `^` of two integer literals (`reduceIntLandLit`). -/
simproc [minirust_unfold] reduceIntXorLit (Int.xor' _ _) := fun e => do
  unless e.isAppOfArity ``Int.xor' 2 do return .continue
  intBitLitStep Int.xor' e

/-- The byte loop of a store (`storeBytes`). Of a byte list of literal length: the loop, which `simp`
then runs (one `set` per byte). Of a list with a symbolic length (a typed copy of a payload whose size is a
variable): the bytes as a whole, instead of the allocation's data when they cover it
(`storeBytes_whole`), else between the data before and after them (`storeBytes_append`), when
`omega` proves the bounds from the hypotheses. -/
simproc [minirust_unfold] reduceStoreBytes (MiniRust.storeBytes _ _ _) := fun e => do
  unless e.isAppOfArity ``MiniRust.storeBytes 5 do return .continue
  let data := e.getArg! 2
  let off := e.getArg! 3
  let bytes := e.getArg! 4
  let loop : SimpM Simp.Step := do
    let some e' ← withDefault (unfoldDefinition? e) | return .continue
    return .visit { expr := e'.headBeta }
  if bytes.isAppOfArity ``List.toArray 2 && bytes.appArg!.listLit?.isSome then return ← loop
  let sizeOf (a : Expr) : SimpM (Expr × Expr) := do
    let t ← mkAppM ``Array.size #[a]
    let r ← Simp.simp t
    return (r.expr, ← r.getProof)
  let (n, hn) ← sizeOf bytes
  if n.nat?.isSome then return ← loop
  let (m, hm) ← sizeOf data
  if ← isDefEq off (mkNatLit 0) then
    let eq ← mkEq m n
    if let some h ← (if m == n then some <$> mkEqRefl m else proveByOmega eq) then
      let pf ← mkAppM ``MiniRust.storeBytes_whole #[data, bytes, off, n, m, hn, hm, ← mkEqRefl off, h]
      return .visit { expr := bytes, proof? := some pf }
  let some h ← proveByOmega (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, n], m])
    | return .continue
  let pf ← mkAppM ``MiniRust.storeBytes_append #[data, bytes, off, n, m, hn, hm, h]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- Decide the proposition `p` with `omega` from the local hypotheses: `some (true, proof of p)`,
`some (false, proof of ¬p)`, or `none`. -/
def decideByOmega (p : Expr) : MetaM (Option (Bool × Expr)) := do
  if let some h ← proveByOmega p then return some (true, h)
  if let some h ← proveByOmega (mkNot p) then return some (false, h)
  return none

/-- Rewrite a comparison to `True`/`False` when `omega` decides it from the hypotheses. -/
def omegaCmpStep (e : Expr) : MetaM Simp.Step := do
  unless e.hasFVar do return .continue
  let e' := unfoldNumAbbrevs e
  -- `h` proves `e'` or `¬e'`, definitionally `e` or `¬e`
  match ← decideByOmega e' with
  | some (true, h) =>
    let h ← mkExpectedTypeHint h e
    return .done { expr := mkConst ``True, proof? := some (← mkAppM ``eq_true #[h]) }
  | some (false, h) =>
    let h ← mkExpectedTypeHint h (mkNot e)
    return .done { expr := mkConst ``False, proof? := some (← mkAppM ``eq_false #[h]) }
  | none => return .continue

/-- Integer `≤` between terms with variables (addresses, offsets), decided by `omega` from the
hypotheses about oracle answers. -/
simproc [minirust_unfold] reduceIntLeByOmega ((_ : Int) ≤ _) := fun e => omegaCmpStep e

/-- Integer `<`, as `reduceIntLeByOmega`. -/
simproc [minirust_unfold] reduceIntLtByOmega ((_ : Int) < _) := fun e => omegaCmpStep e

/-- Integer `=` between terms with variables, decided by `omega` from the hypotheses: e.g. the
test of `if n == 0` with `1 ≤ n` in context. Without it such a test stays symbolic and execution
stalls (it needed a hand-written `n ≠ 0`). -/
simproc [minirust_unfold] reduceIntEqByOmega ((_ : Int) = _) := fun e => omegaCmpStep e

/-- Natural-number `=` with variables, as `reduceIntEqByOmega`. -/
simproc [minirust_unfold] reduceNatEqByOmega ((_ : Nat) = _) := fun e => omegaCmpStep e

/-- Natural-number `≤` with variables, decided by `omega`. -/
simproc [minirust_unfold] reduceNatLeByOmega ((_ : Nat) ≤ _) := fun e => omegaCmpStep e

/-- Natural-number `<` with variables, decided by `omega`. -/
simproc [minirust_unfold] reduceNatLtByOmega ((_ : Nat) < _) := fun e => omegaCmpStep e

/-- `max a b` / `min a b` when `omega` decides `a ≤ b` or `b ≤ a`. -/
def maxMinStep (ns : Name) (isMax : Bool) (a b : Expr) : MetaM Simp.Step := do
  unless a.hasFVar || b.hasFVar do return .continue
  if let some h ← proveByOmega (← mkAppM ``LE.le #[b, a]) then
    -- `b ≤ a`: `max a b = a`, `min a b = b`
    let thm := ns ++ (if isMax then `max_eq_left else `min_eq_right)
    return .done { expr := if isMax then a else b, proof? := some (← mkAppM thm #[h]) }
  if let some h ← proveByOmega (← mkAppM ``LE.le #[a, b]) then
    let thm := ns ++ (if isMax then `max_eq_right else `min_eq_left)
    return .done { expr := if isMax then b else a, proof? := some (← mkAppM thm #[h]) }
  return .continue

simproc [minirust_unfold] reduceIntMaxByOmega (max (_ : Int) _) := fun e => do
  let_expr Max.max _ _ a b ← e | return .continue
  maxMinStep `Int true a b

simproc [minirust_unfold] reduceIntMinByOmega (min (_ : Int) _) := fun e => do
  let_expr Min.min _ _ a b ← e | return .continue
  maxMinStep `Int false a b

simproc [minirust_unfold] reduceNatMaxByOmega (max (_ : Nat) _) := fun e => do
  let_expr Max.max _ _ a b ← e | return .continue
  maxMinStep `Nat true a b

simproc [minirust_unfold] reduceNatMinByOmega (min (_ : Nat) _) := fun e => do
  let_expr Min.min _ _ a b ← e | return .continue
  maxMinStep `Nat false a b

/-- `x % n = x` (natural numbers) when `omega` proves `x < n`. -/
simproc [minirust_unfold] reduceNatModByOmega ((_ : Nat) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ x n ← e | return .continue
  unless x.hasFVar do return .continue
  let some h ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := x, proof? := some (← mkAppM ``Nat.mod_eq_of_lt #[h]) }

/-- `(a + c) / n * n = a + c / n * n` for literals `n` and `c` (`a / n * n = a` without `c`), when
`omega` proves it (`a` is a multiple of `n`): the size of a struct, rounded up to its alignment
(`TupleHeadLayout.head_size_and_align`), whose end is a variable. -/
simproc [minirust_unfold] reduceNatRoundUp ((_ : Nat) / _ * _) := fun e => do
  let_expr HMul.hMul _ _ _ _ d n ← e | return .continue
  let_expr HDiv.hDiv _ _ _ _ x n' ← d | return .continue
  let some nv := n.nat? | return .continue
  unless n'.nat? == some nv && nv > 1 do return .continue
  let (a, c) := match_expr x with
    | HAdd.hAdd _ _ _ _ a c => if let some cv := c.nat? then (a, cv / nv * nv) else (x, 0)
    | _ => (x, 0)
  unless a.hasFVar do return .continue
  let r ← if c == 0 then pure a else mkAppM ``HAdd.hAdd #[a, mkNatLit c]
  let some h ← proveByOmega (← mkEq e r) | return .continue
  return .done { expr := r, proof? := some h }

/-- `x / n = 0` (natural numbers) when `omega` proves `x < n`. -/
simproc [minirust_unfold] reduceNatDivByOmega ((_ : Nat) / _) := fun e => do
  let_expr HDiv.hDiv _ _ _ _ x n ← e | return .continue
  unless x.hasFVar do return .continue
  let some h ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := mkNatLit 0, proof? := some (← mkAppM ``Nat.div_eq_of_lt #[h]) }

/-- `x / n = 0` (integers) when `omega` proves `0 ≤ x < n`. -/
simproc [minirust_unfold] reduceIntDivByOmega ((_ : Int) / _) := fun e => do
  let_expr HDiv.hDiv _ _ _ _ x n ← e | return .continue
  unless x.hasFVar do return .continue
  let some h1 ← proveByOmega (← mkAppM ``LE.le #[mkIntLit 0, x]) | return .continue
  let some h2 ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := mkIntLit 0, proof? := some (← mkAppM ``Int.ediv_eq_zero_of_lt #[h1, h2]) }

/-! ### List literals in one step

The machine state holds long list literals (the allocations `#[…]`, a frame's locals, the bytes
of a value). Without these, `simp` walks them one cons cell per rewrite (`List.length_cons` plus
`Nat.reduceAdd`, `List.getElem_cons_succ`, `List.set_cons_succ`, `List.cons_append`,
`List.getLast?_cons_cons`): ~4000 rewrites in one `Call` step with 40 allocations, so a memory
operation cost time linear in the number of allocations. Each `dsimproc` below computes the
result on a literal at once; the result is definitionally equal (the kernel checks it by
evaluation), so no lemma is needed. They run before `simp` visits the arguments (`↓`), otherwise
the cons-cell lemmas fire first; a result that contains the arguments is returned for `simp` to
visit (`.visit`), since they have not been simplified yet. -/

/-- `[a₁, …, aₙ].length = n`. -/
dsimproc ↓ [minirust_unfold] reduceListLengthLit (List.length _) := fun e => do
  unless e.isAppOfArity ``List.length 2 do return .continue
  let some (_, xs) := e.appArg!.listLit? | return .continue
  return .done (mkNatLit xs.length)

/-- `#[a₁, …, aₙ].size = n`. -/
dsimproc ↓ [minirust_unfold] reduceArraySizeLit (Array.size _) := fun e => do
  unless e.isAppOfArity ``Array.size 2 do return .continue
  let a := e.appArg!
  unless a.isAppOfArity ``List.toArray 2 do return .continue
  let some (_, xs) := a.appArg!.listLit? | return .continue
  return .done (mkNatLit xs.length)

/-- `[a₀, …, aₙ][i] = aᵢ` for a literal index `i`. -/
dsimproc ↓ reduceListGetElemLit (@GetElem.getElem (List _) Nat _ _ _ _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 8 do return .continue
  let some (_, xs) := (e.getArg! 5).listLit? | return .continue
  let some i := (e.getArg! 6).nat? | return .continue
  let some x := xs[i]? | return .continue
  return .visit x

/-- `[a₀, …, aₙ][i]? = some aᵢ` (or `none` past the end) for a literal index `i`. -/
dsimproc ↓ reduceListGetElem?Lit (@GetElem?.getElem? (List _) Nat _ _ _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 7 do return .continue
  let some (α, xs) := (e.getArg! 5).listLit? | return .continue
  let some i := (e.getArg! 6).nat? | return .continue
  match xs[i]? with
  | some x => return .visit (← mkAppOptM ``Option.some #[α, x])
  | none => return .done (← mkAppOptM ``Option.none #[α])

/-- `[a₀, …, aₙ].set i v` for a literal index `i`. -/
dsimproc ↓ [minirust_unfold] reduceListSetLit (List.set _ _ _) := fun e => do
  unless e.isAppOfArity ``List.set 4 do return .continue
  let some (α, xs) := (e.getArg! 1).listLit? | return .continue
  let some i := (e.getArg! 2).nat? | return .continue
  return .visit (← mkListLit α (xs.set i (e.getArg! 3)))

/-- `[a₁, …] ++ [b₁, …]` of two literals. -/
dsimproc ↓ [minirust_unfold] reduceListAppendLit (@HAppend.hAppend (List _) (List _) (List _) _ _ _) :=
    fun e => do
  unless e.getAppNumArgs == 6 do return .continue
  let some (α, xs) := (e.getArg! 4).listLit? | return .continue
  let some (_, ys) := (e.getArg! 5).listLit? | return .continue
  return .visit (← mkListLit α (xs ++ ys))

/-- `[a₁, …, aₙ].getLast? = some aₙ` (`none` for `[]`). -/
dsimproc ↓ [minirust_unfold] reduceListGetLast?Lit (List.getLast? _) := fun e => do
  unless e.isAppOfArity ``List.getLast? 2 do return .continue
  let some (α, xs) := e.appArg!.listLit? | return .continue
  match xs.getLast? with
  | some x => return .visit (← mkAppOptM ``Option.some #[α, x])
  | none => return .done (← mkAppOptM ``Option.none #[α])

/-- `[a₁, …, aₙ].reverse` of a literal. -/
dsimproc ↓ [minirust_unfold] reduceListReverseLit (List.reverse _) := fun e => do
  unless e.isAppOfArity ``List.reverse 2 do return .continue
  let some (α, xs) := e.appArg!.listLit? | return .continue
  return .visit (← mkListLit α xs.reverse)

/-- Decoding the bytes of an encoded unsigned integer `x` gives back the byte recomposition
`((x / 256^(n-1) * 256 + x / 256^(n-2) % 256) * 256 + …) * 256 + x % 256`
(`Endianness.decode` of `Endianness.encode`, after `simp`). Rewrite it to `x` when `omega` proves
the equation from the hypotheses (`0 ≤ x < 256^n`): division and remainder by literals are
linear for `omega`. Only the complete recomposition has the shape `_ * 256 + x % 256` (the
inner partial sums end in `x / 256^k % 256`), so `omega` is asked once per decode. Without this,
a loop variable that holds an arbitrary integer (not a small counter) comes back from memory as
this sum, which grows with every iteration. -/
simproc [minirust_unfold] reduceIntByteRecompose ((_ : Int) * 256 + _ % 256) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ high low ← e | return .continue
  let_expr HMod.hMod _ _ _ _ x n ← low | return .continue
  unless n.int? == some 256 && x.hasFVar do return .continue
  -- Without `omega`: a level `y / (a * 256) * 256 + y / a % 256` collapses to `y / a`, and the
  -- last one `y / 256 * 256 + y % 256` to `y`, for any `y` (`Int.ediv_mul_add_emod_step`/`_256`).
  -- Simp rewrites bottom-up, so a whole recomposition whose top byte is `y / 256^(n-1)` (its
  -- `% 256` dropped by the bound) collapses level by level: no `omega` on 2n divisions, which
  -- took ~1.5 s per 8-byte load of a pointer.
  let divArgs? (t : Expr) : Option (Expr × Expr) :=
    if t.isAppOfArity ``HDiv.hDiv 6 then some (t.getArg! 4, t.getArg! 5) else none
  if high.isAppOfArity ``HMul.hMul 6 && (high.getArg! 5).int? == some 256 then
    if let some (hy, hb) := divArgs? (high.getArg! 4) then
      if let some bv := hb.int? then
        if x == hy && bv == 256 then
          return .done { expr := x, proof? := some (mkApp (mkConst ``Int.ediv_mul_add_emod_256) x) }
        if let some (y, a) := divArgs? x then
          if let some av := a.int? then
            if y == hy && av > 0 && bv == av * 256 then
              let ha ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, a])
              let hbp ← mkDecideProof (← mkEq hb (← mkAppM ``HMul.hMul #[a, mkIntLit 256]))
              let pf := mkAppN (mkConst ``Int.ediv_mul_add_emod_step) #[y, a, hb, ha, hbp]
              return .done { expr := x, proof? := some pf }
  -- `x` must itself not be a division (that is an inner partial sum's last byte).
  if x.isAppOfArity ``HDiv.hDiv 6 then return .continue
  let some h ← proveByOmega (← mkEq e x) | return .continue
  return .done { expr := x, proof? := some h }

end MiniRust.Simprocs
