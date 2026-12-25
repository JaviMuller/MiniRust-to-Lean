import MiniRustCore.Equations.Attr
import MiniRustCore.Equations.Monad
import Mathlib.Tactic.SplitIfs

/-!
# The `minirust_unfold` simp set

Registers the defining equations of the interpreter (and of the libspecr helpers it uses) in
the simp set `minirust_unfold`. Unfolding with this set and the `MachineM.run'` equations of
`MiniRustCore.Equations.Monad` executes a concrete program symbolically, with the oracle and the
fuel left abstract.
-/

namespace MiniRust
variable {M : Type} [Memory M]
open Machine

/-! ### `Ty.Tuple` with a field list that is a variable

The executor decodes a tuple and compares two tuples' ABI field by field, which needs the field
list to be a literal. For a struct whose fields are a parameter (a summary for every payload type,
`MiniRustTools/Types/TypedBytes.lean`) the two functions must stay folded, so that the summary's hypotheses about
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

/-! Running memory operations (`MiniRustCore.Equations.Monad`): `MemM` code, `allocate` in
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
