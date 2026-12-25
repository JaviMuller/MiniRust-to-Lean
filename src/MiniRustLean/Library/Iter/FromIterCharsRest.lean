import MiniRustLean.Library.Iter.FromIterCharsInv

/-!
# `Vec::<char>::from_iter(chars)`: from the allocation to the return

The write of the first character and `extend_desugared` for the others.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

attribute [local minirust_unfold] FromIterChars.c0 FromIterChars.c1 FromIterChars.c2 FromIterChars.c3 FromIterChars.c4

/- The constants of the bundle (sizes, the element type), unfolded by symbolic execution. -/
attribute [local minirust_unfold] ExtendChars.c0 ExtendChars.c1 ExtendChars.c2 ExtendChars.c3 ExtendChars.c4 ExtendChars.c5

/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header unfolded to the bytes the executor wrote. -/
local macro "minirust_call_vec " h:term " entering " k:num : tactic => `(tactic| (
    minirust_split_allocs $k
    apply Reaches.call
    case hd => minirust_depth_le
    case summary =>
      apply $h <;> try minirust_call_side
      all_goals first
        | minirust_call_side
        | (simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
            List.append_nil]; minirust_call_side)
    intro _ hexit
    first | unfold CallExit at hexit | unfold CallExitZ at hexit
    obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
    subst hm
    have hnoheap := CallExit.junk_noHeap hjunk))

set_option hygiene false in
/-- The new buffer among the allocations of the call that made it. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine ⟨by omega, by omega, ?_, (by first | assumption | exact ⟨by omega, by omega, by omega⟩), by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      first | done | assumption))



set_option hygiene false in
/-- The typed character through the function's own writes. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | exact TypedBytes.at (by assumption) _
      | (simp only [List.length_cons, List.length_drop, List.length_append, List.length_nil]; omega))

/-- The leak condition over the function's own writes, down to `h`. -/
local macro "from_new " h:term : tactic => `(tactic| (
      repeat first
        | with_reducible refine NewBut.append_in ?_ ?_
        | (with_reducible refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [fromSlots] <;> fail)))
        | (with_reducible refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_; (on_goal 1 => (first | rfl | assumption)); (on_goal 1 => (simp <;> fail)))
        | (with_reducible refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (with_reducible refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (with_reducible refine NewBut.mono ?_ ?_ $h; (on_goal 1 => (simp [fromSlots] <;> fail)); (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi ⊢; revert hi; clear * -; tauto))))
      all_goals
        try simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
        repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)
        | (refine NewIn.of_callJunk (by assumption) ?_ ?_
           · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
           · intro i hi; simp [hi])))

theorem fromIterChars_rest (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterChars.Names) (hb : FromIterChars.Body prog ns) (hp : FromIterChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (ks : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24) (hkr : ks ≠ r)
    (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (v : Int) (cs : List Int) (hcs : ∀ v ∈ cs, 0 ≤ v ∧ v < 128)
    (hv0 : 0 ≤ v) (hv1 : v < 128)
    (hS : pre[ks]? = some ⟨((sl ++ [(.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]) ++ (asciiBytes cs ++ sr)).toArray, sa, als, kks, true, ()⟩)
    (has : LocalAddr sa 1 ((sl ++ [(.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]).length + cs.length + sr.length))
    (hle : (sl ++ [(.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]).length + cs.length + sr.length < TWO_POW_63)
    (hN : 8 * (cs.length + 1) + 16 ≤ VEC_BYTES_MAX) (sp se : Int) (hsp : sa + ((sl ++ [(.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]).length : Nat) = sp) (hse : sp + (cs.length : Nat) = se)
    (cap : Nat) (hc4 : 4 ≤ cap) (hcM : cap ≤ 2 * (cs.length + 1) + 4) (m : Machine BasicMemory) (hm : FromStart prog gp fp vp ns pre k ks cf callers nb ub r raddr out sp se cap v m) :
    Reaches o (CharsPost prog gp fp vp pre r raddr (v :: cs) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, i7, i8, i11, i14, i15, a0, a1, a5, a6, a27, a28, a2, a3, a7, a8, a11, a14, a15, rfl, hA, ⟨o1, o2, o3, o4, o5, o6, o7⟩, hdl, hab, hpre, g0, g1, g5, g6, g27, g28, g2, g3, g7, g8, g11, g14, g15, gB, hnew⟩ := hm
  obtain ⟨ha0, ha1, ha5, ha6, ha27, ha28, ha2, ha3, ha7, ha8, ha11, ha14, ha15⟩ := id hA
  have hal4 : ElemAlign 4 := .inr (.inr (.inl rfl))
  have hT := typedBytes_ascii hv0 hv1
  have hksl : ks < k := hk ▸ (List.getElem?_eq_some_iff.mp hS).1
  have hSA := (hpre ks hksl).trans hS
  obtain ⟨-, has1, has2⟩ := id has
  have hrl : r < k := by obtain ⟨_, _, h, _⟩ := hslot.elim_bytes; exact hk ▸ h
  have hslotA : RetSlot A r raddr 24 8 := by unfold RetSlot; rw [hpre r hrl]; exact hslot
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rl, hR, hR'⟩ := hslotA.elim24
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, l0, K0, K0'⟩ := g0.elim24
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, l2, K2, K2'⟩ := g2.elim24
  obtain ⟨w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6, w5_7, l5, K5, K5'⟩ := g5.elim8
  obtain ⟨w3_0, w3_1, w3_2, w3_3, l3, K3, K3'⟩ := g3.elim4
  obtain ⟨w8_0, w8_1, w8_2, w8_3, w8_4, w8_5, w8_6, w8_7, l8, K8, K8'⟩ := g8.elim8
  obtain ⟨w11_0, w11_1, w11_2, w11_3, w11_4, w11_5, w11_6, w11_7, l11, K11, K11'⟩ := g11.elim8
  obtain ⟨w15_0, w15_1, w15_2, w15_3, w15_4, w15_5, w15_6, w15_7, l15, K15, K15'⟩ := g15.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  minirust_open hb hp
  rw [u32Bytes_ascii hv0 hv1] at g7
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at g1 g7 g14
  minirust_facts
  simp only [soloMachine, fromFrame] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
    vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 4 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ i14 a14 .Stack [] [] (some (kb, ab)) cap 0
  simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
  minirust_call_vec hC entering 2
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
    ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Unsigned, 4⟩) h_PtrWrite p_PtrWrite 4 4 rfl (by decide) (by decide) hal4 (.Int v) [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] rfl 0 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
  simp only [Nat.cast_zero, Int.add_zero, List.take_zero, List.nil_append, Nat.zero_add] at hC
  minirust_call2 hC entering 3
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SetLen.Vec_set_len]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
    fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 4 h_SetLen p_SetLen 4 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ i14 a14 .Stack [] [] (some (kb, ab)) cap 0 1 a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
  simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
  minirust_call_vec hC entering 3
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ExtendChars.Vec_extend_desugared]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ a0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    extendChars_summary o prog gp fp vp ns.ExtendChars h_ExtendChars p_ExtendChars p₁ k₁ a0 (k + 6) kb ks (by omega) (by omega) h1 a2 .Stack ha2
      cf₁ cs₁ nb₁ ub₁ r₁ s₁ o₁ h2 h3 h4 h5 y0 y1 y2 h6 h7 h8 acc₁ c₁ sa als kks (sl ++ [(.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]) sr cs hcs h9 has hle (cs.length + 1) hN cap 1 ab
  simp only [hsp, hse] at hC
  minirust_call_h hC entering 3
  clear hC
  obtain ⟨cap2, kb2, ab2, d2, ids2, Z, hlc2, hcN2, hD2, hdl2, hab2, hZk, hkb2, hidk, junk, accs, chs, hcj, ⟨hp1, hp2⟩, rfl⟩ := hexit
  obtain ⟨hab20, hab21, hab22⟩ := id hab2
  simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  clear hS hSA
  minirust_facts
  minirust_run 60
  have ecs : 1 + cs.length = (v :: cs).length := by simp only [List.length_cons]; omega
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨cap2, some (kb2, ab2), d2, kb :: ids2, ecs ▸ hlc2, by rw [← ecs]; omega, ?_, ?_, ?_, ?_⟩
  · rw [← ecs, hD2]
    simp [charsBytes, u32Bytes_ascii hv0 hv1]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := hidk i hi
      try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at this
      omega
  · rintro _ _ h
    cases h
    refine ⟨?_, by omega, by omega, by omega⟩
    rcases hkb2 with h | ⟨-, h, -⟩
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h
  refine CallExitH.of_memory hk ?_ ?_ ?_ hrl ?_ ?_
  · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
  · intro i hi hir
    minirust_lookup
    exact hpre i hi
  · minirust_lookup
    try refine congrArg (fun b => some (⟨b, raddr, 8, .Stack, true, ()⟩ : Allocation)) ?_
    simp only [vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, List.toList_toArray, List.length_cons, List.cons_append, List.nil_append]
    minirust_bytes_eq
  · from_new hnew
  · refine ⟨⟨by omega, by omega, ?_, hdl2 ▸ hab2, hdl2⟩, ?_⟩
    · refine Eq.trans ?_ hp1
      rcases hkb2 with h | ⟨h, -, -⟩
      · subst h
        minirust_lookup
        try rfl
      · try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at h
        minirust_lookup
        first | done | rfl | (refine congrArg (fun n => junk[n]?) ?_; omega)
    · intro i hi hn
      rcases List.mem_cons.mp hi with e | hi
      · rw [e] at hn ⊢
        rcases hkb2 with h | ⟨-, -, hZl⟩
        · exact absurd (by rw [h]) (hn ab2)
        · refine ⟨Z, ?_, hZl, hZk⟩
          minirust_lookup
          try rfl
      · by_cases e : i = kb2
        · exact absurd (by rw [e]) (hn ab2)
        · obtain ⟨b, hb, h1, h2⟩ := hp2 i hi e
          have hi2 := hidk i hi
          try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at hi2
          refine ⟨b, Eq.trans ?_ hb, h1, h2⟩
          minirust_lookup
          first | done | rfl | (refine congrArg (fun n => junk[n]?) ?_; omega)

end MiniRust.Library
