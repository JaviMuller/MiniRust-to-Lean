import MiniRustStd.Iter.FromIterGrowInv
import MiniRustStd.Iter.ExtendGrow
import MiniRustStd.Vec.Push
import MiniRustStd.Vec.ToVec

/-!
# `Vec::<i64>::from_iter(iter)` with growth: from the allocation to the return

The write of the first element and `extend_desugared` for the others.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

open scoped MiniRust.Rules.NewBuffer MiniRust.Rules.TypedBytesAt MiniRust.Library.Rules.Starts

/-- The last byte of an `i64` in the form that its decoding takes. -/
@[local minirust_simps] theorem emod_top_byte' (x : Int) :
    (x % U64_MOD).toNat / 72057594037927936 % 256 = (x % U64_MOD).toNat / 72057594037927936 := Nat.mod_eq_of_lt (by omega)

/-- `Starts` in a memory with a changed or a new allocation behind the caller's, as rewriting rules for the validity check of the iterator. -/
@[local minirust_simps] theorem starts_set_iff {pb M : List Allocation} {i : Nat} (hi : pb.length ≤ i) (a : Allocation) :
    Starts pb (M.set i a) ↔ Starts pb M :=
  forall₂_congr fun n hn => by rw [List.getElem?_set_ne (by omega)]

@[local minirust_simps] theorem starts_append_iff {pb M : List Allocation} (hl : pb.length ≤ M.length) (L : List Allocation) :
    Starts pb (M ++ L) ↔ Starts pb M :=
  forall₂_congr fun n hn => by rw [List.getElem?_append_left (by omega)]

theorem fromIterGrow_rest (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : FromIterNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : FromIterNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24)
    (pb : List Allocation) (hP : Starts pb pre) (t : Ty) (g : Nat → Int) (j : Nat) (hgI : I64 (g 0))
    (ib : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pb (mapV mf isz).ty vI ib)
    (hrow : GrowRow o prog gp fp vp ns.ExtendNext.StepBy_next ns.ExtendNext.StepBy_size_hint isz t g pb j 1 ib)
    (hN : 16 * (j + 1) + 32 ≤ VEC_BYTES_MAX)
    (cap : Nat) (hc4 : 4 ≤ cap) (hcM : cap ≤ 2 * (j + 1) + 4) (m : Machine BasicMemory) (hm : FromStart prog gp fp vp ns isz mf pre k cf callers nb ub r raddr out ib cap (g 0) m) :
    Reaches o (CollectPost prog gp fp vp pre r raddr g (1 + j) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, i7, i8, i11, i14, i15, a0, a1, a5, a6, a27, a28, a2, a3, a7, a8, a11, a14, a15, rfl, hA, ⟨o1, o2, o3, o4, o5, o6, o7⟩, hdl, hab, hpre, g0, g1, g5, g6, g27, g28, g2, g3, g7, g8, g11, g14, g15, gB, hnew⟩ := hm
  obtain ⟨ha0, ha1, ha5, ha6, ha27, ha28, ha2, ha3, ha7, ha8, ha11, ha14, ha15⟩ := id hA
  have hal8 : ElemAlign 8 := .inr (.inr (.inr rfl))
  obtain ⟨hg0, hg1⟩ := I64.bounds hgI
  have hPl := hP.length
  have hel : (i64Bytes (g 0)).length = 8 := rfl
  have hrl : r < k := by obtain ⟨_, _, h, _⟩ := hslot.elim_bytes; exact hk ▸ h
  have hslotA : RetSlot A r raddr 24 8 := by unfold RetSlot; rw [hpre r hrl]; exact hslot
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rl, hR, hR'⟩ := hslotA.elim24
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, l0, K0, K0'⟩ := g0.elim24
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, l2, K2, K2'⟩ := g2.elim24
  obtain ⟨w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6, w5_7, l5, K5, K5'⟩ := g5.elim8
  obtain ⟨w3_0, w3_1, w3_2, w3_3, w3_4, w3_5, w3_6, w3_7, w3_8, w3_9, w3_10, w3_11, w3_12, w3_13, w3_14, w3_15, l3, K3, K3'⟩ := g3.elim16
  obtain ⟨w8_0, w8_1, w8_2, w8_3, w8_4, w8_5, w8_6, w8_7, l8, K8, K8'⟩ := g8.elim8
  obtain ⟨w11_0, w11_1, w11_2, w11_3, w11_4, w11_5, w11_6, w11_7, l11, K11, K11'⟩ := g11.elim8
  obtain ⟨w15_0, w15_1, w15_2, w15_3, w15_4, w15_5, w15_6, w15_7, l15, K15, K15'⟩ := g15.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hSt : Starts pb A := fun i hi => (hpre i (by omega)).trans (hP i hi)
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hI' : TypedAt A (mapV mf isz).ty vI ib := by have := hI.append (A.drop pb.length); rwa [hSt.eq] at this
  obtain ⟨hdec, henc, -, habi, hret⟩ := hI'
  have hchk := fun (M : List Allocation) (hM : Starts pb M) => by
    have := (hI.append (M.drop pb.length)).check []; rw [List.append_nil, hM.eq] at this; exact this
  dsimp only [mapV] at hdec henc hchk habi hret
  have htv : TypedBytes (.Int ⟨.Signed, 8⟩) (.Int (g 0)) (i64Bytes (g 0)) := TypedBytes.int (encodeInt_i64 hgI) (by decide)
  subst hib
  minirust_open hb hp
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, i64Bytes, i64LE, List.map_cons, List.map_nil] at g7 g14 htv
  minirust_facts
  simp only [soloMachine, fromFrame] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
    vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ i14 a14 .Stack [] [] (some (kb, ab)) cap 0
  simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
  minirust_call_vec hC entering 2
  clear hC
  simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
    ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Signed, 8⟩) h_PtrWrite p_PtrWrite 8 8 rfl (by decide) (by decide) hal8 (.Int (g 0)) (i64Bytes (g 0)) rfl 0 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
  simp only [Nat.cast_zero, Int.add_zero, List.take_zero, List.nil_append, Nat.zero_add, i64Bytes, i64LE, List.map_cons, List.map_nil] at hC
  minirust_call2 hC entering 3
  clear hC
  simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SetLen.Vec_set_len]
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
    fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 8 h_SetLen p_SetLen 8 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ i14 a14 .Stack [] [] (some (kb, ab)) cap 0 1 a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
  simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
  minirust_call_vec hC entering 3
  clear hC
  simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ExtendNext.Vec_extend_desugared]
  have hdN : (i64Bytes (g 0) ++ d.drop 8).length = 8 * cap := by rw [List.length_append, hel, List.length_drop]; omega
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ a0 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    extendGrow_summary o prog gp fp vp ns.ExtendNext ib.length mf h_ExtendNext p_ExtendNext his his2 his8 pb t g j 1 ib rfl vI hI hrow p₁ k₁ a0 (k + 6) kb h0 (by omega) (by omega) h1 (by omega) h2 a2 .Stack ha2
      cf₁ cs₁ nb₁ ub₁ r₁ s₁ o₁ h3 h4 h5 h6 y0 y1 y2 h7 h8 h9 acc₁ c₁ (j + 1) hN cap 1 ab (i64Bytes (g 0) ++ d.drop 8) h10 h11 hdN
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append, emod_top_byte'] at hC
  minirust_call_h hC entering 3
  clear hC
  obtain ⟨cap2, kb2, ab2, d2, ids2, Z, hlc2, hcN2, hD2, hdl2, hab2, hZk, hkb2, hidk, junk, accs, chs, hcj, ⟨hp1, hp2⟩, rfl⟩ := hexit
  obtain ⟨hab20, hab21, hab22⟩ := id hab2
  simp only [soloMachine, callFrame1, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  simp only [soloMachine, callFrame1, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_facts
  minirust_run 60
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨cap2, some (kb2, ab2), d2, kb :: ids2, hlc2, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hD2, Nat.add_comm 1 j, elemsI64]
    refine congrArg (· ++ elemsI64 g 1 j) ?_
    simp [i64Bytes, i64LE]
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
  refine Library.CallExitH.of_memory hk ?_ ?_ ?_ hrl ?_ ?_
  · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
  · intro i hi hir
    minirust_lookup
    exact hpre i hi
  · minirust_lookup
    try refine congrArg (fun b => some (⟨b, raddr, 8, .Stack, true, ()⟩ : Allocation)) ?_
    simp only [vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, List.toList_toArray, List.length_cons, List.cons_append, List.nil_append]
    minirust_bytes_eq
  · minirust_new_but fromSlots hnew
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

end MiniRust.Library.ExtendGrow
