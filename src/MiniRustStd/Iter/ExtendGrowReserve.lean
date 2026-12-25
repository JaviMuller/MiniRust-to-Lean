import MiniRustStd.Vec.Basic
import MiniRustStd.Vec.Push
import MiniRustStd.Iter.ExtendGrowInv
import MiniRustStd.Vec.ReserveGrow

/-!
# `Vec::<i64>::extend_desugared(iter)` with growth: an element that needs a larger buffer

`size_hint` and `reserve`.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

open scoped MiniRust.Rules.NewBuffer MiniRust.Rules.TypedBytesAt MiniRust.Library.Rules.Starts

theorem extendGrow_next_grow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (pb : List Allocation)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 : Nat)
    (hP : Starts pb pre) (hbv : pb.length ≤ kv) (hbb : pb.length ≤ kb0) (hvk : kv < k) (hvb : kv ≠ kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (hA : ExtAddrs isz a0 a1 a2 a3 a6 a32 a34 a35)
    (ib : Bytes) (hib : ib.length = isz) (ib1 : Bytes) (v : Int) (hvI : I64 v) (hnx : NextTo o prog gp fp vp ns.StepBy_next isz 8 optI64V ib pb (someI64 v) ib1)
    (lo hi j : Nat) (hlo : lo ≤ j) (hh : RefCallIn o prog gp fp vp ns.StepBy_size_hint isz 8 hintV ib1 pb (hintRange lo hi))
    (cap len N : Nat) (hlc : len = cap) (hlN : len + j + 1 ≤ N) (hN : 16 * N + 32 ≤ VEC_BYTES_MAX) (hc0 : 0 < cap) (D : Bytes) (m : Machine BasicMemory)
    (hm : ExtHead prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap len D m) :
    Reaches o (fun m => ∃ cap', cap' ≤ 2 * N + 4 ∧ ExtMid prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib1 cap' len D v m) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, ids, rfl, hkA, hkb2, hD, ⟨hpre, hv, hB, hdl, hab, hkb, hkbl, hidk, hids⟩, ⟨h0, h1, h2, h3, h6, h32, h34⟩, h35, hnew⟩ := hm
  obtain ⟨ha0, ha1, ha2, ha3, ha6, ha32, ha34, ha35⟩ := id hA
  obtain ⟨hav0, hav1, hav2⟩ := id hav
  obtain ⟨hg0, hg1⟩ := I64.bounds hvI
  have hal8 : ElemAlign 8 := .inr (.inr (.inr rfl))
  obtain ⟨nc, hnc, hnc1, hnc2⟩ : ∃ nc : Nat, growCap 8 (cap : Nat) ((len : Int) + ((lo : Int) + 1)) = nc ∧ cap < nc ∧ nc ≤ 2 * N + 4 :=
    ⟨max 4 (max (cap * 2) (len + (lo + 1))), by simp only [growCap, minCap]; norm_num <;> omega, by omega, by omega⟩
  have hsN : (((8 : Nat) : Int) * (nc : Int)).toNat = 8 * nc := by omega
  have hBuf : Unit → VecBuf 8 8 A cap (some (kb, ab)) d := fun _ => ⟨hc0, by omega, hB, hdl ▸ hab, hdl⟩
  have hSt : Starts pb A := fun i hi => (hpre i (by omega) (by omega) (by omega)).trans (hP i hi)
  minirust_open hb hp
  obtain ⟨hl1, ⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hncF, HN⟩ := hnx.run
  replace HN := HN (k + 2) a2 8 .Stack
  obtain ⟨⟨ph, hph⟩, _, lsh, blh, sth, rfl, hnh, HH⟩ := hh.run
  replace HH := HH (k + 2) a2 8 .Stack
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l6, K6, K6'⟩ := h6.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hkbs : Unit → _ := fun _ => hkb
  have hpv : kv < k := hvk
  have hkvb : kv ≠ kb := by rcases hkb with h | h <;> omega
  clear hkb
  have hvs : Unit → _ := fun _ => hv
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 hv
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  dsimp only [optI64V, hintV] at *
  simp only [FnIn, FnAt, Map.get?] at hpc hncF hph hnh
  subst hib
  minirust_facts
  simp only [soloMachine, extFrame] at ⊢
  rcases hkb2 with e | hkb2
  · have hks : kb < k := by omega
    have es : Unit → _ := fun _ => e
    clear e
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HN entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 => vecLen_summary o prog gp fp vp ns.VecLen VEC_WORDS_MAX h_VecLen p_VecLen 8 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len a300 a301 a302 a303 a304 a305 a306 a307 a308 (by omega) (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HH entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecReserve.Vec_reserve]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 => vecReserve_grow_summary o prog gp fp vp ns.VecReserve 8 8 h_VecReserve p_VecReserve (by decide) (by decide) hal8 len (lo + 1) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap d a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 (by omega) (by omega) (by rw [hnc]; omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil, hnc] at hC
    minirust_call_h hC entering 3
    clear hC
    obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    clear hfr
    rw [hsN] at hpost
    obtain ⟨d2, hd2⟩ : ∃ d2, d ++ List.replicate (8 * nc - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance) = d2 := ⟨_, rfl⟩
    have hd2l : d2.length = 8 * nc := by rw [← hd2]; simp only [List.length_append, List.length_replicate]; omega
    have hd2t : d2.take (8 * len) = D := by rw [← hd2, List.take_append_of_le_length (by omega)]; exact hD
    rw [hd2] at hpost
    clear hd2
    minirust_split_new hcj hpost hkn
    have hjj := ‹junk = _›
    subst hjj
    obtain ⟨kbn, hkbn⟩ : ∃ x, x = kn := ⟨_, rfl⟩
    subst hkn
    simp only [vecFree] at ⊢
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_store
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 11 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨nc, hnc2, _, _, _, kbn, an, d2, kbn :: ids, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, by omega, (by first | exact hd2t | (rw [← hlc]; exact hd2t)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try subst hkbn
    · constructor <;> exact ⟨by omega, by omega, by omega⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    rotate_left
    · constructor
      case hpre =>
        intro i hi hiv hib
        have hib' : i ≠ kb := by rcases hkbs () with h | h <;> omega
        minirust_lookup
        exact hpre i hi hiv hib
      case hdl => exact hd2l
      case hab => exact ⟨by omega, by omega, by omega⟩
      case hkbl => simp; omega
      case hidk =>
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact hidk i hi
      case hkb =>
        refine .inr ⟨by omega, by simp, ?_⟩
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · first
            | (exfalso; omega)
            | (refine ⟨⟨d.toArray, ab, 8, .Heap, false, ()⟩, ?_, rfl, rfl⟩
               rw [← h]
               minirust_lookup
               try rfl)
        · exact ⟨b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        rcases List.mem_cons.mp hi with hi | hi
        · exact absurd hi hib
        by_cases hibo : i = kb
        · refine ⟨⟨d.toArray, ab, 8, .Heap, false, ()⟩, ?_, rfl, rfl⟩
          rw [hibo]
          minirust_lookup
          try rfl
        obtain ⟨b, h3', h4'⟩ := hids i hi hibo
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by grow_old, h4'⟩
      all_goals first
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
    · constructor <;> first
        | (unfold RetSlot; minirust_lookup; (try rfl); done)
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; rw [K6]; rfl)
        | (unfold RetSlot at h6 ⊢; minirust_lookup; exact h6)
    · minirust_lookup; try rfl
    · apply slot_size
      · minirust_lookup; try rfl
      · rfl
    · minirust_lookup; try rfl
    · minirust_lookup; try rfl
    · minirust_lookup; try rfl
    · apply slot_size
      · minirust_lookup; try rfl
      · rfl
    · minirust_new_but extSlots hnew
    exact .inr (.inr (by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega))
  · have hkbi : kb ∈ ids := (hkbs ()).elim (fun h => by exfalso; omega) (fun h => h.2.1)
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HN entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 => vecLen_summary o prog gp fp vp ns.VecLen VEC_WORDS_MAX h_VecLen p_VecLen 8 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len a300 a301 a302 a303 a304 a305 a306 a307 a308 (by omega) (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HH entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecReserve.Vec_reserve]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 => vecReserve_grow_summary o prog gp fp vp ns.VecReserve 8 8 h_VecReserve p_VecReserve (by decide) (by decide) hal8 len (lo + 1) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap d a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 (by omega) (by omega) (by rw [hnc]; omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil, hnc] at hC
    minirust_call_h hC entering 3
    clear hC
    obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    clear hfr
    rw [hsN] at hpost
    obtain ⟨d2, hd2⟩ : ∃ d2, d ++ List.replicate (8 * nc - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance) = d2 := ⟨_, rfl⟩
    have hd2l : d2.length = 8 * nc := by rw [← hd2]; simp only [List.length_append, List.length_replicate]; omega
    have hd2t : d2.take (8 * len) = D := by rw [← hd2, List.take_append_of_le_length (by omega)]; exact hD
    rw [hd2] at hpost
    clear hd2
    minirust_split_new hcj hpost hkn
    have hjj := ‹junk = _›
    subst hjj
    obtain ⟨kbn, hkbn⟩ : ∃ x, x = kn := ⟨_, rfl⟩
    subst hkn
    simp only [vecFree] at ⊢
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_store
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 11 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨nc, hnc2, _, _, _, kbn, an, d2, kbn :: ids, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, by omega, (by first | exact hd2t | (rw [← hlc]; exact hd2t)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try subst hkbn
    · constructor <;> exact ⟨by omega, by omega, by omega⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    rotate_left
    · constructor
      case hpre =>
        intro i hi hiv hib
        have hib' : i ≠ kb := by rcases hkbs () with h | h <;> omega
        minirust_lookup
        exact hpre i hi hiv hib
      case hdl => exact hd2l
      case hab => exact ⟨by omega, by omega, by omega⟩
      case hkbl => simp; omega
      case hidk =>
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact hidk i hi
      case hkb =>
        refine .inr ⟨by omega, by simp, ?_⟩
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · first
            | (exfalso; omega)
            | (refine ⟨⟨d.toArray, ab, 8, .Heap, false, ()⟩, ?_, rfl, rfl⟩
               rw [← h]
               minirust_lookup
               try rfl)
        · exact ⟨b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        rcases List.mem_cons.mp hi with hi | hi
        · exact absurd hi hib
        by_cases hibo : i = kb
        · refine ⟨⟨d.toArray, ab, 8, .Heap, false, ()⟩, ?_, rfl, rfl⟩
          rw [hibo]
          minirust_lookup
          try rfl
        obtain ⟨b, h3', h4'⟩ := hids i hi hibo
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by grow_old, h4'⟩
      all_goals first
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
    · constructor <;> first
        | (unfold RetSlot; minirust_lookup; (try rfl); done)
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; rw [K6]; rfl)
        | (unfold RetSlot at h6 ⊢; minirust_lookup; exact h6)
    · minirust_lookup; try rfl
    · apply slot_size
      · minirust_lookup; try rfl
      · rfl
    · minirust_lookup; try rfl
    · minirust_lookup; try rfl
    · minirust_lookup; try rfl
    · apply slot_size
      · minirust_lookup; try rfl
      · rfl
    · minirust_new_but extSlots hnew
    exact .inr (.inr (by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega))

end MiniRust.Library.ExtendGrow
