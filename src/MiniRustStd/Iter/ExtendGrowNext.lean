import MiniRustStd.Vec.Basic
import MiniRustStd.Vec.Push
import MiniRustStd.Iter.ExtendGrowInv

/-!
# `Vec::<i64>::extend_desugared(iter)` with growth: the next element

The end of the iterator, and an element that fits into the capacity.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

open scoped MiniRust.Rules.NewBuffer MiniRust.Rules.TypedBytesAt MiniRust.Library.Rules.Starts

theorem extendGrow_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (pb : List Allocation)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 : Nat)
    (hP : Starts pb pre) (hbv : pb.length ≤ kv) (hbb : pb.length ≤ kb0) (hvk : kv < k) (hvb : kv ≠ kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (hA : ExtAddrs isz a0 a1 a2 a3 a6 a32 a34 a35)
    (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (hrv : r ≠ kv) (hrb : r ≠ kb0)
    (ib : Bytes) (hib : ib.length = isz) (ib1 : Bytes) (hnx : NextTo o prog gp fp vp ns.StepBy_next isz 8 optI64V ib pb noneI64 ib1)
    (cap len N : Nat) (hlc : len ≤ cap) (hcN : cap ≤ 2 * N + 4) (D : Bytes) (m : Machine BasicMemory)
    (hm : ExtHead prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap len D m) :
    Reaches o (ExtExit prog gp fp vp pre k kv kb0 av kd cf callers nb out len N D) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, ids, rfl, hkA, hkb2, hD, ⟨hpre, hv, hB, hdl, hab, hkb, hkbl, hidk, hids⟩, ⟨h0, h1, h2, h3, h6, h32, h34⟩, h35, hnew⟩ := hm
  obtain ⟨ha0, ha1, ha2, ha3, ha6, ha32, ha34, ha35⟩ := id hA
  obtain ⟨hav0, hav1, hav2⟩ := id hav
  have hrl : r < k := by obtain ⟨_, _, h, _⟩ := hslot.elim_bytes; exact hk ▸ h
  obtain ⟨data, hsz0, -, hR0⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have hRA : A[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := (hpre r hrl hrv hrb).trans hR0
  have hbr : r ≠ kb := by rcases hkb with h | h <;> omega
  have hSt : Starts pb A := fun i hi => (hpre i (by omega) (by omega) (by omega)).trans (hP i hi)
  minirust_open hb hp
  obtain ⟨hl1, ⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, HN⟩ := hnx.run
  replace HN := HN (k + 2) a2 8 .Stack
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l6, K6, K6'⟩ := h6.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hkbs : Unit → _ := fun _ => hkb
  have hpv : kv < k := hvk
  have hkvb : kv ≠ kb := by rcases hkb with h | h <;> omega
  clear hkb
  have hvs : Unit → _ := fun _ => hv
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 hv
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  dsimp only [optI64V] at *
  simp only [FnIn, FnAt, Map.get?] at hpc hnc
  subst hib
  minirust_facts
  simp only [soloMachine, extFrame] at ⊢
  rcases hkb2 with e | hkb2
  · have hks : kb < k := by omega
    clear e
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HN entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 48
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, cap, kb, ab, d, ids, rfl, ?_, hlc, hcN, hD, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · grow_vec
      case hkb =>
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · exact .inl h
        · exact .inr ⟨h1', h2', b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        obtain ⟨b, h3', h4'⟩ := hids i hi hib
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by grow_old, h4'⟩
      all_goals first
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
    · minirust_new_but extSlots hnew
  · skip
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HN entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 48
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, cap, kb, ab, d, ids, rfl, ?_, hlc, hcN, hD, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · grow_vec
      case hkb =>
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · exact .inl h
        · exact .inr ⟨h1', h2', b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        obtain ⟨b, h3', h4'⟩ := hids i hi hib
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by grow_old, h4'⟩
      all_goals first
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
    · minirust_new_but extSlots hnew

theorem extendGrow_next (o : Oracle) (prog : Program)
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
    (cap len : Nat) (hlc : len < cap) (hcM : cap ≤ VEC_WORDS_MAX) (D : Bytes) (m : Machine BasicMemory)
    (hm : ExtHead prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap len D m) :
    Reaches o (ExtMid prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib1 cap len D v) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, ids, rfl, hkA, hkb2, hD, ⟨hpre, hv, hB, hdl, hab, hkb, hkbl, hidk, hids⟩, ⟨h0, h1, h2, h3, h6, h32, h34⟩, h35, hnew⟩ := hm
  obtain ⟨ha0, ha1, ha2, ha3, ha6, ha32, ha34, ha35⟩ := id hA
  obtain ⟨hav0, hav1, hav2⟩ := id hav
  obtain ⟨hg0, hg1⟩ := I64.bounds hvI
  have hncap : (len : Int) ≠ cap := by omega
  have hSt : Starts pb A := fun i hi => (hpre i (by omega) (by omega) (by omega)).trans (hP i hi)
  minirust_open hb hp
  obtain ⟨hl1, ⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, HN⟩ := hnx.run
  replace HN := HN (k + 2) a2 8 .Stack
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l6, K6, K6'⟩ := h6.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hkbs : Unit → _ := fun _ => hkb
  have hpv : kv < k := hvk
  have hkvb : kv ≠ kb := by rcases hkb with h | h <;> omega
  clear hkb
  have hvs : Unit → _ := fun _ => hv
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 hv
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  dsimp only [optI64V] at *
  simp only [FnIn, FnAt, Map.get?] at hpc hnc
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
    minirust_steps_to_block 11 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, d, ids, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, by omega, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> exact ⟨by omega, by omega, by omega⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    rotate_left
    · grow_vec
      case hkb =>
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · exact .inl h
        · exact .inr ⟨h1', h2', b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        obtain ⟨b, h3', h4'⟩ := hids i hi hib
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
    exact .inl (es ())
  · skip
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
    minirust_steps_to_block 11 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, d, ids, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, by omega, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> exact ⟨by omega, by omega, by omega⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    rotate_left
    · grow_vec
      case hkb =>
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · exact .inl h
        · exact .inr ⟨h1', h2', b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        obtain ⟨b, h3', h4'⟩ := hids i hi hib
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
    exact .inr (.inl ⟨by omega, by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega⟩)

end MiniRust.Library.ExtendGrow
