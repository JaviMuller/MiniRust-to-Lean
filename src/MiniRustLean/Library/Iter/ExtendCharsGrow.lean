import MiniRustLean.Library.Iter.ExtendCharsInv

/-!
# `Vec::<char>::extend_desugared(chars)`: a character that needs a larger buffer

`size_hint` and `reserve`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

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
/-- The leak condition over the function's own writes. -/
local macro "ext_new" : tactic => `(tactic| (
      repeat first
        | with_reducible refine NewBut.append_in ?_ ?_
        | (with_reducible refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [extSlots] <;> fail)))
        | (with_reducible refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_; (on_goal 1 => rfl); (on_goal 1 => (first | assumption | exact List.mem_cons_of_mem _ hkbi | (simp <;> fail))))
        | (with_reducible refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (with_reducible refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (with_reducible refine NewBut.mono ?_ ?_ hnew; (on_goal 1 => (simp [extSlots] <;> fail)); (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append] at hi ⊢; revert hi; clear * -; tauto))))
      all_goals
        try simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
        repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [extSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [extSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)))

set_option hygiene false in
/-- What the function kept of the `Vec`'s memory. -/
local macro "ext_vec" : tactic => `(tactic| (
      constructor
      case hpre =>
        intro i hi hiv hib
        have hib' : i ≠ kb := by rcases hkbs () with h | h <;> omega
        minirust_lookup
        exact hpre i hi hiv hib
      case hdl => first | assumption | (simp; omega)
      case hab => assumption
      case hkbl => simp; omega
      case hidk => assumption))


set_option hygiene false in
/-- A freed allocation `i` that the function made earlier is none of its locals, so it is unchanged. -/
local macro "ext_old" : tactic => `(tactic| (
      have n0 := ne_of_dead h3' h4' h0 rfl
      have n1 := ne_of_dead h3' h4' h1 rfl
      have n2 := ne_of_dead h3' h4' h2 rfl
      have n3 := ne_of_dead h3' h4' h3 rfl
      have n4 := ne_of_dead h3' h4' K6 rfl
      have n5 := ne_of_dead h3' h4' h32 rfl
      have n6 := ne_of_dead h3' h4' h34 rfl
      have n7 := ne_of_dead h3' h4' h35 rfl
      minirust_lookup
      exact h3'))

set_option hygiene false in
/-- The typed character through the function's own writes. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| exact TypedBytes.at (by assumption) _)

theorem extendChars_next_grow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendChars.Names) (hb : ExtendChars.Body prog ns) (hp : ExtendChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 ks : Nat)
    (hsv : ks < kv) (hvb : kv < kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (hA : ExtAddrs a0 a1 a2 a3 a6 a32 a34 a35)
    (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (v : Int) (m' : Nat) (se : Int)
    (hS : pre[ks]? = some ⟨(sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr).toArray, sa, als, kks, true, ()⟩)
    (has : LocalAddr sa 1 (sl.length + 1 + sr.length)) (hm' : m' ≤ sr.length) (hle : sl.length + 1 + sr.length < TWO_POW_63)
    (hse : sa + sl.length + (m' + 1) = se) (hv0 : 0 ≤ v) (hv1 : v < 128)
    (cap len N : Nat) (hlc : len = cap) (hlN : len + m' + 1 ≤ N) (hN : 8 * N + 16 ≤ VEC_BYTES_MAX) (hc0 : 0 < cap) (D : Bytes) (m : Machine BasicMemory)
    (hm : ExtHead prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 (sa + sl.length) se cap len D m) :
    Reaches o (fun m => ∃ cap', cap' ≤ 2 * N + 4 ∧ ExtMid prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 (sa + sl.length + 1) se cap' len D v m) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, ids, rfl, hkA, hkb2, hD, ⟨hpre, hv, hB, hdl, hab, hkb, hkbl, hidk, hids⟩, ⟨h0, h1, h2, h3, h6, h32, h34⟩, h35, hnew⟩ := hm
  obtain ⟨ha0, ha1, ha2, ha3, ha6, ha32, ha34, ha35⟩ := id hA
  obtain ⟨hav0, hav1, hav2⟩ := id hav
  have hsk : ks < k := by omega
  have hSA : A[ks]? = some ⟨(sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr).toArray, sa, als, kks, true, ()⟩ :=
    (hpre ks (by omega) (by omega) (by omega)).trans hS
  have hal4 : ElemAlign 4 := .inr (.inr (.inl rfl))
  have hse' : sa + sl.length + 1 + (m' : Int) = se := by omega
  obtain ⟨u, hu⟩ : ∃ u, (m' + 3) / 4 = u := ⟨_, rfl⟩
  have hu1 : u ≤ m' + 1 := by omega
  obtain ⟨nc, hnc, hnc1, hnc2⟩ : ∃ nc : Nat, growCap 4 (cap : Nat) ((len : Int) + ((u : Int) + 1)) = nc ∧ cap < nc ∧ nc ≤ 2 * N + 4 :=
    ⟨max 4 (max (cap * 2) (len + (u + 1))), by simp only [growCap, minCap]; norm_num <;> omega, by omega, by omega⟩
  have hsN : (((4 : Nat) : Int) * (nc : Int)).toNat = 4 * nc := by omega
  have hasL : LocalAddr sa 1 (sl ++ (AbstractByte.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance) :: sr).length := by
    rw [List.length_append, List.length_cons, show sl.length + (sr.length + 1) = sl.length + 1 + sr.length by omega]; exact has
  have hBuf : Unit → VecBuf 4 4 A cap (some (kb, ab)) d := fun _ => ⟨hc0, by omega, hB, hdl ▸ hab, hdl⟩
  minirust_open hb hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l6, K6, K6'⟩ := h6.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hkbs : Unit → _ := fun _ => hkb
  have hpv : kv < k := by omega
  have hkvb : kv < kb := by rcases hkb with h | h <;> omega
  clear hkb
  have hvs : Unit → _ := fun _ => hv
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 hv
  minirust_facts
  simp only [soloMachine, extFrame] at ⊢
  rcases hkb2 with e | hkb2
  · have hks : kb < k := by omega
    have es : Unit → _ := fun _ => e
    clear e
    minirust_steps_to [CharsNext.Chars_next]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      charsNext_ascii_summary o prog gp fp vp ns.CharsNext h_CharsNext p_CharsNext p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ (k + 2) a2 .Stack ks sa als kks sl sr v m'
    simp only [hse] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [u32Bytes_ascii hv0 hv1] at ⊢
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 => vecLen_summary o prog gp fp vp ns.VecLen 2305843009213693951 h_VecLen p_VecLen 4 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len a300 a301 a302 a303 a304 a305 a306 a307 a308 (by omega) (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [RawVecCapacity.RawVec_capacity]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity 4 (by decide) (by decide) h_RawVecCapacity p_RawVecCapacity (ptrBytes kb ab) rfl p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] (u64Bytes len).toList cap
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [CharsSizeHint.Chars_size_hint]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      charsSizeHint_summary o prog gp fp vp ns.CharsSizeHint h_CharsSizeHint p_CharsSizeHint m' (by omega) p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ (k + 2) a2 .Stack ks sa als kks (sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr) (sa + sl.length + 1)
    simp only [hse', hu] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecReserve.Vec_reserve]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 => vecReserve_grow_summary o prog gp fp vp ns.VecReserve 4 4 h_VecReserve p_VecReserve (by decide) (by decide) hal4 len (u + 1) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap d a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 (by omega) (by omega) (by rw [hnc]; omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil, hnc] at hC
    minirust_call_h hC entering 3
    clear hC
    obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    clear hfr
    rw [hsN] at hpost
    obtain ⟨d2, hd2⟩ : ∃ d2, d ++ List.replicate (4 * nc - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance) = d2 := ⟨_, rfl⟩
    have hd2l : d2.length = 4 * nc := by rw [← hd2]; simp only [List.length_append, List.length_replicate]; omega
    have hd2t : d2.take (4 * len) = D := by rw [← hd2, List.take_append_of_le_length (by omega)]; exact hD
    rw [hd2] at hpost
    clear hd2
    minirust_split_new hcj hpost hkn
    have hjj := ‹junk = _›
    subst hjj
    obtain ⟨kbn, hkbn⟩ : ∃ x, x = kn := ⟨_, rfl⟩
    subst hkn
    simp only [vecFree] at ⊢
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_store
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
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
            | (refine ⟨⟨d.toArray, ab, 4, .Heap, false, ()⟩, ?_, rfl, rfl⟩
               rw [← h]
               minirust_lookup
               try rfl)
        · exact ⟨b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        rcases List.mem_cons.mp hi with hi | hi
        · exact absurd hi hib
        by_cases hibo : i = kb
        · refine ⟨⟨d.toArray, ab, 4, .Heap, false, ()⟩, ?_, rfl, rfl⟩
          rw [hibo]
          minirust_lookup
          try rfl
        obtain ⟨b, h3', h4'⟩ := hids i hi hibo
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by ext_old, h4'⟩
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
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · apply slot_size
      · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
      · rfl
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · apply slot_size
      · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
      · rfl
    · ext_new
    exact .inr (.inr (by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega))
  · have hkbi : kb ∈ ids := (hkbs ()).elim (fun h => by exfalso; omega) (fun h => h.2.1)
    minirust_steps_to [CharsNext.Chars_next]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      charsNext_ascii_summary o prog gp fp vp ns.CharsNext h_CharsNext p_CharsNext p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ (k + 2) a2 .Stack ks sa als kks sl sr v m'
    simp only [hse] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [u32Bytes_ascii hv0 hv1] at ⊢
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 => vecLen_summary o prog gp fp vp ns.VecLen 2305843009213693951 h_VecLen p_VecLen 4 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len a300 a301 a302 a303 a304 a305 a306 a307 a308 (by omega) (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [RawVecCapacity.RawVec_capacity]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity 4 (by decide) (by decide) h_RawVecCapacity p_RawVecCapacity (ptrBytes kb ab) rfl p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] (u64Bytes len).toList cap
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [CharsSizeHint.Chars_size_hint]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      charsSizeHint_summary o prog gp fp vp ns.CharsSizeHint h_CharsSizeHint p_CharsSizeHint m' (by omega) p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ (k + 2) a2 .Stack ks sa als kks (sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr) (sa + sl.length + 1)
    simp only [hse', hu] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecReserve.Vec_reserve]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 => vecReserve_grow_summary o prog gp fp vp ns.VecReserve 4 4 h_VecReserve p_VecReserve (by decide) (by decide) hal4 len (u + 1) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap d a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 a310 a311 (by omega) (by omega) (by rw [hnc]; omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil, hnc] at hC
    minirust_call_h hC entering 3
    clear hC
    obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    clear hfr
    rw [hsN] at hpost
    obtain ⟨d2, hd2⟩ : ∃ d2, d ++ List.replicate (4 * nc - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance) = d2 := ⟨_, rfl⟩
    have hd2l : d2.length = 4 * nc := by rw [← hd2]; simp only [List.length_append, List.length_replicate]; omega
    have hd2t : d2.take (4 * len) = D := by rw [← hd2, List.take_append_of_le_length (by omega)]; exact hD
    rw [hd2] at hpost
    clear hd2
    minirust_split_new hcj hpost hkn
    have hjj := ‹junk = _›
    subst hjj
    obtain ⟨kbn, hkbn⟩ : ∃ x, x = kn := ⟨_, rfl⟩
    subst hkn
    simp only [vecFree] at ⊢
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_store
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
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
            | (refine ⟨⟨d.toArray, ab, 4, .Heap, false, ()⟩, ?_, rfl, rfl⟩
               rw [← h]
               minirust_lookup
               try rfl)
        · exact ⟨b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        rcases List.mem_cons.mp hi with hi | hi
        · exact absurd hi hib
        by_cases hibo : i = kb
        · refine ⟨⟨d.toArray, ab, 4, .Heap, false, ()⟩, ?_, rfl, rfl⟩
          rw [hibo]
          minirust_lookup
          try rfl
        obtain ⟨b, h3', h4'⟩ := hids i hi hibo
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by ext_old, h4'⟩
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
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · apply slot_size
      · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
      · rfl
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · apply slot_size
      · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
      · rfl
    · ext_new
    exact .inr (.inr (by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega))

end MiniRust.Library
