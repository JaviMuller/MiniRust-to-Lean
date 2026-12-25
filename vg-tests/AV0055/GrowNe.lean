import AV0055.Bundle

/-! AV-0055: `dequeue`, spare capacity, elements left. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

/-- **`dequeue(rb)`**, the capacity above the length, elements left. -/
theorem dequeue_grow_ne (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Deq.Names) (hb : Deq.Body prog ns) (hp : Deq.Ptrs fp ns)
    (nsK : Clo.Names) (H : CollectFns prog fp ns.FromRing.Collect nsK)
    (nsN : DropSliceNop.Names) (hbN : DropSliceNop.Body prog nsN i64T 8 8) (hpN : DropSliceNop.Ptrs fp nsN)
    (hnN : ns.FromRing.DropRing.DropVec.ptr_drop_in_place_103 = nsN.ptr_drop_in_place)
    (hcl : RefCallTo o prog gp fp vp ns.ToRing.VecResize.ExtendWith.impls_clone 8 8 i64T 8 8 (i64Bytes 0) (i64Bytes 0))
    (v : Int) (tl : List Int) (n : Nat) (hxs : ∀ y ∈ v :: tl, I64 y) (hM : 8 * ((v :: tl).length + n) ≤ I64_MAX)
    (hmb : (v :: tl).length ≤ 140737488355328) (hn : 0 < n) (h0m : 0 < tl.length)
    (hG : 8 * growCap 8 (v :: tl).length ((v :: tl).length + n) ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 32 →
      VecBuf 8 8 pre (v :: tl).length (some (kb, ab)) (i64Data (v :: tl)) → kb ≠ r →
      Reaches o (DeqNe prog gp fp vp pre r raddr kb ab v tl (((v :: tl).length : Int) + n) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr (v :: tl).length (ptrBytes kb ab) (v :: tl).length ++ (u64Bytes (((v :: tl).length : Int) + n)).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Deq.translation_dequeue ns) 10 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab hk hslot hr h0 h1 hB hkr
  subst hk
  unfold DeqNe
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have hszI : (40 : Int) ≤ (data.size : Int) := by omega
  have hkl : kb < pre.length := hB.lt_length kb ab rfl
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, hab, hdl⟩ := hB
  obtain ⟨ys, hys⟩ : ∃ ys, ys = v :: tl ++ List.replicate n (0 : Int) := ⟨_, rfl⟩
  have hyl : ys.length = (v :: tl).length + n := by rw [hys]; simp only [List.length_append, List.length_replicate]
  have hyl' : (ys.length : Int) = ((v :: tl).length : Int) + n := by rw [hyl]; push_cast; rfl
  have hy0 : 0 < ys.length := by omega
  have hyI : ∀ y ∈ ys, I64 y := by rw [hys]; exact mem_ring hxs (by decide)
  have hyv : ys[0]'hy0 = v := by subst hys; rfl
  have hL0 : 0 < (v :: tl).length := Nat.succ_pos _
  have hT := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a1 a2 a3 a4 a5
      (hk' : pre'[kb]? = some ⟨(i64Data (v :: tl)).toArray, ab, 8, .Heap, true, ()⟩) =>
    to_ring_grow o prog gp fp vp ns.ToRing h_ToRing p_ToRing hcl (v :: tl) n hn (by omega) hG pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kb ab
      a1 a2 a3 a4 a5 ⟨hc0, hc1, hk', hab, hdl⟩
  have hD := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    dequeue_ring_summary o prog gp fp vp ns.DeqRing h_DeqRing p_DeqRing ys hyI 0 (v :: tl).length hy0 hL0
      (by omega) pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  have hlt : (0 + 1) % ys.length < ys.length := Nat.mod_lt _ hy0
  have hL : (v :: tl).length - 1 = tl.length := rfl
  have hrt := ringList_tail (v :: tl) n (Nat.succ_pos _)
  rw [← hys] at hrt
  simp only [List.tail_cons, hL] at hrt
  have hF := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    from_ring_ne o prog gp fp vp ns.FromRing h_FromRing p_FromRing nsK H nsN hbN hpN hnN ys hyI ((0 + 1) % ys.length) tl.length hlt h0m
      (by rw [hyl]; simp only [List.length_cons]; omega) (by simp only [List.length_cons] at hmb; omega) (by omega) pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  simp only [hrt] at hF
  obtain ⟨v0, v1⟩ := (hxs v List.mem_cons_self).bounds
  have hlc : ((v :: tl).length : Int) = (tl.length : Int) + 1 := by simp
  have g1 : (0 : Int) ≤ tl.length := Int.natCast_nonneg _
  have g2 : (tl.length : Int) < U64_MOD := by omega
  have g3 : ((v :: tl).length : Int) + n < U64_MOD := by omega
  have g4 : (0 : Int) ≤ (((0 + 1) % ys.length : Nat) : Int) := Int.natCast_nonneg _
  have g5 : (((0 + 1) % ys.length : Nat) : Int) < U64_MOD := by omega
  have g6 : (0 : Int) < n := by omega
  simp only [hyv, hL, hyl'] at hD
  simp only [hyl'] at hF
  rw [← hys] at hT
  generalize (((0 + 1) % ys.length : Nat) : Int) = h at *
  have hbox : BoxAddr x1 32 := h1
  clear hL hlt hM hxs hmb hyI hyv hy0 hyl hyl' hrt hys hcl hn
  generalize i64Data ys = Y at *
  generalize hd : i64Data (v :: tl) = d at *
  generalize hL : ((v :: tl).length : Int) = L at *
  generalize (n : Int) = ni at *
  generalize ht : L + ni = t at *
  generalize hq : (tl.length : Int) = q at *
  have hlt1 : q < L := by omega
  have hlt2 : L ≤ q + 1 := by omega
  have hlt3 : L < t := by omega
  clear hlc hd hL hq ht
  simp only [ringBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero,
    List.toList_toArray, List.cons_append, List.append_assoc, Nat.cast_ofNat] at hT hD hF ⊢
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [ToRing.translation_to_ring]
  minirust_call_h hT entering 2
  obtain ⟨kr, ar, cap, sp, hkr1, hle, hcapg, hal1, hfr1, hDl, junk1, accs1, chs1, hcj1, hpost1, rfl⟩ := hexit
  have hD' := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a1 a2 a3 a4 a5
      (hk' : pre'[kr]? = some ⟨(Y ++ sp).toArray, ar, 8, .Heap, true, ()⟩) =>
    hD pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kr ar cap sp a1 a2 a3 a4 a5 ⟨by omega, by omega, hk', by rw [hDl]; exact hal1, hDl⟩
  have hF' := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a1 a2 a3 a4 a5
      (hk' : pre'[kr]? = some ⟨(Y ++ sp).toArray, ar, 8, .Heap, true, ()⟩) =>
    hF pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kr ar cap sp a1 a2 a3 a4 a5 ⟨by omega, by omega, hk', by rw [hDl]; exact hal1, hDl⟩
  have gc : (cap : Int) < U64_MOD := by omega
  have gc0 : (0 : Int) < cap := by omega
  clear hD hF hT hcapg hG
  generalize Y ++ sp = D at *
  generalize (cap : Int) = ci at *
  minirust_fresh hfr1
  have es : ∀ Z : List Allocation, (pre ++ Z).set kb ⟨d.toArray, ab, 8, .Heap, false, ()⟩ = vecFree pre 8 (some (kb, ab)) d ++ Z :=
    fun Z => List.set_append_left _ _ hkl
  simp only [es] at hcj1 hpost1 ⊢
  minirust_split_new hcj1 hpost1 hkr1
  have hR1 : (vecFree pre 8 (some (kb, ab)) d)[r]? = _ := (vecFree_get (hB0.ne_slot hslot)).trans hR
  have hlen1 : (vecFree pre 8 (some (kb, ab)) d).length = pre.length := vecFree_length ..
  clear hR hK hslot hB0 es
  generalize vecFree pre 8 (some (kb, ab)) d = m1 at *
  have hrl1 : r < m1.length := by omega
  obtain ⟨kr0, hkr0⟩ : ∃ x, x = kr := ⟨_, rfl⟩
  simp only [← hlen1] at ⊢ hkr1
  subst hkr1
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [DeqRing.translation_dequeue_ring]
  minirust_call2 hD' entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [FromRing.translation_from_ring]
  minirust_call_h hF' entering 2
  obtain ⟨kn, an, hkn, ⟨hal, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp (disch := minirust_lookup_disch) only [vecFree, List.set_append_left, List.set_append_right, List.set_cons_of_pos,
    List.set_cons_of_eq_zero, List.length_append, List.length_cons, List.length_set, List.length_nil] at hcj hpost ⊢
  minirust_split_new hcj hpost hkn
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  subst hkn
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  clear hszI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, rfl⟩ := arr40 hsz0
  minirust_step
  repeat minirust_step
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, [kr0], by omega, hal, ?_⟩
  subst hk0 hkr0
  unfold CallExitH
  refine ⟨_, _, _, ?_, ⟨?_, ?_⟩, rfl⟩
  · simp only [CallJunk.append_iff, CallJunk.cons_iff, CallJunk.nil, and_true, true_and, reduceCtorEq, false_and, or_false,
      and_false, false_or, List.mem_cons, List.not_mem_nil]
    repeat' apply And.intro
    all_goals first
      | assumption
      | (apply CallJunk.of_dead; assumption)
      | exact .inr trivial
      | ((try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]); omega)
  · minirust_lookup
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨⟨D.toArray, ar, 8, .Heap, false, ()⟩, by minirust_lookup, rfl⟩

end MiniRust.VGTest.AV0055
