import AV0055.Bundle

/-! AV-0055: `dequeue`, capacity and length equal, elements left. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

/-- **`dequeue(rb)`**, the capacity equal to the length, elements left. -/
theorem dequeue_eq_ne (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Deq.Names) (hb : Deq.Body prog ns) (hp : Deq.Ptrs fp ns)
    (nsK : Clo.Names) (H : CollectFns prog fp ns.FromRing.Collect nsK)
    (nsN : DropSliceNop.Names) (hbN : DropSliceNop.Body prog nsN i64T 8 8) (hpN : DropSliceNop.Ptrs fp nsN)
    (hnN : ns.FromRing.DropRing.DropVec.ptr_drop_in_place_103 = nsN.ptr_drop_in_place)
    (v : Int) (tl : List Int) (hxs : ∀ y ∈ v :: tl, I64 y) (hM : ((v :: tl).length : Int) ≤ VEC_WORDS_MAX)
    (hmb : 8 * tl.length < OBJECT_BYTES_SUP) (h0m : 0 < tl.length) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 32 →
      VecBuf 8 8 pre (v :: tl).length (some (kb, ab)) (i64Data (v :: tl)) → kb ≠ r →
      Reaches o (DeqNe prog gp fp vp pre r raddr kb ab v tl (v :: tl).length cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr (v :: tl).length (ptrBytes kb ab) (v :: tl).length ++ (u64Bytes (v :: tl).length).toList).toArray, x1, 8, .Stack, true, ()⟩])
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
  have hT := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a1 a2 a3 a4 a5
      (hk' : pre'[kb]? = some ⟨(i64Data (v :: tl)).toArray, ab, 8, .Heap, true, ()⟩) =>
    to_ring_eq o prog gp fp vp ns.ToRing h_ToRing p_ToRing (v :: tl) hM pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kb ab a1 a2 a3 a4 a5 ⟨hc0, hc1, hk', hab, hdl⟩
  have hD := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a1 a2 a3 a4 a5
      (hk' : pre'[kb]? = some ⟨(i64Data (v :: tl)).toArray, ab, 8, .Heap, true, ()⟩) =>
    dequeue_ring_summary o prog gp fp vp ns.DeqRing h_DeqRing p_DeqRing (v :: tl) hxs 0 (v :: tl).length (Nat.succ_pos _) (Nat.succ_pos _)
      (by omega) pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kb ab (v :: tl).length [] a1 a2 a3 a4 a5
      ⟨hc0, hc1, by rw [List.append_nil]; exact hk', by rw [List.append_nil]; exact hab, by rw [List.append_nil]; exact hdl⟩
  have hlt : (0 + 1) % (v :: tl).length < (v :: tl).length := Nat.mod_lt _ (Nat.succ_pos _)
  have hrt := ringList_tail (v :: tl) 0 (Nat.succ_pos _)
  simp only [List.replicate_zero, List.append_nil, List.tail_cons] at hrt
  have hL : (v :: tl).length - 1 = tl.length := rfl
  have hF := fun (h0m : 0 < tl.length) pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a1 a2 a3 a4 a5
      (hk' : pre'[kb]? = some ⟨(i64Data (v :: tl)).toArray, ab, 8, .Heap, true, ()⟩) =>
    from_ring_ne o prog gp fp vp ns.FromRing h_FromRing p_FromRing nsK H nsN hbN hpN hnN (v :: tl) hxs ((0 + 1) % (v :: tl).length) tl.length hlt h0m
      (Nat.le_succ _) hmb (by exact_mod_cast hM) pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kb ab (v :: tl).length [] a1 a2 a3 a4 a5
      ⟨hc0, hc1, by rw [List.append_nil]; exact hk', by rw [List.append_nil]; exact hab, by rw [List.append_nil]; exact hdl⟩
  simp only [hL] at hrt
  simp only [hrt] at hF
  obtain ⟨v0, v1⟩ := (hxs v List.mem_cons_self).bounds
  have hlc : ((v :: tl).length : Int) = (tl.length : Int) + 1 := by simp
  have g1 : (0 : Int) ≤ tl.length := Int.natCast_nonneg _
  have g2 : (tl.length : Int) < U64_MOD := by omega
  have g3 : (tl.length : Int) + 1 < U64_MOD := by omega
  have g4 : (0 : Int) ≤ (((0 + 1) % (v :: tl).length : Nat) : Int) := Int.natCast_nonneg _
  have g5 : (((0 + 1) % (v :: tl).length : Nat) : Int) < U64_MOD := by omega
  simp only [List.getElem_cons_zero, List.append_nil, hL] at hD hF
  generalize (((0 + 1) % (v :: tl).length : Nat) : Int) = h at *
  have hbox : BoxAddr x1 32 := h1
  clear hL hlt hM hxs hrt hmb
  generalize hd : i64Data (v :: tl) = d at *
  generalize hL : ((v :: tl).length : Int) = L at *
  generalize hq : (tl.length : Int) = q at *
  have hlt1 : q < L := by omega
  have hlt2 : L ≤ q + 1 := by omega
  have hcU : Unit → _ := fun _ => hlc
  clear hlc hd hL hq
  simp only [ringBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero,
    List.toList_toArray, List.cons_append, List.append_assoc, Nat.cast_ofNat] at hT hD hF ⊢
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [ToRing.translation_to_ring]
  minirust_call2 hT entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [DeqRing.translation_dequeue_ring]
  minirust_call2 hD entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [FromRing.translation_from_ring]
  minirust_call_h (hF h0m) entering 2
  obtain ⟨kn, an, hkn, ⟨hal, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [vecFree_append hB0.lt_length] at hcj hpost ⊢
  minirust_split_new hcj hpost hkn
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  subst hkn
  have hR1 : (vecFree pre 8 (some (kb, ab)) d)[r]? = _ := (vecFree_get (hB0.ne_slot hslot)).trans hR
  have hlen1 : (vecFree pre 8 (some (kb, ab)) d).length = pre.length := vecFree_length ..
  clear hT hD hF hR hK hslot hB0
  generalize vecFree pre 8 (some (kb, ab)) d = m1 at *
  have hrl1 : r < m1.length := by omega
  simp only [← hlen1] at ⊢
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  clear hszI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, rfl⟩ := arr40 hsz0
  minirust_step
  repeat minirust_step
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, [], by omega, hal, ?_⟩
  subst hk0
  simp only [← hlen1] at ⊢
  unfold CallExitH
  refine ⟨_, _, _, ?_, ⟨?_, by simp⟩, rfl⟩
  · minirust_junk_split
  · minirust_lookup

end MiniRust.VGTest.AV0055
