import AV0055.Defs

/-! AV-0055: `dequeue` on the ring. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

minirust_generic_library DeqRing from "program.json" fn 6 uses VecLen, VecIndex, I64Clone

/-- **`dequeue_ring(r)`**: the element at `head`, and the ring from the next one on, one element shorter; the buffer stays where it is. -/
theorem dequeue_ring_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DeqRing.Names) (hb : DeqRing.Body prog ns) (hp : DeqRing.Ptrs fp ns) (ys : List Int) (hys : ∀ y ∈ ys, I64 y) (hd sz : Nat) (hh : hd < ys.length)
    (hs0 : 0 < sz) (hs1 : sz < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int) (cap : Nat) (sp : Bytes),
      pre.length = k → RetSlot pre r raddr 48 8 → LocalAddr raddr 8 48 → LocalAddr x0 8 48 → LocalAddr x1 8 40 →
      VecBuf 8 8 pre cap (some (kb, ab)) (i64Data ys ++ sp) → kb ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (i64Bytes ys[hd] ++ ringBytes cap (ptrBytes kb ab) ys.length (((hd + 1) % ys.length : Nat) : Int) ((sz - 1 : Nat) : Int)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ringBytes cap (ptrBytes kb ab) ys.length hd sz).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (DeqRing.translation_dequeue_ring ns) 10 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab cap sp hk hslot hr h0 h1 hB hkr
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have hszI : (48 : Int) ≤ (data.size : Int) := by omega
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, hab, hdl⟩ := hB
  have hdl' := hdl
  simp only [List.length_append, i64Data_length] at hdl'
  obtain ⟨v0, v1⟩ := (hys _ (List.getElem_mem hh)).bounds
  have Lm := buf_load (sp := sp) hh
  obtain ⟨t1, t2, t3, t4, t5⟩ := rem_facts ((hd : Int) + 1) ys.length (by omega) (by omega) (by omega)
  rw [show (((hd + 1) % ys.length : Nat) : Int) = ((hd : Int) + 1) % ys.length by push_cast; rfl, show ((sz - 1 : Nat) : Int) = (sz : Int) - 1 by omega]
  generalize ys[hd] = v at *
  rw [show 8 * hd = (8 * (hd : Int)).toNat by omega] at Lm
  have g0 : (0 : Int) ≤ hd := by omega
  have g2 : (hd : Int) < ys.length := by omega
  have g3 : (0 : Int) < ys.length := by omega
  have g4 : (ys.length : Int) ≤ cap := by omega
  have g5 : (ys.length : Int) ≤ VEC_WORDS_MAX := by omega
  have g7 : (0 : Int) < sz := by omega
  have g8 : (sz : Int) < U64_MOD := by omega
  have g6 : 8 * (hd : Int) + 8 ≤ (i64Data ys ++ sp).length := by rw [hdl]; omega
  clear hys hdl' hh hs0 hs1
  generalize i64Data ys ++ sp = d at *
  generalize (ys.length : Int) = n at *
  generalize (hd : Int) = h at *
  generalize (sz : Int) = s at *
  generalize hme : (h + 1) % n = m at *
  have hLn := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecLen_summary o prog gp fp vp ns.VecLen _ h_VecLen p_VecLen 8 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack []
      ((u64Bytes h).toList ++ (u64Bytes s).toList) (some (kb, ab)) cap n
  have hI := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp ns.VecIndex i64T 8 8 h_VecIndex p_VecIndex rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack [] ((u64Bytes h).toList ++ (u64Bytes s).toList) kb ab cap n h d
  have hCl := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    clone_elem o prog gp fp vp ns.I64Clone h_I64Clone p_I64Clone pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kb ab d h v
  simp only [ringBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_assoc, Nat.cast_ofNat] at hLn hI hCl ⊢
  have hbox : BoxAddr x1 40 := h1
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  minirust_call2 hLn entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 hI entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [I64Clone.impls_clone]
  minirust_call2 hCl entering 2
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_tidy
  clear hszI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, rfl⟩ := arr48 hsz0
  minirust_step
  repeat minirust_step
  minirust_return_any

end MiniRust.VGTest.AV0055
