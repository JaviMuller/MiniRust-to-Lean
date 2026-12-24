import MiniRustLean.Library.ConvertToVecDInv

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory: up to the loop

From the return of `with_capacity_in` to the loop head: `spare_capacity_mut` and the iterator.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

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
      refine ⟨by omega, by omega, ?_, (by first | assumption | (rw [hcb]; assumption) | exact ⟨by omega, by omega, by omega⟩), by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      first | done | assumption))

/-- Side conditions of the calls: slices of the caller through the function's own writes. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine SliceRef.append _ ?_
      refine SliceRef.frame (by assumption) ?_
      intro _ _ h
      cases h
      simp (disch := omega) only [List.getElem?_set_ne]
      done))

/-- A slot of 32 bytes whose bytes the postcondition does not name. -/
private theorem slot32 {A : List Allocation} {i : Nat} {a : Int} {w : Array (AbstractByte BasicProvenance)}
    (h : A[i]? = some ⟨w, a, 8, .Stack, true, ()⟩) (hw : w.size = 32) :
    ∃ w : Array (AbstractByte BasicProvenance), w.size = 32 ∧ A[i]? = some ⟨w, a, 8, .Stack, true, ()⟩ := ⟨w, hw, h⟩

set_option hygiene false in
/-- The leak condition over the function's own writes. -/
local macro "clone_new" : tactic => `(tactic| (
      repeat first
        | refine NewBut.append_in ?_ ?_
        | (refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [cloneSlots] <;> fail)))
        | (refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_; (on_goal 1 => rfl); (on_goal 1 => (simp <;> fail)))
        | (refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (refine NewBut.mono ?_ ?_ hnew; (on_goal 1 => (simp [cloneSlots] <;> fail)); (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append] at hi ⊢; tauto))))
      all_goals
        try simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
        repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [cloneSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [cloneSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)
        | (refine NewIn.of_callJunk hcj ?_ ?_
           · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
           · intro i hi; simp [hi])))

theorem convertToVecD_enter {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ 9223372036854775807)
    (rp : Rep α) (xs : List α) (n : Nat) (hn0 : 0 < n) (hn : sz * n < 9223372036854775808) (ks : Nat) (sp : Int) (pre : List Allocation) (k : Nat)
    (hk : pre.length = k) (hQ : SliceRef sz 8 pre n (some (ks, sp)))
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 : Int) (m : Machine BasicMemory)
    (hm : CloneStart prog gp fp vp ns pt sz n (sz * n) ks sp pre k cf callers nb ub r raddr out a0 a1 a2 m) :
    Reaches o (fun m => ∃ (i3 kb i7 i10 i12 i13 i20 : Nat) (a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 : Int),
        CloneAddrs (sz * n) a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab ∧ CloneAddrs2 a7 a10 a12 a13 a20 ∧
        CloneInv prog gp fp vp ns pt sz n ks sp rp xs pre k cf callers nb ub r raddr out i3 kb i7 i10 i12 i13 i20 a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 0 m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, a3, a21, a26, a27, a34, a35, a36, a46, a47, a48, i3, kb, ab, d, rfl, hA, hM, h46, h47, hnew⟩ := hm
  obtain ⟨ha0, ha1, ha2, ha3, ha21, ha26, ha27, ha34, ha35, ha36, ha46, ha47, ha48, hab⟩ := id hA
  obtain ⟨hpre, h0, h1, h2, h21, h26, h27, h34, h35, h36, h48, h3, hd, hdl, hi3, hkb, hkbl⟩ := hM
  minirust_open hb hp
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have n1 : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have n2 : sz ≤ sz * n := Nat.le_mul_of_pos_right sz hn0
  have hcI : (sz : Int) * n = ((sz * n : Nat) : Int) := by push_cast; rfl
  have hcI' : (n : Int) * sz = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
  have hQA : SliceRef sz 8 A n (some (ks, sp)) := hQ.frame fun i a h => by
    obtain ⟨_, _, _, _, _, _, h', _⟩ := hQ
    cases h; exact hpre _ (by have := (List.getElem?_eq_some_iff.mp h').1; omega)
  obtain ⟨sa, als, kks, sl, S, sr, hSA, hSl, hsp, hspa, ⟨hs1, hs2, hs3⟩, -⟩ := id hQA
  have hspb : 0 < sp ∧ sp + ((sz * n : Nat) : Int) < 18446744073709551616 := by
    rw [← hSl]; constructor <;> omega
  obtain ⟨hsp0, hsp1⟩ := hspb
  have hksk : ks < k := by
    obtain ⟨_, _, _, _, _, _, h', _⟩ := hQ
    have := (List.getElem?_eq_some_iff.mp h').1; omega
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  generalize hcb : sz * n = cb at *
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l4, K4, K4'⟩ := h26.elim8
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, l6, K6, K6'⟩ := h34.elim16
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, l7, K7, K7'⟩ := h35.elim8
  obtain ⟨s0, l8, K8, K8'⟩ := h36.elim1
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, l9, K9, K9'⟩ := h46.elim8
  have h3s : Unit → _ := fun _ => h3
  have h1s : Unit → _ := fun _ => h1
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h3
  replace hsp := hsp.symm
  minirust_facts
  simp only [soloMachine, cloneFrame1] at ⊢
  minirust_steps_to [SpareCapacity.Vec_spare_capacity_mut]
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    spareCapacity_summary o prog gp fp vp ns.SpareCapacity pt sz h_SpareCapacity p_SpareCapacity hpt0 hsz hsz2
      pre k r raddr x0 x1 acc cf callers nb ub c out i3 a3 .Stack [] [] kb ab n 0 d
  simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Int.add_zero, List.nil_append, List.append_nil, Nat.mul_zero, Int.sub_zero] at hC
  minirust_call_vec hC entering 2
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceIter.slice_iter]
  minirust_call2 (sliceIter_summary o prog gp fp vp ns.SliceIter pt sz 8 h_SliceIter p_SliceIter hpt0 hsz hal (q := some (ks, sp)) (n := n) (nI := n)) entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_block 9 0
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨i3, kb, _, _, _, _, _, a3, a21, a26, a27, a34, a35, a36, a46, a47, a48, ab, _, _, _, _, _, hA, ?_, _, _, _, d, n, 0, [], rfl, ?_, ?_⟩
  · constructor <;> first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> omega)
  · constructor
    case hpre => intro i hi; minirust_lookup; exact hpre i hi
    case hdl => first | assumption | (rw [hcb]; assumption) | omega
    case hi3 => omega
    case hkb => omega
    case hkbl => simp; omega
    all_goals first
      | (unfold RetSlot; minirust_lookup; (try rfl); done)
      | (unfold RetSlot; minirust_lookup; assumption)
      | (minirust_lookup; (try rfl); done)
      | (minirust_lookup; assumption)
      | (minirust_lookup; exact h3s ())
      | (minirust_lookup; exact h1s ())
  · constructor
    case hu0 => omega
    case hu1 => omega
    case ht => omega
    case h7i => omega
    case h10i => omega
    case h12i => omega
    case h13i => omega
    case h13 =>
      apply slot32
      · minirust_lookup
        first | done | rfl | assumption
      · first | rfl | exact hw13
    case h20i => omega
    case h20l => simp <;> omega
    case hs => simp [Rep.seq]
    case hids => intro i hi; cases hi
    case hnd => exact .nil
    case h20 =>
      simp only [Nat.mul_zero, Nat.cast_zero, Int.add_zero, hcb]
      minirust_lookup
      refine congrArg (fun b => some (⟨b, _, 8, .Stack, true, ()⟩ : Allocation)) ?_
      simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append]
      minirust_bytes_eq
    case hnew => clone_new
    all_goals first
      | (unfold RetSlot; minirust_lookup; (try rfl); done)
      | (unfold RetSlot; minirust_lookup; assumption)
      | (minirust_lookup; (try rfl); done)
      | (minirust_lookup; assumption)

end MiniRust.Library
