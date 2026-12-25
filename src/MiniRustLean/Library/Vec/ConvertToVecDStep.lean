import MiniRustLean.Library.Vec.ConvertToVecDInv

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory: one element

One round of the loop: the element is cloned and written into the new buffer.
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

set_option hygiene false in
/-- Side conditions of the calls: slices and values of the caller through the function's own writes. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | exact TypedBytes.at (by assumption) _
      | (refine SliceRef.append _ ?_
         refine SliceRef.frame (by assumption) ?_
         intro _ _ h
         cases h
         simp (disch := omega) only [List.getElem?_set_ne]
         done)
      | (refine hrA _ ?_
         intro i hi
         minirust_lookup
         done)
      | exact fun h => absurd (hidk _ h) (by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega)
      | (unfold RetSlot; minirust_lookup; (try rfl); done))

/-- A slot of 32 bytes whose bytes the postcondition does not name. -/
private theorem slot32 {A : List Allocation} {i : Nat} {a : Int} {w : Array (AbstractByte BasicProvenance)}
    (h : A[i]? = some ⟨w, a, 8, .Stack, true, ()⟩) (hw : w.size = 32) :
    ∃ w : Array (AbstractByte BasicProvenance), w.size = 32 ∧ A[i]? = some ⟨w, a, 8, .Stack, true, ()⟩ := ⟨w, hw, h⟩

set_option hygiene false in
/-- The leak condition over the function's own writes. -/
local macro "clone_new" : tactic => `(tactic| (
      repeat first
        | with_reducible refine NewBut.append_in ?_ ?_
        | (with_reducible refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [cloneSlots] <;> fail)))
        | (with_reducible refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_; (on_goal 1 => rfl); (on_goal 1 => (simp <;> fail)))
        | (with_reducible refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (with_reducible refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (with_reducible refine NewBut.mono ?_ ?_ hnew; (on_goal 1 => (simp [cloneSlots] <;> fail)); (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append] at hi ⊢; revert hi; clear * -; tauto))))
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

theorem convertToVecD_step {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (hty : ∀ A x ids bs, rp A x ids bs → bs.length = sz → ∃ v, TypedBytes pt v bs)
    (xs : List α) (n : Nat) (hxn : xs.length = n) (hn : sz * n < TWO_POW_63) (ks : Nat) (sp : Int) (pre : List Allocation) (k : Nat)
    (hk : pre.length = k) (hcl : ∀ x ∈ xs, RefCloneTo o prog gp fp vp ns.Node_clone pt sz 8 rp x)
    (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (idsx : List Nat)
    (hS : pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩) (hSl : S.length = sz * n) (hsp : sp = sa + sl.length)
    (hspa : sp % 8 = 0) (hsa' : LocalAddr sa 1 (sl.length + S.length + sr.length)) (hxs : Rep.seq sz rp pre xs idsx S)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (i3 kb i7 i10 i12 i13 i20 : Nat) (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 : Int)
    (hA : CloneAddrs (sz * n) a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab) (hA2 : CloneAddrs2 a7 a10 a12 a13 a20)
    (j : Nat) (hj : j < n) (m : Machine BasicMemory) (hm : CloneInv prog gp fp vp ns pt sz n ks sp rp xs pre k cf callers nb ub r raddr out i3 kb i7 i10 i12 i13 i20 a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 j m) :
    Reaches o (fun m' => CloneInv prog gp fp vp ns pt sz n ks sp rp xs pre k cf callers nb ub r raddr out i3 kb i7 i10 i12 i13 i20 a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 (j + 1) m')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, d, t, u, ids, rfl, hM, hL⟩ := hm
  obtain ⟨ha0, ha1, ha2, ha3, ha21, ha26, ha27, ha34, ha35, ha36, ha46, ha47, ha48, hab⟩ := id hA
  obtain ⟨ha7, ha10, ha12, ha13, ha20⟩ := id hA2
  obtain ⟨hpre, h0, h1, h2, h21, h26, h27, h34, h35, h36, h48, h3, hd, hdl, hi3, hkb, hkbl⟩ := hM
  obtain ⟨h46, h47, h7, hu0, hu1, h10, h12, ⟨w13, hw13, h13⟩, h20, ht, hs, hids, hnd, h7i, h10i, h12i, h13i, h20i, h20l, hnew⟩ := hL
  obtain ⟨x, hx⟩ : ∃ x, xs[j]? = some x := ⟨xs[j]'(by omega), List.getElem?_eq_getElem _⟩
  obtain ⟨idx, hidx, hrx⟩ := Rep.seq_get hxs hx
  have hidk : ∀ i ∈ idx, i < k := fun i hi => hk ▸ (Rep.seq_good hg).bound _ _ _ _ hxs i (hidx i hi)
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.cast_add, Nat.cast_one] at h20
  minirust_open hb hp
  obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hfc, hcc⟩ := hcl x (List.mem_of_getElem? hx)
  simp only [FnIn, FnAt, Map.get?] at hpc hfc
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have n1 : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have hcI : (sz : Int) * n = ((sz * n : Nat) : Int) := by push_cast; rfl
  have hcI' : (n : Int) * sz = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
  have hjI : (sz : Int) * j = ((sz * j : Nat) : Int) := by push_cast; rfl
  have hjI' : (j : Int) * sz = ((sz * j : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
  have hj1 : sz * j + sz ≤ sz * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hof : sz * (j + 1) = sz * j + sz := Nat.mul_succ ..
  have hoa : sz * j % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hksk : ks < k := by have := (List.getElem?_eq_some_iff.mp hS).1; omega
  have hSA : A[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ := (hpre ks hksk).trans hS
  obtain ⟨sx, hsx⟩ : ∃ sx, (S.drop (sz * j)).take sz = sx := ⟨_, rfl⟩
  have hsxl : sx.length = sz := by rw [← hsx, List.length_take, List.length_drop]; omega
  obtain ⟨_, _, _, _, habi0, _⟩ := hty _ _ _ _ hrx (hsx ▸ hsxl)
  have hSe : S = S.take (sz * j) ++ sx ++ S.drop (sz * j + sz) := by
    rw [← hsx, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hSA' : A[ks]? = some ⟨((sl ++ S.take (sz * j)) ++ sx ++ (S.drop (sz * j + sz) ++ sr)).toArray, sa, als, kks, true, ()⟩ := by
    rw [hSA]; conv_lhs => rw [hSe]
    simp only [List.append_assoc]
  clear hSe
  have hl1 : (sl ++ S.take (sz * j)).length = sl.length + sz * j := by rw [List.length_append, List.length_take]; omega
  have hl2 : (S.drop (sz * j + sz) ++ sr).length = sz * n - (sz * j + sz) + sr.length := by rw [List.length_append, List.length_drop]; omega
  have hQj : SliceRef sz 8 A (t' + 1) (some (ks, sp + (sz * j : Nat))) := by
    have := SliceRef.drop (sz := sz) (al := 8) (A := A) (n := n) (k := ks) (a := sp) hsa (j := j) (by omega)
      ⟨sa, als, kks, sl, S, sr, hSA, hSl, hsp, hspa, hsa', by omega⟩
    rwa [show n - j = t' + 1 by omega] at this
  have hrA : ∀ L : List Allocation, (∀ i < k, L[i]? = A[i]?) → rp L x idx sx := fun L h =>
    hg.local_ pre L x idx sx (fun i hi => (h i (hidk i hi)).trans (hpre i (hidk i hi))) (hsx ▸ hrx)
  have hend : sp + ((sz * n : Nat) : Int) = sp + ((sz * j : Nat) : Int) + sz * (t' + 1) := by
    have : sz * n = sz * j + sz * (t' + 1) := by rw [← Nat.mul_add]; congr 1; omega
    rw [this]; push_cast; omega
  obtain ⟨hsa1, hsa2, hsa3⟩ := hsa'
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l4, K4, K4'⟩ := h26.elim8
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, l6, K6, K6'⟩ := h34.elim16
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, l7, K7, K7'⟩ := h35.elim8
  obtain ⟨s0, l8, K8, K8'⟩ := h36.elim1
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h3 h7 h10
  replace hsp := hsp.symm
  minirust_facts
  simp only [soloMachine, cloneFrame] at ⊢
  minirust_steps_to [TakeEnumNext.Take_next]
  have hjb : (j : Int) < I64_MAX := by omega
  have htb : (t' : Int) < I64_MAX := by omega
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 =>
    takeEnumNext_some_summary o prog gp fp vp ns.TakeEnumNext pt sz h_TakeEnumNext p_TakeEnumNext hpt0 hsz hsa
      pre k r raddr x0 x1 acc cf callers nb ub c out i20 a20 .Stack ks (sp + (sz * j : Nat)) (sp + (sz * n : Nat)) j t' t' g1 g2 g3 g4 g5 g6 hend (Int.natCast_nonneg _) hjb (Int.natCast_nonneg _) htb
  minirust_call2 hC entering 2
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  have hadr : sa + (((sl ++ S.take (sz * j)).length : Nat) : Int) = sp + ((sz * j : Nat) : Int) := by rw [hl1]; push_cast; omega
  have hla : LocalAddr sa 1 ((sl ++ S.take (sz * j)).length + sx.length + (S.drop (sz * j + sz) ++ sr).length) := by
    rw [hl1, hl2, hsxl]; refine ⟨by omega, by omega, by omega⟩
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    hcc pre k r raddr x0 x1 acc cf callers nb ub c out ks sa als kks (sl ++ S.take (sz * j)) sx (S.drop (sz * j + sz) ++ sr) idx
  simp only [hadr] at hC
  minirust_call_h hC entering 2
  clear hC
  obtain ⟨ids', res, hge, hnd', hrl, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  have hbd := hg.bound _ _ _ _ hpost
  obtain ⟨v, hT⟩ := hty _ _ _ _ hpost hrl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hne : res ≠ [] := List.ne_nil_of_length_pos (by omega)
  subst hrl
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_assoc, List.cons_append] at ⊢
  minirust_store
  minirust_steps_to [MaybeUninitWrite.MaybeUninit_write]
  simp only [hjI'] at ⊢
  minirust_call2 (maybeUninitWrite_summary o prog gp fp vp ns.MaybeUninitWrite pt res.length h_MaybeUninitWrite p_MaybeUninitWrite hpt0 hsz hsz2 hsa v res rfl (res.length * j)) entering 3
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_block 9 0
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨_, _, _, d.take (res.length * j) ++ (res ++ d.drop (res.length * j + res.length)), t', j, ids ++ ids', rfl, ?_, ?_⟩
  · constructor
    case hpre => intro i hi; minirust_lookup; exact hpre i hi
    case hdl => simp; omega
    case hi3 => omega
    case hkb => omega
    case hkbl => simp; omega

    all_goals first
      | (unfold RetSlot; minirust_lookup; (try rfl); done)
      | (unfold RetSlot; minirust_lookup; assumption)
      | (minirust_lookup; (try rfl); done)
      | (minirust_lookup; assumption)

  · have e1 : sp + ((res.length * (j + 1) : Nat) : Int) = sp + ((res.length * j : Nat) : Int) + res.length := by rw [hof]; push_cast; omega
    have e2 : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by push_cast; rfl
    constructor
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
    case hs =>
      rw [take_write_succ rfl (by omega)]
      refine Rep.seq_take_succ hx ((Rep.seq_good hg).local_ _ _ _ _ _ ?_ hs) (hg.local_ _ _ _ _ _ ?_ hpost) rfl
      · intro i hi
        have := hids i hi
        minirust_lookup
      · intro i hi
        have h1 := hge i hi
        have h2 := hbd i hi
        simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at h1 h2
        minirust_lookup
        first | done | rfl | (congr 1; omega)
    case hids =>
      intro i hi
      simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]
      rcases List.mem_append.mp hi with hi | hi
      · have := hids i hi
        omega
      · have h1 := hge i hi
        have h2 := hbd i hi
        simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at h1 h2
        omega
    case hnd =>
      refine List.nodup_append.mpr ⟨hnd, hnd', fun a ha b hb' => ?_⟩
      have h1 := hge b hb'
      have h2 := hids a ha
      try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at h1
      omega
    case h20 => rw [e1, e2]; minirust_lookup; try rfl
    case hnew =>
      clone_new

    all_goals first
      | (unfold RetSlot; minirust_lookup; (try rfl); done)
      | (unfold RetSlot; minirust_lookup; assumption)
      | (minirust_lookup; (try rfl); done)
      | (minirust_lookup; assumption)

end MiniRust.Library
