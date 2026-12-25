import MiniRustLean.Library.Vec.ConvertToVecDInv

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory: the exit

From the end of the loop to the return: `set_len` and the result.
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

theorem convertToVecD_finish {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (xs : List α) (n : Nat) (hn0 : 0 < n) (hxn : xs.length = n) (hn : sz * n < TWO_POW_63) (ks : Nat) (sp : Int)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (hslot : RetSlot pre r raddr 24 8) (hra : LocalAddr raddr 8 24)
    (hQ : SliceRef sz 8 pre n (some (ks, sp)))
    (i3 kb i7 i10 i12 i13 i20 : Nat) (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 : Int)
    (hA : CloneAddrs (sz * n) a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab) (hA2 : CloneAddrs2 a7 a10 a12 a13 a20)
    (m : Machine BasicMemory) (hm : CloneInv prog gp fp vp ns pt sz n ks sp rp xs pre k cf callers nb ub r raddr out i3 kb i7 i10 i12 i13 i20 a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 n m) :
    Reaches o (fun m => ∃ (ids' : List Nat) (res : Bytes), (∀ i ∈ ids', k ≤ i) ∧ ids'.Nodup ∧ res.length = 24 ∧
        CallExitH prog gp fp vp pre r raddr 8 res.toArray ids' (fun A => Rep.vec sz 8 rp A xs ids' res) cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, d, t, u, ids, rfl, hM, hL⟩ := hm
  obtain ⟨ha0, ha1, ha2, ha3, ha21, ha26, ha27, ha34, ha35, ha36, ha46, ha47, ha48, hab⟩ := id hA
  obtain ⟨ha7, ha10, ha12, ha13, ha20⟩ := id hA2
  obtain ⟨hpre, h0, h1, h2, h21, h26, h27, h34, h35, h36, h48, h3, hd, hdl, hi3, hkb, hkbl⟩ := hM
  obtain ⟨h46, h47, h7, hu0, hu1, h10, h12, ⟨w13, hw13, h13⟩, h20, ht, hs, hids, hnd, h7i, h10i, h12i, h13i, h20i, h20l, hnew⟩ := hL
  obtain rfl : t = 0 := by omega
  minirust_open hb hp
  have hcI : (sz : Int) * n = ((sz * n : Nat) : Int) := by push_cast; rfl
  have hcI' : (n : Int) * sz = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
  have hQA : SliceRef sz 8 A n (some (ks, sp)) := hQ.frame fun i a h => by
    obtain ⟨_, _, _, _, _, _, h', _⟩ := hQ
    cases h; exact hpre _ (by have := (List.getElem?_eq_some_iff.mp h').1; omega)
  obtain ⟨sa, als, kks, sl, S, sr, hSA, hSl, hsp, hspa, ⟨hs1, hs2, hs3⟩, -⟩ := id hQA
  have hspb : 0 < sp ∧ sp + ((sz * n : Nat) : Int) < U64_MOD := by
    rw [← hSl]; constructor <;> omega
  obtain ⟨hsp0, hsp1⟩ := hspb
  have n1 : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have hksk : ks < k := by
    obtain ⟨_, _, _, _, _, _, h', _⟩ := id hQ
    have := (List.getElem?_eq_some_iff.mp h').1; omega
  have hrl : r < k := by
    obtain ⟨_, _, h, _⟩ := hslot.elim_bytes
    exact hk ▸ h
  have hslotA : RetSlot A r raddr 24 8 := by unfold RetSlot; rw [hpre r hrl]; exact hslot
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rl, hR, hR'⟩ := hslotA.elim24
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, l0, K0, K0'⟩ := h0.elim24
  have rk : r ≠ k := by omega
  have rka : r ≠ kb := by omega
  have rk3 : r ≠ i3 := by omega
  have rk7 : r ≠ i7 := by omega
  have rk10 : r ≠ i10 := by omega
  have rk12 : r ≠ i12 := by omega
  have rk13 : r ≠ i13 := by omega
  have rk20 : r ≠ i20 := by omega
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l4, K4, K4'⟩ := h26.elim8
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, l6, K6, K6'⟩ := h34.elim16
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, l7, K7, K7'⟩ := h35.elim8
  obtain ⟨s0, l8, K8, K8'⟩ := h36.elim1
  have h3s : Unit → _ := fun _ => h3
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h3 h7 h10
  have hva : 0 < vecAddr 8 (some (kb, ab)) := hab.2.1
  replace hsp := hsp.symm
  minirust_facts
  simp only [soloMachine, cloneFrame] at ⊢
  minirust_steps_to [TakeEnumNext.Take_next]
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    takeEnumNext_none_summary o prog gp fp vp ns.TakeEnumNext pt sz h_TakeEnumNext p_TakeEnumNext hpt hsz hsa
      pre k r raddr x0 x1 acc cf callers nb ub c out i20 a20 .Stack
      (ptrBytes ks (sp + (sz * n : Nat)) ++ ptrBytes ks (sp + (sz * n : Nat)) ++ (u64Bytes n).toList)
  minirust_call2 hC entering 2
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SetLen.Vec_set_len]
  all_goals try exact fun h => h hw13.symm
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ a1 a2 a3' a4 a5 a6 a7 a8 a9 =>
    vecSetLen_local_summary o prog gp fp vp ns.SetLen sz h_SetLen p_SetLen 8 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ i3 a3 .Stack
      (some (kb, ab)) n 0 n a1 a2 a3' a4 a5 a6 a7 a8 a9 (by omega) (by omega)
  minirust_call_vec hC entering 3
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  all_goals try exact fun h => h hw13.symm
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kb :: ids, vecHdr n (ptrBytes kb ab) n, ?_, ?_, by rfl, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := hids i hi; omega
  · exact List.nodup_cons.mpr ⟨fun h => by have := hids _ h; omega, hnd⟩
  refine CallExitH.of_memory hk ?_ ?_ ?_ hrl ?_ ?_
  · simp; omega
  · intro i hi hir
    minirust_lookup
    exact hpre i hi
  · minirust_lookup; try rfl
  · clone_new
  · refine .inr ⟨n, kb, ab, d, ids, hn0, by omega, by omega, rfl, by rw [hxn], ?_, hab.1, hab.2.1, by have := hab.2.2; omega, hdl, ?_⟩
    · minirust_lookup; assumption
    · rw [hxn]
      rw [List.take_of_length_le (by omega)] at hs
      refine (Rep.seq_good hg).local_ _ _ _ _ _ ?_ hs
      intro i hi
      have := hids i hi
      minirust_lookup

end MiniRust.Library
