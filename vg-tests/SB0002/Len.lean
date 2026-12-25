import MiniRustTools.Types.BoxSide
import SB0002.Base

/-! SB-0002: `Rope::str_len`. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`Rope::str_len`** of the rope in the allocation `kx`. -/
theorem len_summary (ns : Len.Names) (nI : OptBoxIsNone.Names) (hb : Len.Body prog ns) (hp : Len.Ptrs fp ns)
    (bI : OptBoxIsNone.Body prog nI 48) (pI : OptBoxIsNone.Ptrs fp nI) (eI : nI.Option_is_none = ns.Option_is_none) :
    ∀ (t : T), Ok t → ∀ (pre : List Allocation) (b : Bytes) (ids : List Nat), ropeR t pre ids b → ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨b.toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 48 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (t.len : Int)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Len.Rope_str_len ns) 15 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have fI := bI.Option_is_none; have qI := pI.Option_is_none; rw [eI] at fI qI
  minirust_open hb hp
  intro t
  induction t with
  | nil => intro _ pre b ids hT; exact hT.elim
  | node l r' v w _ ihr =>
    intro hO pre b ids hT k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr h0 h1 hX hax hrk
    subst hk
    obtain ⟨cap, pv, pl, pr, il, ir, iv, rfl, ⟨c0, c1, a0, a1, n0, n1⟩, tl, tr, el, er, -, -, hTr, -⟩ := rope_bytes hT
    have hw : (w : Int) < OBJECT_BYTES_SUP := by have := hO.weight; have := hO.2; omega
    have hw0 : (0 : Int) ≤ w := by omega
    have hlr : ((r'.len : Nat) : Int) < OBJECT_BYTES_SUP := by have := hO.right.2; rw [hO.right.1.len]; omega
    have hlr0 : (0 : Int) ≤ (r'.len : Nat) := by omega
    have ihr := ihr hO.right
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
    have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optBoxIsNone_summary o prog gp fp vp nI 48 bI pI (by decide) pl pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 kd
        (vecHdr cap (vecPtr 1 pv) v.length) (optPtrBytes pr ++ (u64Bytes w).toList)
    have sR := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optBoxIsNone_summary o prog gp fp vp nI 48 bI pI (by decide) pr pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 kd
        (vecHdr cap (vecPtr 1 pv) v.length ++ optPtrBytes pl) ((u64Bytes w).toList)
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
    simp only [nodeB, vecHdr, hpv, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      optPtrBytes_length, Nat.reduceAdd, Nat.cast_ofNat] at hX sL sR
    rcases pl with _ | ⟨kl, al⟩ <;> rcases pr with _ | ⟨kr, ar⟩
    -- a leaf: the weight
    · have e : (T.node l r' v w).len = w := by simp only [Option.isNone_none] at el er; simp [T.len, ← el, ← er]
      rw [e]
      clear e
      generalize (w : Int) = W at *
      generalize ((r'.len : Nat) : Int) = R at *
      simp only [callFrame1, soloMachine, optPtrBytes_none, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hX sL sR
      minirust_facts
      simp only [callFrame1, soloMachine, optPtrBytes_none, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
      minirust_call_at [OptBoxIsNone.Option_is_none] sL entering 2
      minirust_call_at [OptBoxIsNone.Option_is_none] sR entering 2
      minirust_run 60
      minirust_return_any
    · obtain ⟨b', ids', g1, -, g2⟩ := optR_some hTr tr.1
      have gb := tr.1
      have hbl := ropeR_length g2
      have hbi : (48 : Int) ≤ ((b'.length : Nat) : Int) := by omega
      have e : ((T.node l r' v w).len : Int) = w + r'.len := by simp only [Option.isNone_none, Option.isNone_some] at el er; simp [T.len, ← el, ← er]
      rw [e]
      clear e
      generalize (w : Int) = W at *
      generalize ((r'.len : Nat) : Int) = R at *
      simp only [callFrame1, soloMachine, optPtrBytes_none, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hX sL sR
      minirust_facts
      simp only [callFrame1, soloMachine, optPtrBytes_none, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
      minirust_call_at [OptBoxIsNone.Option_is_none] sL entering 2
      minirust_call_at [OptBoxIsNone.Option_is_none] sR entering 2
      minirust_call_rec [Len.Rope_str_len] (fun k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' => ihr _ _ _ (ropeR_append g2 _) k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kr ar .Heap) entering 2
      simp only [u64Bytes] at ⊢
      minirust_run 60
      minirust_return_any
    · have e : ((T.node l r' v w).len : Int) = w := by
        simp only [Option.isNone_none, Option.isNone_some] at el er
        have := T.isNil_iff.mp er.symm; subst this
        simp [T.len, ← el]
      rw [e]
      clear e
      generalize (w : Int) = W at *
      generalize ((r'.len : Nat) : Int) = R at *
      simp only [callFrame1, soloMachine, optPtrBytes_none, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hX sL sR
      minirust_facts
      simp only [callFrame1, soloMachine, optPtrBytes_none, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
      minirust_call_at [OptBoxIsNone.Option_is_none] sL entering 2
      minirust_run 100
      minirust_return_any
    · obtain ⟨b', ids', g1, -, g2⟩ := optR_some hTr tr.1
      have gb := tr.1
      have hbl := ropeR_length g2
      have hbi : (48 : Int) ≤ ((b'.length : Nat) : Int) := by omega
      have e : ((T.node l r' v w).len : Int) = w + r'.len := by simp only [Option.isNone_some] at el er; simp [T.len, ← el, ← er]
      rw [e]
      clear e
      generalize (w : Int) = W at *
      generalize ((r'.len : Nat) : Int) = R at *
      simp only [callFrame1, soloMachine, optPtrBytes_none, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hX sL sR
      minirust_facts
      simp only [callFrame1, soloMachine, optPtrBytes_none, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
      minirust_call_at [OptBoxIsNone.Option_is_none] sL entering 2
      minirust_call_rec [Len.Rope_str_len] (fun k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' => ihr _ _ _ (ropeR_append g2 _) k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kr ar .Heap) entering 2
      simp only [u64Bytes] at ⊢
      minirust_run 60
      minirust_return_any

end MiniRust.VGTest.SB0002
