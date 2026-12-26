import MiniRustStd.Iter.CollectNext
import MiniRustStd.Iter.RevStepNext
import MiniRustStd.Iter.RevStepSizeHint
/-!
# `(lo..=hi).rev().step_by(k).collect::<Vec<i64>>()`

From the row of `next` (`revRest`) and `size_hint`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_simps] toNat_behind_field_field

/-- The elements of `(lo..=hi).rev().step_by(d + 1)`. -/
def revElem (hi : Int) (d : Nat) (i : Nat) : Int := hi - i * (d + 1)

/-- **`(lo..=hi).rev().step_by(d + 1).collect::<Vec<i64>>()`**, `lo ≤ hi`: a `Vec` with the `1 + m` elements `hi`, `hi - (d + 1)`, … down to `lo`, of
capacity `cap = max(4, m + 1)`. -/
theorem collectRevStep_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : CollectNext.Names) (nsN : RevStepNext.Names) (nsH : RevStepSizeHint.Names)
    (hbC : CollectNext.Body prog nsC 40 revF .Signed 8 (.Int ⟨.Signed, 8⟩) VEC_WORDS_MAX) (hpC : CollectNext.Ptrs fp nsC)
    (hbN : RevStepNext.Body prog nsN) (hpN : RevStepNext.Ptrs fp nsN) (hbH : RevStepSizeHint.Body prog nsH) (hpH : RevStepSizeHint.Ptrs fp nsH)
    (hn1 : nsN.StepBy_next = nsC.FromIterNext.StepBy_next) (hn2 : nsN.StepBy_next = nsC.FromIterNext.ExtendNext.StepBy_next)
    (hn3 : nsH.StepBy_size_hint = nsC.FromIterNext.StepBy_size_hint)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (d : Nat) (hd : d + 1 < U64_MOD) (pre : List Allocation)
    (hle : lo ≤ hi) (m cap : Nat) (hm : m = (hi - lo).toNat / (d + 1)) (hcap : cap = max 4 (m + 1)) (hc2 : 8 * cap ≤ VEC_BYTES_MAX) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 40 →
      Reaches o (fun mc => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 8 * cap < U64_MOD ∧ Fresh pre an (8 * cap)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr cap (vecPtr 8 (some (kn, an))) (1 + m : Nat)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(elemsI64 (revElem hi d) 0 (1 + m) ++ List.replicate (8 * (cap - (1 + m))) (AbstractByte.Uninit (Provenance := BasicProvenance))).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out mc)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(revBytes lo hi false d true).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CollectNext.StepBy_collect nsC 40 revF .Signed 8 (.Int ⟨.Signed, 8⟩) VEC_WORDS_MAX) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hb1 := I64.bounds hlo
  have hb2 := I64.bounds hhi
  obtain ⟨w, hw⟩ : ∃ w : Nat, (w : Int) = hi - lo := ⟨(hi - lo).toNat, by omega⟩
  have hwn : (hi - lo).toNat = w := by omega
  rw [hwn] at hm
  have hy0 : revElem hi d 0 = hi := by simp [revElem]
  have hy : ∀ i, revElem hi d (i + 1) = revElem hi d i - (d + 1) := fun i => by
    simp only [revElem]; push_cast; rw [Int.add_mul, Int.one_mul]; omega
  have hin : ∀ i, i < m + 1 → lo ≤ revElem hi d i := fun i hi' => by
    have h1 : i * (d + 1) ≤ m * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : m * (d + 1) ≤ w := by rw [hm]; exact Nat.div_mul_le_self _ _
    have h3 : ((i * (d + 1) : Nat) : Int) = i * (d + 1) := by push_cast; rfl
    simp only [revElem]; omega
  have hout : revElem hi d (m + 1) < lo := by
    have h2 : w < (d + 1) * (m + 1) := by rw [hm]; exact Nat.lt_mul_div_succ _ (by omega)
    have h3 : (((d + 1) * (m + 1) : Nat) : Int) = ((m + 1 : Nat) : Int) * (d + 1) := by push_cast; exact Int.mul_comm _ _
    simp only [revElem]; omega
  have hr := revRest o prog gp fp vp nsN hbN hpN lo hi hlo hhi d hd (revElem hi d) (m + 1) hy hy0 hin hout pre m 1 (by omega) (by omega)
  simp only [Nat.sub_self, hy0] at hr
  obtain ⟨v0, hv0⟩ := revTyped (pre := pre) hlo hhi (show d < U64_MOD by omega) false true
  have hsz : ∀ h x, (revBytes lo h x d false).length = 40 := fun h x => by simp [revBytes, i64Bytes, i64LE, u64Bytes]
  have hsz1 : (revBytes lo hi false d true).length = 40 := by simp [revBytes, i64Bytes, i64LE, u64Bytes]
  rcases Int.lt_or_eq_of_le hle with h4 | h4
  · obtain ⟨v1, hv1⟩ := revTyped (pre := pre) (hi := hi - 1) hlo (by simp only [I64_iff]; omega) (show d < U64_MOD by omega) false false
    exact collectNext_summary o prog gp fp vp nsC 40 revF hbC hpC (by omega) (by omega) (by omega) (revElem hi d) pre _ _ hsz1 v0 hv0
      (hn1 ▸ hy0.symm ▸ revNext_first o prog gp fp vp nsN hbN hpN lo hi hlo hhi d hd h4 pre) (hy0.symm ▸ hhi) v1 hv1 m m cap hcap (by omega) hc2
      (hn3 ▸ revSizeHint o prog gp fp vp nsH hbH hpH lo (hi - 1) hlo (by simp only [I64_iff]; omega) false d hd (by omega) m
        (by rw [ite_eq_right (by simp; omega), show (hi - 1 - lo + 1).toNat = w by omega]; exact hm) pre)
      (hn2 ▸ hr.1 _ rfl (by omega))
  · obtain ⟨v1, hv1⟩ := revTyped (pre := pre) hlo hlo (show d < U64_MOD by omega) true false
    obtain rfl : m = 0 := by rw [hm, show w = 0 by omega]; exact Nat.zero_div _
    exact collectNext_summary o prog gp fp vp nsC 40 revF hbC hpC (by omega) (by omega) (by omega) (revElem hi d) pre _ _ hsz1 v0 hv0
      (hn1 ▸ hy0.symm ▸ revNext_first_last o prog gp fp vp nsN hbN hpN lo hi hlo hhi d hd h4 pre) (hy0.symm ▸ hhi) v1 hv1 0 0 cap hcap (by omega) hc2
      (hn3 ▸ revSizeHint o prog gp fp vp nsH hbH hpH lo lo hlo hlo true d hd (by omega) 0 (by simp) pre)
      (hn2 ▸ hr.2 h4.symm)

/-- `collectRevStep_summary` of an empty range: the empty `Vec`, without a buffer. -/
theorem collectRevStep_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : CollectNext.Names) (nsN : RevStepNext.Names) (nsH : RevStepSizeHint.Names)
    (hbC : CollectNext.Body prog nsC 40 revF .Signed 8 (.Int ⟨.Signed, 8⟩) VEC_WORDS_MAX) (hpC : CollectNext.Ptrs fp nsC)
    (hbN : RevStepNext.Body prog nsN) (hpN : RevStepNext.Ptrs fp nsN) (_hbH : RevStepSizeHint.Body prog nsH) (_hpH : RevStepSizeHint.Ptrs fp nsH)
    (hn1 : nsN.StepBy_next = nsC.FromIterNext.StepBy_next) (_hn2 : nsN.StepBy_next = nsC.FromIterNext.ExtendNext.StepBy_next)
    (_hn3 : nsH.StepBy_size_hint = nsC.FromIterNext.StepBy_size_hint)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (d : Nat) (hd : d + 1 < U64_MOD) (pre : List Allocation)
    (hle : hi < lo) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 40 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(revBytes lo hi false d true).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CollectNext.StepBy_collect nsC 40 revF .Signed 8 (.Int ⟨.Signed, 8⟩) VEC_WORDS_MAX) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨v0, hv0⟩ := revTyped (pre := pre) hlo hhi (show d < U64_MOD by omega) false true
  exact collectNext_zero_summary o prog gp fp vp nsC 40 revF hbC hpC (by omega) (by omega) (by omega) (fun _ => 0) pre _ _
    (by simp [revBytes, i64Bytes, i64LE, u64Bytes]) v0 hv0
    (hn1 ▸ revNext_empty o prog gp fp vp nsN hbN hpN lo hi hlo hhi d hd true hle pre)

end MiniRust.Library
