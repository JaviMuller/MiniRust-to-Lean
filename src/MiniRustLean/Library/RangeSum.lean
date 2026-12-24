import MiniRustLean.Library.SumCall
import MiniRustLean.Library.RangeFoldVal
import MiniRustLean.Library.CollectRange
import MiniRustLean.Library.RangeNextInt
import MiniRustLean.Library.RangeNext
/-!
# `(s..e).sum()`

For `u64`; `RangeNextIs` of the `next` of ranges.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`<Range<u64> as Iterator>::sum`** (and `Range<usize>`'s): what `fold` returns from `0`. -/
theorem rangeSum (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeSum.Names) (hb : RangeSum.Body prog ns) (hp : RangeSum.Ptrs fp ns)
    (ib res : Bytes) (hi : ib.length = 16) (pre post : List Allocation) (vi : Val BasicMemory) (hI : TypedAt pre rangeV.ty vi ib)
    (h : Fn3To o prog gp fp vp ns.Range_fold rangeV ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ ⟨.Tuple [] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ ib zero8 [] pre res post) (hrl : res.length = 8) (vr : Val BasicMemory)
    (hr : TypedAt post (.Int ⟨.Unsigned, 8⟩) vr res) :
    Fn1To o prog gp fp vp ns.Range_sum rangeV ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ ib pre res post := by
  have hl := h.1
  minirust_open hb hp
  refine ⟨hl, ⟨_, by constructor <;> assumption⟩, RangeSum.Range_sum ns, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1
  replace hslot := hslot.swap (P' := post) hl hrl0
  replace hI := hI.append L
  replace hr := hr.append L
  replace h := h.append L
  replace hl : (post ++ L).length = (pre ++ L).length := by simp [hl]
  clear hrl0
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := Bytes.eight hrl
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, rfl⟩ := Bytes.sixteen hi
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  obtain ⟨hdec', henc', hchk', habi', hret'⟩ := hr
  dsimp only [Run3, rangeV, mapV, zero8] at *
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.fn3]
  minirust_call2 H entering 4
  simp only [callFrame3, soloMachine, ← hl] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

/-- `<Range<u64> as Iterator>::next` is a `RangeNextIs`. -/
theorem rangeNextU64_is (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextU64.Names) (hb : RangeNextU64.Body prog ns) (hp : RangeNextU64.Ptrs fp ns) : RangeNextIs o prog gp fp vp ns.range_next := by
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, RangeNextU64.range_next ns, _, _, _, rfl, by assumption, fun s e he hse => ?_, fun s e hs hse => ?_⟩
  · intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr h0 h1 hX hax hne
    exact rangeNextU64_some o prog gp fp vp ns hb0 hp0 pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hne (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr h0 h1 hX hax hne
    rw [List.set_eq_self_of_getElem? hX]
    exact rangeNextU64_none o prog gp fp vp ns hb0 hp0 pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd s e hk hslot hr h0 h1 hX hax hne (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `<Range<usize> as Iterator>::next` is a `RangeNextIs`. -/
theorem rangeNext_is (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNext.Names) (hb : RangeNext.Body prog ns) (hp : RangeNext.Ptrs fp ns) : RangeNextIs o prog gp fp vp ns.range_next := by
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, RangeNext.range_next ns, _, _, _, rfl, by assumption, fun s e he hse => ?_, fun s e hs hse => ?_⟩
  · intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr h0 h1 hX hax hne
    exact rangeNext_some o prog gp fp vp ns hb0 hp0 s e (by omega) (by omega) (by omega) pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr.1 hr.2.1 hr.2.2 h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2 hX hax.1 hax.2.1 hax.2.2 hne
  · intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr h0 h1 hX hax hne
    rw [List.set_eq_self_of_getElem? hX]
    exact rangeNext_none o prog gp fp vp ns hb0 hp0 s e (by omega) (by omega) (by omega) pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr.1 hr.2.1 hr.2.2 h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2 hX hax.1 hax.2.1 hax.2.2 hne

/-- The runs behind `Fn1To` for a function that is known. -/
theorem Fn1To.run {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {T1 R : VTy} {b1 : Bytes} {pre : List Allocation} {res : Bytes} {post : List Allocation}
    (h : Fn1To o prog gp fp vp n T1 R b1 pre res post) {f : Function} (hf : FnIn prog n f) {st : Nat} (hst : f.start = ⟨st⟩) :
    Run1 o prog gp fp vp (Behind pre) f st T1 R b1 pre res post := by
  obtain ⟨-, -, f', ls, bl, st', hf1, hf2, H⟩ := h
  have he : f' = f := Option.some.inj (Eq.trans (Eq.symm hf2) hf)
  rw [he] at H hf1
  have hs : st' = st := by
    have h1 : f.start = ⟨st'⟩ := by rw [hf1]; rfl
    rw [hst] at h1
    injection h1 with h1
    exact h1.symm
  rw [hs] at H
  exact H

/-- **`(s..e).sum()`** for `u64` and `usize`: `s + … + (e - 1)`, if that is below `2 ^ 64`. `next` is the range's (`rangeNextU64_is`, `rangeNext_is`). -/
theorem rangeSum_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsR : RangeSum.Names) (nsF : RangeFold.Names) (nsC : SumCall.Names)
    (hbR : RangeSum.Body prog nsR) (hpR : RangeSum.Ptrs fp nsR) (hbF : RangeFold.Body prog nsF 0 1 []) (hpF : RangeFold.Ptrs fp nsF)
    (hbC : SumCall.Body prog nsC .Unsigned) (hpC : SumCall.Ptrs fp nsC)
    (hn1 : nsR.Range_fold = nsF.Range_fold) (hn2 : nsF.sum__closure_0_ = nsC.sum__closure_0_) (hnx : RangeNextIs o prog gp fp vp nsF.range_next)
    (pre : List Allocation) (s e : Nat) (hs : s < 18446744073709551616) (he : e < 18446744073709551616)
    (hsum : sumFrom (fun t => (t : Int)) s (e - s) < 18446744073709551616) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (sumFrom (fun t => (t : Int)) s (e - s))) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes s ++ u64Bytes e, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeSum.Range_sum nsR) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have h0 := sumFrom_nonneg (g := fun t => (t : Int)) (fun t => Int.natCast_nonneg t) (e - s) s
  have hrow := sumRow o prog gp fp vp nsC hbC hpC [] (e - s) s 0 (Int.le_refl _) (by omega)
  rw [Int.zero_add, ← hn2] at hrow
  have hz : TypedAt [] (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have hf := rangeFoldVal o prog gp fp vp nsF 0 1 [] hbF hpF (by simp [ElemAlign]) rfl (by omega) hnx s e hs he (u64Bytes 0).toList [] _ [] [] [] rfl rfl _ _
    (TypedAt.int [] (Entry.encodeInt_u64 (by omega) (by omega)) (by decide)) hz hrow
  have H := Fn1To.run (rangeSum o prog gp fp vp nsR hbR hpR ((u64Bytes s).toList ++ (u64Bytes e).toList) _ rfl [] [] _ (TypedAt.range hs he)
    (hn1 ▸ hf) rfl _ (TypedAt.int [] (Entry.encodeInt_u64 h0 hsum) (by decide))) (show FnIn prog nsR.Range_sum (RangeSum.Range_sum nsR) from hbR.1) (st := 3) rfl
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hx0 hx1
  exact H pre k r raddr x0 x1 acc cf callers nb ub c out hk (Nat.zero_le _) hslot hr hx0 hx1

end MiniRust.Library
