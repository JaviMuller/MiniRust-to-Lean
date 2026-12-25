import MiniRustStd.Iter.CollectNext
import MiniRustStd.Iter.FromIterGrowStart
import MiniRustStd.Iter.FromIterGrowRest

/-!
# `iter.collect::<Vec<i64>>()` with growth

`collect` of an iterator given by what `next` and `size_hint` do (`GrowRow`), whatever lower bounds `size_hint` gives: the buffer grows when it is full.
`collectNext_summary` is the case where the first capacity suffices, with a shorter postcondition.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple
open scoped MiniRust.Rules.NewBuffer MiniRust.Rules.TypedBytesAt MiniRust.Library.Rules.Starts

/-- The exit's bytes, written differently. -/
private theorem CallExitH.of_bytes' {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {al : Nat}
    {b b' : Array (AbstractByte BasicProvenance)} {ids : List Nat} {post : List Allocation → Prop}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : CallExitH prog gp fp vp pre r raddr al b ids post cf callers nb out m) (e : b = b') :
    CallExitH prog gp fp vp pre r raddr al b' ids post cf callers nb out m := e ▸ h

/-- The empty `Vec` that `from_iter` returns for an iterator without elements. -/
theorem CollectPost.nil {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {g : Nat → Int}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out m) :
    CollectPost prog gp fp vp pre r raddr g 0 cf callers nb out m := by
  obtain ⟨junk, accs, chs, hj, rfl⟩ := h
  exact ⟨0, none, [], [], by simp, by simp, by simp [elemsI64], by simp, by simp, junk, accs, chs,
    fun j a h => .inl (hj a (List.mem_of_getElem? h)), ⟨⟨rfl, rfl⟩, by simp⟩, rfl⟩

/-- **`Vec::<i64>::from_iter(iter)`** (`SpecFromIterNested`) with growth, for an iterator of `j` elements `g 0`, …, `g (j - 1)`. -/
theorem fromIterGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : FromIterNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : FromIterNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (hnn : ns.ExtendNext.StepBy_next = ns.StepBy_next) (hns : ns.ExtendNext.StepBy_size_hint = ns.StepBy_size_hint)
    (pb : List Allocation) (g : Nat → Int) (j : Nat)
    (ib : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pb (mapV mf isz).ty vI ib)
    (hrow : GrowRow o prog gp fp vp ns.StepBy_next ns.StepBy_size_hint isz (mapV mf isz).ty g pb j 0 ib) (hN : 16 * j + 32 ≤ VEC_BYTES_MAX)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (hP : Starts pb pre)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24)
    (x0 x1 : Int) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 isz) (acc : List Access) (c : Nat) :
    Reaches o (CollectPost prog gp fp vp pre r raddr g j cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (FromIterNext.Vec_from_iter ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) 22 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have ht : ∀ {v : Val BasicMemory} {b : Bytes}, TypedAt pb (mapV mf isz).ty v b → TypedAt pre (mapV mf isz).ty v b := fun h => by
    have := h.append (pre.drop pb.length); rwa [hP.eq] at this
  cases j with
  | zero =>
    obtain ⟨ib', hnx⟩ := hrow
    exact (fromIterNext_zero_summary o prog gp fp vp ns isz mf hb hp his his2 his8 g pre ib ib' hib vI (ht hI) (hnx.starts hP)
      k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1).mono (fun _ h => .nil h) (fun _ _ h => h)
  | succ j =>
    obtain ⟨ib1, lo, hi, hnx, hg0, ⟨vI1, hI1⟩, hh, hlo, hrow⟩ := hrow
    refine Reaches.of_depth (d := callers.length + 2) (by simp only [soloMachine, callFrame1, minirust_depth]) ?_
    refine ReachesF.bind (ReachesF.floor (fromIterGrow_start o prog gp fp vp ns isz mf hb hp his his2 his8 pre k hk cf callers nb ub r raddr out
      pb hP ib ib1 hib vI (ht hI) (g 0) hg0 hnx vI1 (ht hI1) lo hi hh (j + 1) (by omega) (by omega) hslot hr x0 x1 h0 h1 acc c)
      (by simp only [soloMachine, callFrame1, minirust_depth]; omega)) ?_
    rintro m1 ⟨cap, hc4, hcM, hm1⟩
    have hd : callers.length + 2 ≤ Entry.depth m1 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := hm1
      simp only [soloMachine, minirust_depth]; omega
    refine ReachesF.floor ?_ hd
    rw [Nat.add_comm j 1]
    exact fromIterGrow_rest o prog gp fp vp ns isz mf hb hp his his2 his8 pre k hk cf callers nb ub r raddr out hslot hr
      pb hP (mapV mf isz).ty g j hg0 ib1 (hnx.1.trans hib) vI1 hI1 (by rw [hnn, hns]; exact hrow) (by omega) cap hc4 hcM m1 hm1

/-- **`iter.collect::<Vec<i64>>()`** with growth, for an iterator of `j` elements `g 0`, …, `g (j - 1)`. -/
theorem collectGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CollectNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : CollectNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : CollectNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (hnn : ns.FromIterNext.ExtendNext.StepBy_next = ns.FromIterNext.StepBy_next)
    (hns : ns.FromIterNext.ExtendNext.StepBy_size_hint = ns.FromIterNext.StepBy_size_hint)
    (pre : List Allocation) (g : Nat → Int) (j : Nat)
    (ib : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (hrow : GrowRow o prog gp fp vp ns.FromIterNext.StepBy_next ns.FromIterNext.StepBy_size_hint isz (mapV mf isz).ty g pre j 0 ib) (hN : 16 * j + 32 ≤ VEC_BYTES_MAX) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 isz →
      Reaches o (CollectPost prog gp fp vp pre r raddr g j cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CollectNext.StepBy_collect ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hI0 := hI
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ a0 a1 a2 a3 a4 a5 =>
    fromIterGrow_summary o prog gp fp vp ns.FromIterNext isz mf h_FromIterNext p_FromIterNext his his2 his8 hnn hns pre g j ib hib vI hI0 hrow hN
      p₁ k₁ a0 a1 cf₁ cs₁ nb₁ ub₁ r₁ s₁ o₁ a2 a3 y0 y1 a4 a5 acc₁ c₁
  have hSt := Starts.refl pre
  clear hrow hI0
  try dsimp only [mapV] at hdec henc hchk habi hret
  subst hib
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [FromIterNext.Vec_from_iter]
  minirust_call_h hC entering 2
  clear hC
  obtain ⟨cap, p, d, ids, hc1, hc2, hd, hge, hp2, junk, accs, chs, hcj, ⟨hBf, hdead⟩, rfl⟩ := hexit
  simp only [List.length_append, List.length_cons, List.length_nil] at hge
  have hp3 := fun kb ab (h : p = some (kb, ab)) => hge kb (hp2 kb ab h).1
  rcases p with _ | ⟨kb, ab⟩ <;>
  · (try obtain ⟨-, hab0, hab1, hab2⟩ := hp2 _ _ rfl)
    (try have hkb := hp3 _ _ rfl)
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    (try minirust_store)
    minirust_run 48
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨cap, _, d, ids, hc1, hc2, hd, fun i hi => by have := hge i hi; omega, hp2, ?_⟩
    refine CallExitH.of_bytes' ⟨_, _, _, ?_, ⟨hBf.frame ?_, ?_⟩, rfl⟩ ?_
    · (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢)
      minirust_call_junk hcj
    · intro k a h
      have h1 := hp3 k a h
      cases h <;>
      minirust_lookup
      first | done | rfl | (congr 1; omega)
    · intro i hi hne
      have h1 := hge i hi
      obtain ⟨b, hb1, hb2⟩ := hdead i hi hne
      refine ⟨b, ?_, hb2⟩
      rw [← hb1]
      minirust_lookup
      first | done | rfl | (congr 1; omega)
    · (try simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append])
      minirust_bytes_eq

end MiniRust.Library.ExtendGrow
