import MiniRustStd.Iter.ExtendGrowNext
import MiniRustStd.Iter.ExtendGrowReserve
import MiniRustStd.Iter.ExtendGrowWrite
import MiniRustStd.Iter.ExtendGrowEnter
import MiniRustStd.Vec.ConvertToVecDInv
/-!
# `Vec::<T>::extend_desugared(iter)` with growth

The loop, by induction on the elements left, and the summary: for any iterator given by what `next` and `size_hint` do (`GrowRow`).
`T` is `i64` or `u64` (`usize`): its sign is the parameter `sg`.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem extendGrow_loop {sg : Signedness} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf sg 8 VEC_WORDS_MAX (.Int ⟨sg, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (pb : List Allocation) (t : Ty) (g : Nat → Int)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 : Nat)
    (hP : Starts pb pre) (hbv : pb.length ≤ kv) (hbb : pb.length ≤ kb0) (hvk : kv < k) (hvb : kv ≠ kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (hA : ExtAddrs isz a0 a1 a2 a3 a6 a32 a34 a35)
    (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (hrv : r ≠ kv) (hrb : r ≠ kb0) (N : Nat) (hN : 16 * N + 32 ≤ VEC_BYTES_MAX) :
    ∀ (j i : Nat) (ib : Bytes) (_ : ib.length = isz) (_ : GrowRow sg o prog gp fp vp ns.StepBy_next ns.StepBy_size_hint isz t g pb j i ib)
      (cap len : Nat) (_ : len ≤ cap) (_ : 0 < cap) (_ : cap ≤ 2 * N + 4) (_ : len + j ≤ N) (D : Bytes) (m : Machine BasicMemory)
      (_ : ExtHead sg prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap len D m),
      ReachesF o (callers.length + 2) (ExtExit prog gp fp vp pre k kv kb0 av kd cf callers nb out (len + j) N (D ++ elemsI64 g i j)) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  have hdh : ∀ ib cap len D m, ExtHead sg prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap len D m → callers.length + 2 ≤ Entry.depth m := by
    rintro ib cap len D m ⟨_, _, _, _, _, _, _, rfl, _⟩
    simp only [soloMachine, minirust_depth]; omega
  have hdm : ∀ ib cap len D v m, ExtMid sg prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap len D v m → callers.length + 2 ≤ Entry.depth m := by
    rintro ib cap len D v m ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩
    simp only [soloMachine, minirust_depth]; omega
  intro j
  induction j with
  | zero =>
    intro i ib hib hrow cap len hlc hc0 hcM hlN D m hm
    obtain ⟨ib', hnx⟩ := hrow
    have e : D ++ elemsI64 g i 0 = D := by simp [elemsI64]
    rw [e]
    exact ReachesF.floor (extendGrow_none o prog gp fp vp ns isz mf hb hp his his2 his8 pb pre k hk kv kb0 hP hbv hbb hvk hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
      hslot hr hrv hrb ib hib ib' hnx cap len N hlc hcM D m hm) (hdh _ _ _ _ _ hm)
  | succ j ih =>
    intro i ib hib hrow cap len hlc hc0 hcM hlN D m hm
    obtain ⟨ib1, lo, hi, hnx, hgi, -, hh, hlo, hrow⟩ := hrow
    have hib1 : ib1.length = isz := hnx.1.trans hib
    have hstep : Reaches o (fun m => ∃ cap', cap' ≤ 2 * N + 4 ∧ ExtMid sg prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib1 cap' len D (g i) m) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
      by_cases h : len < cap
      · exact (extendGrow_next o prog gp fp vp ns isz mf hb hp his his2 his8 pb pre k hk kv kb0 hP hbv hbb hvk hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
          ib hib ib1 (g i) hgi hnx cap len h (by omega) D m hm).mono (fun _ h => ⟨cap, hcM, h⟩) (fun _ _ h => h)
      · exact extendGrow_next_grow o prog gp fp vp ns isz mf hb hp his his2 his8 pb pre k hk kv kb0 hP hbv hbb hvk hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
          ib hib ib1 (g i) hgi hnx lo hi j hlo hh cap len N (by omega) (by omega) hN hc0 D m hm
    refine ReachesF.bind (ReachesF.floor hstep (hdh _ _ _ _ _ hm)) ?_
    rintro m1 ⟨cap', hc', hm1⟩
    have hlc' : len < cap' := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hm1; exact h
    refine ReachesF.bind (ReachesF.floor (extendGrow_write o prog gp fp vp ns isz mf hb hp his his2 his8 pb pre k hk kv kb0 hP hbv hbb hvk hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
      (g i) hgi ib1 hib1 cap' len (by omega) D m1 hm1) (hdm _ _ _ _ _ _ hm1)) ?_
    intro m2 hm2
    have h := ih (i + 1) ib1 hib1 hrow cap' (len + 1) (by omega) (by omega) hc' (by omega) (D ++ i64Bytes (g i)) m2 hm2
    rw [List.append_assoc, show len + 1 + j = len + (j + 1) by omega] at h
    exact h

/-- What `extend_desugared` returns to its caller: the header at `kv` is new, the buffer is the old one at `kb0` (its new content is `Z`)
or a new one at `kb` (then `Z` is freed). `ids`: the heap allocations of the call; all but the buffer are freed. -/
def ExtPost (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (k r : Nat) (raddr : Int) (kv kb0 : Nat) (av : Int)
    (kd : AllocationKind) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (out : String) (len N : Nat) (D : Bytes) (m : Machine BasicMemory) : Prop :=
  ∃ (cap kb : Nat) (ab : Int) (d : Bytes) (ids : List Nat) (Z : Allocation),
    len ≤ cap ∧ cap ≤ 2 * N + 4 ∧ d.take (8 * len) = D ∧ d.length = 8 * cap ∧ LocalAddr ab 8 (8 * cap) ∧ Z.kind = .Heap ∧
    (kb = kb0 ∨ (k ≤ kb ∧ kb ∈ ids ∧ Z.live = false)) ∧ (∀ i ∈ ids, k ≤ i) ∧
    CallExitH prog gp fp vp ((pre.set kv ⟨(vecHdr cap (ptrBytes kb ab) len).toArray, av, 8, kd, true, ()⟩).set kb0 Z) r raddr 1 #[] ids
      (fun A => A[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ ∧
        ∀ i ∈ ids, i ≠ kb → ∃ b, A[i]? = some b ∧ b.live = false ∧ b.kind = .Heap) cf callers nb out m

theorem ExtExit.post {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {k r : Nat} {raddr : Int} {kv kb0 : Nat} {av : Int}
    {kd : AllocationKind} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName}
    {out : String} {len N : Nat} {D : Bytes} {m : Machine BasicMemory} {H B : Allocation}
    (h : ExtExit prog gp fp vp pre k kv kb0 av kd cf callers nb out len N D m) (hk : pre.length = k) (hslot : RetSlot pre r raddr 0 1)
    (hvb : kv < k) (hbk : kb0 < k) (hrv : r ≠ kv) (hrb : r ≠ kb0) (_ : pre[kv]? = some H) (_ : pre[kb0]? = some B) :
    ExtPost prog gp fp vp pre k r raddr kv kb0 av kd cf callers nb out len N D m := by
  obtain ⟨A, acc, c, cap, kb, ab, d, ids, rfl, hl, hlc, hcN, hD, ⟨hpre, hv, hB, hdl, hab, hkb, hkbl, hidk, hids⟩, hnew⟩ := h
  obtain ⟨Z, hZ, hZk, hZl⟩ : ∃ Z, A[kb0]? = some Z ∧ Z.kind = .Heap ∧ (kb = kb0 ∨ (k ≤ kb ∧ kb ∈ ids ∧ Z.live = false)) := by
    rcases hkb with rfl | ⟨h1, h2, b, h3, h4, h5⟩
    · exact ⟨_, hB, rfl, .inl rfl⟩
    · exact ⟨b, h3, h5, .inr ⟨h1, h2, h4⟩⟩
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  refine ⟨cap, kb, ab, d, ids, Z, hlc, hcN, hD, hdl, hab, hZk, hZl, hidk, ?_⟩
  refine Library.CallExitH.of_memory (k := k) (by simpa using hk) hl ?_ ((hpre r (hk ▸ hrl) hrv hrb).trans hR) (hk ▸ hrl) hnew ⟨hB, hids⟩
  intro i hi hir
  by_cases h1 : i = kb0
  · subst h1
    rw [hZ, List.getElem?_set_self (by simpa [hk] using hi)]
  · rw [List.getElem?_set_ne (Ne.symm h1)]
    by_cases h2 : i = kv
    · subst h2
      rw [hv, List.getElem?_set_self (by simpa [hk] using hi)]
    · rw [List.getElem?_set_ne (Ne.symm h2)]; exact hpre i hi h2 h1

/-- **`Vec::<T>::extend_desugared(&mut self, iter)`** of an allocated `Vec` with `len` elements, for an iterator that gives `g i`, …, `g (i + j - 1)`
(`GrowRow`): they stand behind the old ones; the buffer may have been replaced by larger ones (`ExtPost`). -/
theorem extendGrow_summary {sg : Signedness} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf sg 8 VEC_WORDS_MAX (.Int ⟨sg, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (pb : List Allocation) (t : Ty) (g : Nat → Int) (j i : Nat)
    (ib : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pb (mapV mf isz).ty vI ib)
    (hrow : GrowRow sg o prog gp fp vp ns.StepBy_next ns.StepBy_size_hint isz t g pb j i ib)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 : Nat)
    (hP : Starts pb pre) (hbv : pb.length ≤ kv) (hbb : pb.length ≤ kb0) (hvk : kv < k) (hvb : kv ≠ kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (hrv : r ≠ kv) (hrb : r ≠ kb0)
    (x0 x1 x2 : Int) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 isz) (acc : List Access) (c : Nat)
    (N : Nat) (hN : 16 * N + 32 ≤ VEC_BYTES_MAX) (cap len : Nat) (ab : Int) (d : Bytes)
    (hv : pre[kv]? = some ⟨(vecHdr cap (ptrBytes kb0 ab) len).toArray, av, 8, kd, true, ()⟩)
    (hB : pre[kb0]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩) (hdl : d.length = 8 * cap) (hab : LocalAddr ab 8 (8 * cap))
    (hlc : len ≤ cap) (hc0 : 0 < cap) (hcM : cap ≤ 2 * N + 4) (hlN : len + j ≤ N) :
    Reaches o (ExtPost prog gp fp vp pre k r raddr kv kb0 av kd cf callers nb out (len + j) N (d.take (8 * len) ++ elemsI64 g i j)) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kv av).toArray, x1, 8, .Stack, true, ()⟩, ⟨ib.toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (ExtendNext.Vec_extend_desugared ns isz mf sg 8 VEC_WORDS_MAX (.Int ⟨sg, 8⟩)) 22 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  have hI' : TypedAt pre (mapV mf isz).ty vI ib := by have := hI.append (pre.drop pb.length); rwa [hP.eq] at this
  refine Reaches.of_depth (d := callers.length + 2) (by simp only [soloMachine, callFrame2, minirust_depth]) ?_
  refine ReachesF.bind (ReachesF.floor (extendGrow_enter o prog gp fp vp ns isz mf hb hp his his2 his8 pb pre k hk kv kb0 hP hbv hbb hvk hvb hbk av kd hav cf callers nb ub r raddr out x0 x1 x2 h0 h1 h2 acc c
    ib hib vI hI' cap len ab d hv hB hdl hab) (by simp only [soloMachine, minirust_depth]; omega)) ?_
  rintro m1 ⟨a3, a6, a32, a34, a35, hA, hm1⟩
  refine ReachesF.mono (extendGrow_loop o prog gp fp vp ns isz mf hb hp his his2 his8 pb t g pre k hk kv kb0 hP hbv hbb hvk hvb hbk av kd hav cf callers nb ub r raddr out _ _ _ _ _ _ _ _ hA hslot hr hrv hrb N hN
    j i ib hib hrow cap len hlc hc0 hcM hlN _ m1 hm1)
    (fun m h => h.post hk hslot hvk hbk hrv hrb hv hB) (fun _ _ h => h)

end MiniRust.Library.ExtendGrow
