import MiniRustStd.Iter.ExtendCharsNext
import MiniRustStd.Iter.ExtendCharsGrow
import MiniRustStd.Iter.ExtendCharsWrite
import MiniRustStd.Iter.ExtendCharsEnter
import MiniRustStd.Vec.ConvertToVecDInv

/-!
# `Vec::<char>::extend_desugared(chars)`

The characters of an ASCII string behind the elements of an allocated `Vec`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

theorem extendChars_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendChars.Names) (hb : ExtendChars.Body prog ns) (hp : ExtendChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 ks : Nat)
    (hsv : ks < kv) (hvb : kv < kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (hA : ExtAddrs a0 a1 a2 a3 a6 a32 a34 a35)
    (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (hrv : r ≠ kv) (hrb : r ≠ kb0)
    (sa : Int) (als : Nat) (kks : AllocationKind) (sr : Bytes) (N : Nat) (hN : 8 * N + 16 ≤ VEC_BYTES_MAX) (se : Int) :
    ∀ (cs : List Int) (_ : ∀ v ∈ cs, 0 ≤ v ∧ v < 128) (sl : Bytes)
      (_ : pre[ks]? = some ⟨(sl ++ (asciiBytes cs ++ sr)).toArray, sa, als, kks, true, ()⟩)
      (_ : LocalAddr sa 1 (sl.length + cs.length + sr.length)) (_ : sl.length + cs.length + sr.length < TWO_POW_63)
      (_ : sa + sl.length + cs.length = se)
      (cap len : Nat) (_ : len ≤ cap) (_ : 0 < cap) (_ : cap ≤ 2 * N + 4) (_ : len + cs.length ≤ N) (D : Bytes) (m : Machine BasicMemory)
      (_ : ExtHead prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 (sa + sl.length) se cap len D m),
      ReachesF o (callers.length + 2) (ExtExit prog gp fp vp pre k kv kb0 av kd cf callers nb out (len + cs.length) N (D ++ charsBytes cs)) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  have hdh : ∀ sp cap len D m, ExtHead prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 sp se cap len D m → callers.length + 2 ≤ Entry.depth m := by
    rintro sp cap len D m ⟨_, _, _, _, _, _, _, rfl, _⟩
    simp only [soloMachine, minirust_depth]; omega
  have hdm : ∀ sp cap len D v m, ExtMid prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 sp se cap len D v m → callers.length + 2 ≤ Entry.depth m := by
    rintro sp cap len D v m ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩
    simp only [soloMachine, minirust_depth]; omega
  intro cs
  induction cs with
  | nil =>
    intro _ sl hS has hle hse cap len hlc hc0 hcM hlN D m hm
    obtain rfl : se = sa + sl.length := by simpa using hse.symm
    have e : D ++ charsBytes [] = D := by simp [charsBytes]
    rw [e]
    exact ReachesF.floor (extendChars_none o prog gp fp vp ns hb hp pre k hk kv kb0 ks hsv hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
      hslot hr hrv hrb sa als kks sl sr (by simpa [asciiBytes] using hS) (by simpa using has) cap len N hlc hcM D m hm) (hdh _ _ _ _ _ hm)
  | cons v cs ih =>
    intro hcs sl hS has hle hse cap len hlc hc0 hcM hlN D m hm
    simp only [List.length_cons] at has hle hse hlN ⊢
    obtain ⟨hv0, hv1⟩ := hcs v (by simp)
    have hS1 : pre[ks]? = some ⟨(sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: (asciiBytes cs ++ sr)).toArray, sa, als, kks, true, ()⟩ := hS
    have hl : (asciiBytes cs ++ sr).length = cs.length + sr.length := by simp [asciiBytes]
    have has1 : LocalAddr sa 1 (sl.length + 1 + (asciiBytes cs ++ sr).length) := by
      rw [hl, show sl.length + 1 + (cs.length + sr.length) = sl.length + (cs.length + 1) + sr.length by omega]; exact has
    have hstep : Reaches o (fun m => ∃ cap', cap' ≤ 2 * N + 4 ∧ ExtMid prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 (sa + sl.length + 1) se cap' len D v m) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
      by_cases h : len < cap
      · exact (extendChars_next o prog gp fp vp ns hb hp pre k hk kv kb0 ks hsv hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
          sa als kks sl (asciiBytes cs ++ sr) v cs.length se hS1 has1 (by omega) (by omega) (by omega) hv0 hv1 cap len h (by omega) D m hm).mono
          (fun _ h => ⟨cap, hcM, h⟩) (fun _ _ h => h)
      · exact extendChars_next_grow o prog gp fp vp ns hb hp pre k hk kv kb0 ks hsv hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
          sa als kks sl (asciiBytes cs ++ sr) v cs.length se hS1 has1 (by omega) (by omega) (by omega) hv0 hv1 cap len N (by omega) (by omega) hN hc0 D m hm
    refine ReachesF.bind (ReachesF.floor hstep (hdh _ _ _ _ _ hm)) ?_
    rintro m1 ⟨cap', hc', hm1⟩
    have hlc' : len < cap' := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hm1; exact h
    refine ReachesF.bind (ReachesF.floor (extendChars_write o prog gp fp vp ns hb hp pre k hk kv kb0 ks hsv hvb hbk av kd hav cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 hA
      v hv0 hv1 (sa + sl.length + 1) se cap' len (by omega) D m1 hm1) (hdm _ _ _ _ _ _ hm1)) ?_
    intro m2 hm2
    have e : sa + ((sl ++ [(AbstractByte.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)]).length : Nat) = sa + sl.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; omega
    have h := ih (fun v h => hcs v (List.mem_cons_of_mem _ h)) (sl ++ [.Init (UInt8.ofNat (v.toNat % 256)) none])
      (by rw [hS1]; simp) (by
        have := has; simp only [LocalAddr, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by rw [e]; push_cast at hse; omega)
      cap' (len + 1) (by omega) (by omega) hc' (by omega) (D ++ u32Bytes v) m2 (by rw [e]; exact hm2)
    have e2 : len + 1 + cs.length = len + (cs.length + 1) := by omega
    have e3 : D ++ u32Bytes v ++ charsBytes cs = D ++ charsBytes (v :: cs) := by simp [charsBytes]
    rw [e2, e3] at h
    exact h

/-- What `extend_desugared` returns to its caller: the header at `kv` is new, the buffer is the old one at `kb0` (its new content is `Z`)
or a new one at `kb` (then `Z` is freed). `ids`: the heap allocations of the call; all but the buffer are freed. -/
def ExtPost (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (k r : Nat) (raddr : Int) (kv kb0 : Nat) (av : Int)
    (kd : AllocationKind) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (out : String) (len N : Nat) (D : Bytes) (m : Machine BasicMemory) : Prop :=
  ∃ (cap kb : Nat) (ab : Int) (d : Bytes) (ids : List Nat) (Z : Allocation),
    len ≤ cap ∧ cap ≤ 2 * N + 4 ∧ d.take (4 * len) = D ∧ d.length = 4 * cap ∧ LocalAddr ab 4 (4 * cap) ∧ Z.kind = .Heap ∧
    (kb = kb0 ∨ (k ≤ kb ∧ kb ∈ ids ∧ Z.live = false)) ∧ (∀ i ∈ ids, k ≤ i) ∧
    CallExitH prog gp fp vp ((pre.set kv ⟨(vecHdr cap (ptrBytes kb ab) len).toArray, av, 8, kd, true, ()⟩).set kb0 Z) r raddr 1 #[] ids
      (fun A => A[kb]? = some ⟨d.toArray, ab, 4, .Heap, true, ()⟩ ∧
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
  refine CallExitH.of_memory (k := k) (by simpa using hk) hl ?_ ((hpre r (hk ▸ hrl) hrv hrb).trans hR) (hk ▸ hrl) hnew ⟨hB, hids⟩
  intro i hi hir
  by_cases h1 : i = kb0
  · subst h1
    rw [hZ, List.getElem?_set_self (by simpa [hk] using hi)]
  · rw [List.getElem?_set_ne (Ne.symm h1)]
    by_cases h2 : i = kv
    · subst h2
      rw [hv, List.getElem?_set_self (by simpa [hk] using hi)]
    · rw [List.getElem?_set_ne (Ne.symm h2)]; exact hpre i hi h2 h1

/-- **`Vec::<char>::extend_desugared(&mut self, chars)`** of an allocated `Vec` with `len` characters and the iterator over an ASCII string: the
characters stand behind the old ones; the buffer may have been replaced by larger ones (`ExtVec`). -/
theorem extendChars_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendChars.Names) (hb : ExtendChars.Body prog ns) (hp : ExtendChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 ks : Nat)
    (hsv : ks < kv) (hvb : kv < kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (hrv : r ≠ kv) (hrb : r ≠ kb0)
    (x0 x1 x2 : Int) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 16) (acc : List Access) (c : Nat)
    (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (cs : List Int) (hcs : ∀ v ∈ cs, 0 ≤ v ∧ v < 128)
    (hS : pre[ks]? = some ⟨(sl ++ (asciiBytes cs ++ sr)).toArray, sa, als, kks, true, ()⟩)
    (has : LocalAddr sa 1 (sl.length + cs.length + sr.length)) (hle : sl.length + cs.length + sr.length < TWO_POW_63)
    (N : Nat) (hN : 8 * N + 16 ≤ VEC_BYTES_MAX) (cap len : Nat) (ab : Int) (d : Bytes)
    (hv : pre[kv]? = some ⟨(vecHdr cap (ptrBytes kb0 ab) len).toArray, av, 8, kd, true, ()⟩)
    (hB : pre[kb0]? = some ⟨d.toArray, ab, 4, .Heap, true, ()⟩) (hdl : d.length = 4 * cap) (hab : LocalAddr ab 4 (4 * cap))
    (hlc : len ≤ cap) (hc0 : 0 < cap) (hcM : cap ≤ 2 * N + 4) (hlN : len + cs.length ≤ N) :
    Reaches o (ExtPost prog gp fp vp pre k r raddr kv kb0 av kd cf callers nb out (len + cs.length) N (d.take (4 * len) ++ charsBytes cs)) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kv av).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes ks (sa + sl.length) ++ ptrBytes ks (sa + sl.length + cs.length)).toArray, x2, 8, .Stack, true, ()⟩])
        acc ({ func := ExtendChars.Vec_extend_desugared ns
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨22⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  obtain ⟨-, has1, has2⟩ := id has
  refine Reaches.of_depth (d := callers.length + 2) (by simp only [soloMachine, minirust_depth]) ?_
  refine ReachesF.bind (ReachesF.floor (extendChars_enter o prog gp fp vp ns hb hp pre k hk kv kb0 ks hsv hvb hbk av kd hav cf callers nb ub r raddr out x0 x1 x2 h0 h1 h2 acc c (sa + sl.length) (sa + sl.length + cs.length)
    (by omega) (by omega) (by omega) (by omega) cap len ab d hv hB hdl hab) (by simp only [soloMachine, minirust_depth]; omega)) ?_
  rintro m1 ⟨a3, a6, a32, a34, a35, hA, hm1⟩
  refine ReachesF.mono (extendChars_loop o prog gp fp vp ns hb hp pre k hk kv kb0 ks hsv hvb hbk av kd hav cf callers nb ub r raddr out _ _ _ _ _ _ _ _ hA hslot hr hrv hrb sa als kks sr N hN _ cs hcs sl hS has hle rfl cap len hlc hc0 hcM hlN _ m1 hm1)
    (fun m h => h.post hk hslot (by omega) hbk hrv hrb hv hB) (fun _ _ h => h)

end MiniRust.Library
