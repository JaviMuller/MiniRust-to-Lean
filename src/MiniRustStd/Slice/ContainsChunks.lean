import MiniRustTools.Calls.Walk
import MiniRustTools.Closures.RefClone
import MiniRustStd.Bundles.Contains
import MiniRustStd.Memory.BytesSplit
import MiniRustStd.Slice.SplitAtMutBundle
import MiniRustStd.Slice.Basic
import MiniRustTools.Types.Literals
/-!
# `ChunksExact::new` and `next` for the chunks of 8 `i64`s

As `<[i64]>::contains` uses them.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`slice::from_raw_parts::<i64>(p, n)`**: the slice of the `n` elements behind `p`. -/
theorem sliceFromRawParts_i64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFromRawParts.Names) (hb : SliceFromRawParts.Body prog ns) (hp : SliceFromRawParts.Ptrs fp ns) (ks : Nat) (pa : Int) (n : Nat) (nI : Int) (hnI : nI = n) (hpa : 0 < pa) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → SliceRef 8 8 pre n (some (ks, pa)) → ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks pa ++ (u64Bytes nI).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks pa).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes nI, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SliceFromRawParts.slice_from_raw_parts ns) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQ hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have hSl : (S.length : Int) = 8 * nI := by rw [hnI]; exact_mod_cast hSl0
  have hn0 : 0 ≤ nI := by omega
  have hn1 : nI < TWO_POW_60 := by omega
  clear hnI
  minirust_facts
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- The first `m` elements of a slice. -/
theorem _root_.MiniRust.SliceRef.take {sz al : Nat} {A : List Allocation} {n k : Nat} {a : Int} {m : Nat} (hm : m ≤ n) :
    SliceRef sz al A n (some (k, a)) → SliceRef sz al A m (some (k, a)) := by
  rintro ⟨sa, als, kd, sl, S, sr, h, h1, h2, h3, h4, h5⟩
  have e1 : sz * m ≤ sz * n := Nat.mul_le_mul_left _ hm
  have l1 : (S.take (sz * m)).length = sz * m := by rw [List.length_take]; omega
  have l2 : (S.drop (sz * m)).length = sz * n - sz * m := by rw [List.length_drop]; omega
  refine ⟨sa, als, kd, sl, S.take (sz * m), S.drop (sz * m) ++ sr, ?_, l1, h2, h3, ?_, by omega⟩
  · rw [h]; simp only [List.append_assoc]; rw [← List.append_assoc (S.take _), List.take_append_drop]
  · obtain ⟨b1, b2, b3⟩ := h4
    refine ⟨b1, b2, ?_⟩
    rw [List.length_append, l1, l2]; push_cast; push_cast at b3; omega

/-- **`<[i64]>::split_at_unchecked(m)`**, `m ≤ n`: the first `m` elements and the others. -/
theorem splitAtUnchecked_i64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SplitAtUnchecked.Names) (hb : SplitAtUnchecked.Body prog ns) (hp : SplitAtUnchecked.Ptrs fp ns) (ks : Nat) (a : Int) (n m : Nat) (nI mI : Int) (hnI : nI = n) (hmI : mI = m) (hmn : m ≤ n) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 16 → LocalAddr x2 8 8 → SliceRef 8 8 pre n (some (ks, a)) → ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks a ++ (u64Bytes mI).toList ++ ptrBytes ks (a + 8 * mI) ++ (u64Bytes (nI - mI)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes mI, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SplitAtUnchecked.slice_split_at_unchecked ns) 10 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQ hkr
  subst hk
  minirust_open hb hp
  delta SplitAtUnchecked.c0 SplitAtUnchecked.c1 SplitAtUnchecked.c2 at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hrl, hR, hR'⟩ := hslot.elim32
  have hQ1 := hQ.take hmn
  have hQ2 := hQ.drop (by omega) hmn
  rw [show ((8 * m : Nat) : Int) = 8 * mI by omega] at hQ2
  have hQ0 := hQ
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have hSl : (S.length : Int) = 8 * nI := by rw [hnI]; exact_mod_cast hSl0
  have hsa := has.2.1
  have HL := sliceLen_summary o prog gp fp vp ns.SliceLen (.Int ⟨.Signed, 8⟩) 8 8 h_SliceLen p_SliceLen rfl (by omega) (by simp [ElemAlign])
  replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out => HL pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks, sa + sl.length)) n nI
  have HF1 := sliceFromRawParts_i64 o prog gp fp vp ns.SliceFromRawParts h_SliceFromRawParts p_SliceFromRawParts ks (sa + sl.length) m mI hmI (by omega)
  have HF2 := sliceFromRawParts_i64 o prog gp fp vp ns.SliceFromRawParts h_SliceFromRawParts p_SliceFromRawParts ks (sa + sl.length + 8 * mI) (n - m) (nI - mI) (by omega) (by omega)
  simp only [vecPtr, hnI, forall_const] at HL
  simp only [← hnI] at HL
  have hm0 : 0 ≤ mI := by omega
  have hm1 : mI ≤ nI := by omega
  have hn1 : nI < TWO_POW_60 := by omega
  have m4 : mI * 8 = 8 * mI := Int.mul_comm _ _
  clear hnI hmI
  minirust_facts
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceLen.slice_len]
  minirust_call2 HL entering 2
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceFromRawParts.slice_from_raw_parts]
  minirust_call2 HF1 entering 3
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceFromRawParts.slice_from_raw_parts]
  (try simp only [m4] at ⊢)
  minirust_call2 HF2 entering 3
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- A 40-byte return place (a `ChunksExact`), its bytes variables. -/
theorem _root_.MiniRust.RetSlot.elim40 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat} (h : RetSlot pre r addr 40 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39, r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, rfl⟩ := Bytes.forty hs
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hr, h1, h2⟩

/-- **`<[i64]>::chunks_exact(8)`** of a slice of `n = 8 * m + t` elements, `t < 8`: the first `8 * m` elements, the others, and the size of a chunk. -/
theorem chunksExactNew_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ChunksExactNew.Names) (hb : ChunksExactNew.Body prog ns) (hp : ChunksExactNew.Ptrs fp ns) (ks : Nat) (a : Int) (n m t : Nat) (nI mI tI : Int) (hnI : nI = n) (hmI : mI = 8 * m) (htI : tI = t) (hnm : n = 8 * m + t) (ht : t < 8) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 16 → LocalAddr x2 8 8 → SliceRef 8 8 pre n (some (ks, a)) → ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks a ++ (u64Bytes mI).toList ++ ptrBytes ks (a + 8 * mI) ++ (u64Bytes tI).toList ++ (u64Bytes 8).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ChunksExactNew.slice_chunks_exact ns) 5 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQ hkr
  subst hk
  minirust_open hb hp
  delta ChunksExactNew.c0 ChunksExactNew.c1 ChunksExactNew.c2 at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hrl, hR, hR'⟩ := hslot.elim40
  have hQ1 : SliceRef 8 8 pre (8 * m) (some (ks, a)) := hQ.take (by omega)
  have hQ2 : SliceRef 8 8 pre t (some (ks, a + 8 * mI)) := by
    have h := hQ.drop (by omega) (j := 8 * m) (by omega)
    rwa [show n - 8 * m = t by omega, show ((8 * (8 * m) : Nat) : Int) = 8 * mI by omega] at h
  have hQ0 := hQ
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have hSl : (S.length : Int) = 8 * nI := by rw [hnI]; exact_mod_cast hSl0
  have hsa := has.2.1
  have HL := sliceLen_summary o prog gp fp vp ns.SliceLen (.Int ⟨.Signed, 8⟩) 8 8 h_SliceLen p_SliceLen rfl (by omega) (by simp [ElemAlign])
  replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out => HL pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks, sa + sl.length)) n nI
  have HS := splitAtUnchecked_i64 o prog gp fp vp ns.SplitAtUnchecked h_SplitAtUnchecked p_SplitAtUnchecked ks (sa + sl.length) n (8 * m) nI mI hnI (by omega) (by omega)
  simp only [vecPtr, hnI, forall_const] at HL
  simp only [← hnI] at HL
  have hd1 : nI.tmod 8 = tI := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have hd2 : nI % 8 = tI := by omega
  have hd3 : nI - tI = mI := by omega
  have hd4 : nI - mI = tI := by omega
  rw [hd4] at HS
  have hm0 : 0 ≤ mI := by omega
  have hm1 : mI ≤ nI := by omega
  have ht0 : 0 ≤ tI := by omega
  have ht1 : tI < 8 := by omega
  have hn1 : nI < TWO_POW_60 := by omega
  clear hnI hmI htI hnm
  minirust_facts
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SliceLen.slice_len]
  minirust_call2 HL entering 2
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SliceLen.slice_len]
  (try simp only [hd1, hd2] at ⊢)
  minirust_call2 HL entering 2
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SplitAtUnchecked.slice_split_at_unchecked]
  (try simp only [hd1, hd2, hd3] at ⊢)
  have ht2 : tI < TWO_POW_60 := by omega
  clear ht ht1 hd1 hd2
  minirust_call2 HS entering 3
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to []
  all_goals
    (try simp only [hd3, hd4] at ⊢)
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
    on_goal 2 =>
      (try simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
      first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
    on_goal 1 => minirust_junk_parts

/-- **`<&mut ChunksExact<i64> as Iterator>::next(&mut self)`** with a chunk left: `Some` of the first 8 elements, the iterator over the others. -/
theorem chunksExactNext_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ChunksExactNext.Names) (hb : ChunksExactNext.Body prog ns) (hp : ChunksExactNext.Ptrs fp ns) (kp kx : Nat) (ap ax : Int) (ks : Nat) (a : Int) (m : Nat) (mI : Int) (hmI : mI = m) (rm : Bytes) (hrm : rm.length = 16) (hap : LocalAddr ap 8 8) (hax : LocalAddr ax 8 40)
    (hxp : kx ≠ kp) (hsp : ks ≠ kp) (hsx : ks ≠ kx) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → pre[kp]? = some ⟨(ptrBytes kx ax).toArray, ap, 8, .Stack, true, ()⟩ →
      pre[kx]? = some ⟨(ptrBytes ks (a) ++ (u64Bytes (mI + 8)).toList ++ rm ++ (u64Bytes 8).toList).toArray, ax, 8, .Stack, true, ()⟩ → SliceRef 8 8 pre (m + 8) (some (ks, a)) → kp ≠ r → kx ≠ r → ks ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(ptrBytes ks (a + 64) ++ (u64Bytes (mI)).toList ++ rm ++ (u64Bytes 8).toList).toArray, ax, 8, .Stack, true, ()⟩) r raddr 8 (ptrBytes ks a ++ (u64Bytes 8).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (ChunksExactNext.ChunksExact_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hP hX hQ hpr hxr hsr
  subst hk
  minirust_open hb hp
  delta ChunksExactNext.c0 ChunksExactNext.c1 ChunksExactNext.c2 at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ := Bytes.sixteen hrm
  have hQ1 : SliceRef 8 8 pre 8 (some (ks, a)) := hQ.take (by omega)
  have hQ2 : SliceRef 8 8 pre m (some (ks, a + 64)) := by
    have h := hQ.drop (by omega) (j := 8) (by omega)
    rwa [show m + 8 - 8 = m by omega] at h
  have hQ0 := hQ
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have ha0 : 0 < sa := has.2.1
  have hkpl : kp < pre.length := (List.getElem?_eq_some_iff.mp hP).1
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have HL := sliceLen_summary o prog gp fp vp ns.SliceLen (.Int ⟨.Signed, 8⟩) 8 8 h_SliceLen p_SliceLen rfl (by omega) (by simp [ElemAlign])
  replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out => HL pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks, sa + sl.length)) (m + 8) (mI + 8) 
  have HS := splitAtUnchecked_i64 o prog gp fp vp ns.SplitAtUnchecked h_SplitAtUnchecked p_SplitAtUnchecked ks (sa + sl.length) (m + 8) 8 (mI + 8) 8 (by omega) rfl (by omega)
  replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HL pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 (by omega)
  simp only [vecPtr] at HL
  have hd1 : mI + 8 - 8 = mI := by omega
  have hd2 : sa + (sl.length : Int) + 8 * 8 = sa + sl.length + 64 := by omega
  rw [hd1, hd2] at HS
  have hSl : (S.length : Int) = 8 * mI + 64 := by omega
  have hm0 : 0 ≤ mI := by omega
  clear hmI
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hP hX
  minirust_facts
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceLen.slice_len]
  minirust_call2 HL entering 2
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SplitAtUnchecked.slice_split_at_unchecked]
  minirust_call2 HS entering 3
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<&mut ChunksExact<i64> as Iterator>::next(&mut self)`** with no chunk left: `None`, nothing changes. -/
theorem chunksExactNext_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ChunksExactNext.Names) (hb : ChunksExactNext.Body prog ns) (hp : ChunksExactNext.Ptrs fp ns) (kp kx : Nat) (ap ax : Int) (ks : Nat) (a : Int) (m : Nat) (mI : Int) (hmI : mI = m) (rm : Bytes) (hrm : rm.length = 16) (hap : LocalAddr ap 8 8) (hax : LocalAddr ax 8 40)
    (hxp : kx ≠ kp) (hsp : ks ≠ kp) (hsx : ks ≠ kx) (hm8 : m < 8) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → pre[kp]? = some ⟨(ptrBytes kx ax).toArray, ap, 8, .Stack, true, ()⟩ →
      pre[kx]? = some ⟨(ptrBytes ks (a) ++ (u64Bytes (mI)).toList ++ rm ++ (u64Bytes 8).toList).toArray, ax, 8, .Stack, true, ()⟩ → SliceRef 8 8 pre (m) (some (ks, a)) → kp ≠ r → kx ≠ r → ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 0).toList ++ List.replicate 8 .Uninit : Bytes).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (ChunksExactNext.ChunksExact_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hP hX hQ hpr hxr hsr
  subst hk
  minirust_open hb hp
  delta ChunksExactNext.c0 ChunksExactNext.c1 ChunksExactNext.c2 at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ := Bytes.sixteen hrm
  have hQ0 := hQ
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have ha0 : 0 < sa := has.2.1
  have hkpl : kp < pre.length := (List.getElem?_eq_some_iff.mp hP).1
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have HL := sliceLen_summary o prog gp fp vp ns.SliceLen (.Int ⟨.Signed, 8⟩) 8 8 h_SliceLen p_SliceLen rfl (by omega) (by simp [ElemAlign])
  replace HL := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HL pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks, sa + sl.length)) m mI h1 h2 h3 h4 h5 hmI
  simp only [vecPtr] at HL
  have hSl : (S.length : Int) = 8 * mI := by omega
  have hm0 : 0 ≤ mI := by omega
  have hm8' : Unit → mI < 8 := fun _ => by omega
  clear hmI hm8
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hP hX
  minirust_facts
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceLen.slice_len]
  minirust_call2 HL entering 2
  replace hm8' := hm8' ()
  simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

end MiniRust.Library
