import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import SB0002.Base
import SB0002.Sub

/-! SB-0002: `vec_subrange`, a round where the buffer grows. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
-- the linter visits a proof term without its sharing: it does not end on a proof of this size
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine VecBuf.append ?_ _; assumption))
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      (try unfold bufIx)
      refine ⟨by omega, by omega, ?_, by assumption, by omega⟩
      minirust_lookup
      (try rfl)
      done))

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      exact TypedBeside.of_all fun _ => TypedAt.int _ (it := ⟨.Unsigned, 1⟩) (encodeInt_u8 (by assumption) (by assumption)) (by decide)))

theorem vecBuf_none (X : List Allocation) : VecBuf 1 1 X 0 none ([] : Bytes) := by simp [VecBuf]

/-- The buffer of an empty `Vec`; the header is not the buffer. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| with_reducible exact vecBuf_none _)
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (intro _ _ h; first | (cases h; done) | (cases h; simp only [bufIx]; omega)))

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Sub.Names} {nV nI nR nX nP} (lib : SubLib prog fp ns nV nI nR nX nP)
    (hb : Sub.Body prog ns) (hp : Sub.Ptrs fp ns) (P : List Allocation) (a : SubAddrs) (ha : a.Ok) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes)
    (cS n kb : Nat) (ab : Int) (D : Bytes) (hX : P[kx]? = some ⟨(vecHdr cS (vecPtr 1 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hax : BoxAddr ax (24 + dr.length)) (hB : VecBuf 1 1 P cS (some (kb, ab)) D) (hnc : n ≤ cS)
    (s e i x : Int) (h0i : 0 ≤ i) (hie : i < e) (hen : e ≤ n) (hs0 : 0 ≤ s) (hs1 : s ≤ e) (hx0 : 0 ≤ x) (hx1 : x < 256) (hL : (D.drop i.toNat).take 1 = u8B x)
    (J1 J2 : List Allocation) (d1 : AllDead J1) (d2 : AllDead J2) (B16 : Bytes) (l16 : B16.length = 8) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (c : Nat)

include lib hb hp ha hX hax hB hnc h0i hie hen hs0 hs1 hx0 hx1 hL d1 d2 l16

theorem toNat_succ (m : Nat) : ((m : Int) + 1).toNat = m + 1 := by omega

/-- **One round, the first element: `push` allocates the buffer.** -/
theorem sub_grow0 (I : List Allocation) (d3 : AllDead I) :
    Reaches o (fun M => ∃ (ad : Int) (I I' : List Allocation) (B16 : Bytes) (acc : List Access) (c : Nat), B16.length = 8 ∧
        (0 < ad ∧ ad + 1 * growCap 1 (0 : Nat) ((0 : Nat) + 1) < U64_MOD) ∧ AllDead I ∧ AllDead I' ∧
        M = subHead prog gp fp vp ns P a kx ax s e (i + 1) B16 (vecHdr (growCap 1 (0 : Nat) ((0 : Nat) + 1)) (ptrBytes (bufIx P J1 J2 I) ad) ((0 : Nat) + 1)) J1 J2
          (I ++ ⟨(([] : Bytes) ++ (u8B x ++ List.replicate ((1 * growCap 1 (0 : Nat) ((0 : Nat) + 1)).toNat - ([] : Bytes).length - 1) .Uninit) : Bytes).toArray, ad, 1, .Heap, true, ()⟩ :: I')
          acc cf callers nb ub r raddr out c)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (subHead prog gp fp vp ns P a kx ax s e i B16 (vecHdr 0 (vecPtr 1 none) 0) J1 J2 I acc cf callers nb ub r raddr out c) := by
  obtain ⟨x0, x1, x2, x3, a11, a16, a17, a4, a5, a6, a10⟩ := a
  obtain ⟨h0, h1, h2, h3, h11, h16, h17, h4, h5, h6, h10⟩ := ha
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := eight' l16
  clear l16
  obtain ⟨bV, pV, eV, bI, pI, eI, bR, pR, eR, bX, pX, eX, bP, pP, eP⟩ := lib
  have fR := bR.range_next; have qR := pR.range_next; rw [eR] at fR qR
  have fX := bX.Vec_index; have qX := pX.Vec_index; rw [eX] at fX qX
  have fP := bP.Vec_push; have qP := pP.Vec_push; rw [eP] at fP qP
  have hg : growCap 1 0 (0 + 1) < OBJECT_BYTES_SUP := by decide
  minirust_open hb hp
  have hkx := List.lt_length_of_getElem?_some hX
  have hcS : (cS : Int) ≤ I64_MAX := by have := hB.le; omega
  obtain ⟨-, -, hkb, hbA, hbD⟩ := id hB
  have hkbl := List.lt_length_of_getElem?_some hkb
  have hDi : i + 1 ≤ ((D.length : Nat) : Int) := by omega
  have hT := fun A => TypedAt.int A (it := ⟨.Unsigned, 1⟩) (encodeInt_u8 hx0 hx1) (by decide)
  have sR := rangeNext_some_summary o prog gp fp vp nR bR pR i e h0i (by omega) hie
  have sX := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp nX (.Int ⟨.Unsigned, 1⟩) 1 1 bX pX rfl (by decide) (by decide) (.inl rfl)
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx ax kd [] dr kb ab cS n i D
  have sP := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecPush_grow_summary o prog gp fp vp nP (.Int ⟨.Unsigned, 1⟩) 1 1 bP pP rfl (by decide) (by decide) (.inl rfl) (.Int x) (u8B x) rfl (by decide)
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (P.length + 7) a4 .Stack [] [] none 0 ([] : Bytes)
  have hbox : BoxAddr a4 24 := h4
  refine reaches_gen fun R hR => ?_
  unfold subHead
  simp only [vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Nat.cast_one, Int.one_mul, Nat.one_mul, Int.add_zero,
    List.toList_toArray, List.cons_append, Nat.cast_ofNat, rangeNextFrame] at sR sX sP hX
  quiet =>
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_walk_at [RangeNext.range_next] sR entering 2
  check_ok
  minirust_walk_at [VecIndex.Vec_index] sX entering 3
  check_ok
  minirust_walk_to [VecPush.Vec_push]
  minirust_call_h sP entering 3
  check_ok
  obtain ⟨kn, an, hkn, ⟨-, hn1, hn2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  clear hfr
  split_new hcj hpost hkn
  simp only [vecFree, bufIx]
  norm_goal
  pos_canon hkn an
  subst hkn
  simp only [soloMachine, ptrBytes]
  minirust_walk_to_block 3 0
  refine Reaches.here (M := BasicMemory) ?_
  refine hR _ ?_
  clear hR
  refine ⟨an, ?zi1, ?zi2, ?zb, ?zac, ?zch, ?zlb, ⟨hn1, ?zbd⟩, ?zdd, ?zde, sub_close (T := ?zT) (k := ?zk) ?zeq ?ztl ?zix⟩
  case zeq =>
    unfold subHead
    simp only [soloMachine, vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Int.toNat_natCast, toNat_succ,
      Nat.cast_zero, Int.zero_add, Int.toNat_one, Int.reduceToNat, Int.reduceAdd, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat]
    rfl_or_diff
  case ztl =>
    try simp only [u8B, List.length_nil, Nat.sub_zero, Nat.cast_one, Int.one_mul, List.append_assoc, List.cons_append, List.nil_append, Nat.cast_zero, Int.zero_add, Int.toNat_one, Int.reduceToNat, Int.reduceAdd, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat]
    split_list
  case zix => simp only [bufIx, List.length_append, List.length_cons, List.length_nil] <;> omega
  case zlb => rfl
  case zbd => first | exact hn2 | omega
  case zdd => dead_parts
  case zde => dead_parts

attribute [local irreducible] growCap in
/-- **One round, the buffer full: `push` moves the elements to a new one.** -/
theorem sub_grow (m : Nat) (hm : m < TWO_POW_31) (hm0 : 0 < m) (d : Bytes) (ad : Int) (I I' : List Allocation) (d3 : AllDead I) (d4 : AllDead I') (c1 : 1 * m ≤ I64_MAX)
    (c3 : LocalAddr ad 1 d.length) (c4 : d.length = 1 * m) :
    Reaches o (fun M => ∃ (ad : Int) (I I' : List Allocation) (B16 : Bytes) (acc : List Access) (c : Nat), B16.length = 8 ∧
        (0 < ad ∧ ad + 1 * growCap 1 (m : Nat) ((m : Nat) + 1) < U64_MOD) ∧ AllDead I ∧ AllDead I' ∧
        M = subHead prog gp fp vp ns P a kx ax s e (i + 1) B16 (vecHdr (growCap 1 (m : Nat) ((m : Nat) + 1)) (ptrBytes (bufIx P J1 J2 I) ad) ((m : Nat) + 1)) J1 J2
          (I ++ ⟨(d ++ (u8B x ++ List.replicate ((1 * growCap 1 (m : Nat) ((m : Nat) + 1)).toNat - d.length - 1) .Uninit) : Bytes).toArray, ad, 1, .Heap, true, ()⟩ :: I')
          acc cf callers nb ub r raddr out c)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (subHead prog gp fp vp ns P a kx ax s e i B16 (vecHdr m (ptrBytes (bufIx P J1 J2 I) ad) m) J1 J2 (I ++ ⟨d.toArray, ad, 1, .Heap, true, ()⟩ :: I') acc cf callers nb ub r raddr out c) := by
  obtain ⟨x0, x1, x2, x3, a11, a16, a17, a4, a5, a6, a10⟩ := a
  obtain ⟨h0, h1, h2, h3, h11, h16, h17, h4, h5, h6, h10⟩ := ha
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := eight' l16
  clear l16
  obtain ⟨bV, pV, eV, bI, pI, eI, bR, pR, eR, bX, pX, eX, bP, pP, eP⟩ := lib
  have fR := bR.range_next; have qR := pR.range_next; rw [eR] at fR qR
  have fX := bX.Vec_index; have qX := pX.Vec_index; rw [eX] at fX qX
  have fP := bP.Vec_push; have qP := pP.Vec_push; rw [eP] at fP qP
  have hg : growCap 1 (m : Int) ((m : Int) + 1) < OBJECT_BYTES_SUP := by simp only [growCap, minCap]; split <;> omega
  have hm63 : ¬ (TWO_POW_63 ≤ (m : Int)) := by omega
  clear hm c1
  minirust_open hb hp
  have hkx := List.lt_length_of_getElem?_some hX
  have hcS : (cS : Int) ≤ I64_MAX := by have := hB.le; omega
  obtain ⟨-, -, hkb, hbA, hbD⟩ := id hB
  have hkbl := List.lt_length_of_getElem?_some hkb
  have hDi : i + 1 ≤ ((D.length : Nat) : Int) := by omega
  have hT := fun A => TypedAt.int A (it := ⟨.Unsigned, 1⟩) (encodeInt_u8 hx0 hx1) (by decide)
  have sR := rangeNext_some_summary o prog gp fp vp nR bR pR i e h0i (by omega) hie
  have sX := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp nX (.Int ⟨.Unsigned, 1⟩) 1 1 bX pX rfl (by decide) (by decide) (.inl rfl)
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx ax kd [] dr kb ab cS n i D
  have hg' : ((1 : Nat) : Int) * growCap 1 (m : Int) ((m : Int) + 1) ≤ VEC_BYTES_MAX := by rw [Nat.cast_one, Int.one_mul]; omega
  have sP := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 =>
    vecPush_grow_summary o prog gp fp vp nP (.Int ⟨.Unsigned, 1⟩) 1 1 bP pP rfl (by decide) (by decide) (.inl rfl) (.Int x) (u8B x) rfl (by decide)
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (P.length + 7) a4 .Stack [] [] (some (bufIx P J1 J2 I, ad)) m d y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 hg'
  clear hg hg'
  have c0 : 0 < m := hm0
  have hbox : BoxAddr a4 24 := h4
  refine reaches_gen fun R hR => ?_
  unfold subHead
  simp only [vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Nat.cast_one, Int.one_mul, Nat.one_mul, Int.add_zero,
    List.toList_toArray, List.cons_append, Nat.cast_ofNat, rangeNextFrame] at sR sX sP hX
  quiet =>
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_walk_at [RangeNext.range_next] sR entering 2
  check_ok
  minirust_walk_at [VecIndex.Vec_index] sX entering 3
  check_ok
  minirust_walk_to [VecPush.Vec_push]
  minirust_call_h sP entering 3
  check_ok
  obtain ⟨kn, an, hkn, ⟨-, hn1, hn2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  clear hfr
  split_new hcj hpost hkn
  simp only [vecFree, bufIx]
  norm_goal
  pos_canon hkn an
  subst hkn
  simp only [soloMachine, ptrBytes]
  minirust_walk_to_block 3 0
  refine Reaches.here (M := BasicMemory) ?_
  refine hR _ ?_
  clear hR
  refine ⟨an, ?zi1, ?zi2, ?zb, ?zac, ?zch, ?zlb, ⟨hn1, ?zbd⟩, ?zdd, ?zde, sub_close (T := ?zT) (k := ?zk) ?zeq ?ztl ?zix⟩
  case zeq =>
    unfold subHead
    simp only [soloMachine, vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Int.toNat_natCast, toNat_succ,
      Nat.cast_zero, Int.zero_add, Int.toNat_one, Int.reduceToNat, Int.reduceAdd, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat]
    rfl_or_diff
  case ztl =>
    try simp only [u8B, List.length_nil, Nat.sub_zero, Nat.cast_one, Int.one_mul, List.append_assoc, List.cons_append, List.nil_append, Nat.cast_zero, Int.zero_add, Int.toNat_one, Int.reduceToNat, Int.reduceAdd, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat]
    split_list
  case zix => simp only [bufIx, List.length_append, List.length_cons, List.length_nil] <;> omega
  case zlb => rfl
  case zbd => first | exact hn2 | omega
  case zdd => dead_parts
  case zde => dead_parts

end

end MiniRust.VGTest.SB0002
