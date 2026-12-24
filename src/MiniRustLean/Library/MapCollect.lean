import MiniRustLean.Library.MapForEach
import MiniRustLean.Library.ExtendTrusted

/-!
# `map(f).collect::<Vec<U>>()`

From what `size_hint` returns and `for_each` does (`ForEachFills`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `extendTrusted` for a new `Vec` with room for exactly the iterator's elements, a local of the caller, in the form of a call from a memory `pre ++ L`. -/
theorem specExtend_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendTrusted.Names) (mf : List (Nat × Ty)) (sz rs ral : Nat) (hb : ExtendTrusted.Body prog ns mf sz rs ral) (hp : ExtendTrusted.Ptrs fp ns)
    (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807) (hral : ElemAlign ral) (hsz8 : sz % 8 = 0) (hsz : sz ≤ 9223372036854775807) (hsz0 : 0 < sz)
    (mb : Bytes) (hml : mb.length = sz) (vM : Val BasicMemory) (pre : List Allocation) (hM : TypedAt pre (mapV mf sz).ty vM mb) (cnt : Nat) (d : Bytes)
    (hcnt : 0 < cnt) (hcs : rs * cnt ≤ 9223372036854775807)
    (hh : RefCallIn o prog gp fp vp ns.Map_size_hint sz 8 hintV mb pre (hintBytes cnt))
    (hfe : ForEachFills o prog gp fp vp ns.Map_for_each (mapV mf sz) mb rs ral cnt d pre) :
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kb : Nat) (ab : Int),
      (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 sz →
      pre.length ≤ kx → (pre ++ L)[kx]? = some ⟨(vecHdr cnt (vecPtr ral (some (kb, ab))) 0).toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 24 → kx ≠ r →
      pre.length ≤ kb → kb ≠ kx → kb ≠ r →
      (pre ++ L)[kb]? = some ⟨Array.replicate ((rs : Int) * cnt).toNat .Uninit, ab, ral, .Heap, true, ()⟩ → LocalAddr ab ral (rs * cnt) →
      Reaches o (CallExit prog gp fp vp (((pre ++ L).set kb ⟨d.toArray, ab, ral, .Heap, true, ()⟩).set kx
            ⟨(vecHdr cnt (vecPtr ral (some (kb, ab))) cnt).toArray, ax, 8, .Stack, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ExtendTrusted.Vec_spec_extend ns mf sz rs ral) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kb ab hk hrl hslot hr h0 h1 h2 hkx hX hax hxr hkb hbx hbr hB hab
  have hc1 : cnt ≤ rs * cnt := Nat.le_mul_of_pos_left cnt hrs
  have hB' : (pre ++ L)[kb]? = some ⟨(List.replicate (rs * cnt) (AbstractByte.Uninit (Provenance := BasicProvenance))).toArray, ab, ral, .Heap, true, ()⟩ := by
    rw [hB, ← Int.natCast_mul, Int.toNat_natCast, List.toArray_replicate]
  have hf := hfe (pre ++ L) kx ax (some (kb, ab)) (by simp) hkx hX hax ⟨hkb, hbx, hB', hab⟩
  obtain ⟨hab1, hab2, hab3⟩ := id hab
  have hslot' : RetSlot (((pre ++ L).set kb ⟨d.toArray, ab, ral, .Heap, true, ()⟩).set kx
            ⟨(vecHdr cnt (vecPtr ral (some (kb, ab))) cnt).toArray, ax, 8, .Stack, true, ()⟩) r raddr 0 1 := by
    unfold RetSlot at hslot ⊢
    rwa [List.getElem?_set_ne hxr, List.getElem?_set_ne hbr]
  have := extendTrusted o prog gp fp vp ns mf sz rs ral hb hp hrs hrs2 hral hsz8 hsz hsz0 mb hml vM (pre ++ L) _ (hM.append L) cnt 0 (hh.append L)
    kx ax .Stack [] [] (some (kb, ab)) cnt (by simpa using hX) rfl ⟨hax.1, hax.2.1, by simpa using hax.2.2⟩ hab2 (by simp only [vecAddr]; omega) (by omega) (by omega)
    (by simpa [setBuf] using hf) k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot' hr h0 h1 h2
  simpa using this

/-- `specExtend_some` for an iterator without elements: the `Vec` without a buffer stays. -/
theorem specExtend_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendTrusted.Names) (mf : List (Nat × Ty)) (sz rs ral : Nat) (hb : ExtendTrusted.Body prog ns mf sz rs ral) (hp : ExtendTrusted.Ptrs fp ns)
    (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807) (hral : ElemAlign ral) (hsz8 : sz % 8 = 0) (hsz : sz ≤ 9223372036854775807) (hsz0 : 0 < sz)
    (mb : Bytes) (hml : mb.length = sz) (vM : Val BasicMemory) (pre : List Allocation) (hM : TypedAt pre (mapV mf sz).ty vM mb) (d : Bytes)
    (hh : RefCallIn o prog gp fp vp ns.Map_size_hint sz 8 hintV mb pre (hintBytes 0))
    (hfe : ForEachFills o prog gp fp vp ns.Map_for_each (mapV mf sz) mb rs ral 0 d pre) :
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int),
      (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 sz →
      pre.length ≤ kx → (pre ++ L)[kx]? = some ⟨(vecHdr 0 (vecPtr ral none) 0).toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 24 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp (pre ++ L) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ExtendTrusted.Vec_spec_extend ns mf sz rs ral) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax hk hrl hslot hr h0 h1 h2 hkx hX hax hxr
  have hf := hfe (pre ++ L) kx ax none (by simp) hkx hX hax rfl
  have e : (setBuf (pre ++ L) ral d none).set kx ⟨(vecHdr (0 : Nat) (vecPtr ral none) (0 : Nat)).toArray, ax, 8, .Stack, true, ()⟩ = pre ++ L :=
    List.set_of_getElem?_eq hX
  rw [e] at hf
  have e0 := hral.pos
  have e1 := hral.le
  have := extendTrusted o prog gp fp vp ns mf sz rs ral hb hp hrs hrs2 hral hsz8 hsz hsz0 mb hml vM (pre ++ L) _ (hM.append L) 0 0 (hh.append L)
    kx ax .Stack [] [] none 0 (by simpa using hX) rfl ⟨hax.1, hax.2.1, by simpa using hax.2.2⟩ (by simp only [vecAddr]; omega) (by simp only [vecAddr]; omega) (by omega) (by omega)
    (by simpa using hf) k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  simpa using this

/-- The payload at 8 of an `Option` at 8. -/
@[local minirust_simps] theorem toNat_add_eight_eight (a : Int) : (a + 8 + 8 - a).toNat = 16 := by omega

/-- `minirust_call2` for a callee that reads a local `Vec`: its header is unfolded to the bytes the executor wrote. -/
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

/-- **`<Vec<U> as SpecFromIterNested>::from_iter`** of an iterator with `cnt > 0` elements: `with_capacity(cnt)`, then `spec_extend`. -/
theorem fromIterNested_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNested.Names) (sz : Nat) (mf : List (Nat × Ty)) (rs ral : Nat)
    (hb : FromIterNested.Body prog ns sz mf rs ral) (hp : FromIterNested.Ptrs fp ns)
    (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807) (hral : ElemAlign ral) (hsz8 : sz % 8 = 0) (hsz : sz ≤ 9223372036854775807) (hsz0 : 0 < sz)
    (mb : Bytes) (hml : mb.length = sz) (vM : Val BasicMemory) (pre : List Allocation) (hM : TypedAt pre (mapV mf sz).ty vM mb) (cnt : Nat) (d : Bytes)
    (hcnt : 0 < cnt) (hcs : (rs : Int) * cnt ≤ 9223372036854775800)
    (hh1 : RefCallIn o prog gp fp vp ns.Map_size_hint sz 8 hintV mb pre (hintBytes cnt))
    (hh2 : RefCallIn o prog gp fp vp ns.ExtendTrusted.Map_size_hint sz 8 hintV mb pre (hintBytes cnt))
    (hfe : ForEachFills o prog gp fp vp ns.ExtendTrusted.Map_for_each (mapV mf sz) mb rs ral cnt d pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 sz →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % ral = 0 ∧ 0 < an ∧ an + rs * cnt < 18446744073709551616 ∧ Fresh pre an (rs * cnt)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr cnt (vecPtr ral (some (kn, an))) cnt).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨d.toArray, an, ral, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FromIterNested.Vec_from_iter ns sz mf rs ral) 11 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < ral := by exact_mod_cast hral.pos
  have e1 : (ral : Int) ≤ 8 := by exact_mod_cast hral.le
  have ep := hral.pow2
  subst hml
  have hM0 := hM
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have n0 : (0 : Int) ≤ rs * cnt := Int.mul_nonneg (by omega) (by omega)
  have n1 : (cnt : Int) ≤ rs * cnt := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ rs by omega) (show (0 : Int) ≤ (cnt : Int) by omega)
    omega
  have n2 : (rs : Int) ≤ rs * cnt := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (cnt : Int) by omega) (show (0 : Int) ≤ rs by omega)
    omega
  obtain ⟨⟨ph, hph⟩, _, lsh, blh, sth, rfl, hnh, HH⟩ := hh1.call
  dsimp only [mapV, hintV] at *
  simp only [FnIn, FnAt, Map.get?] at hph hnh
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 HH entering 2
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  rename List Allocation => jk
  minirust_steps_to [VecWithCapacity.Vec_with_capacity]
  minirust_call_h (vecWithCapacity_summary o prog gp fp vp ns.VecWithCapacity rs ral hrs hrs2 hral h_VecWithCapacity p_VecWithCapacity cnt (by omega) hcs) entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  have hsplit := CallJunk.split hcj (by simp) hpost (by simpa using hkn)
  clear hcj hpost hkn
  obtain ⟨j₁, j₂, rfl, hkn, hd₁, hd₂⟩ := hsplit
  simp at hkn
  have hnoheap₁ := CallExit.junk_noHeap hd₁
  have hnoheap₂ := CallExit.junk_noHeap hd₂
  replace hkn : kn = pre.length + (jk.length + (j₁.length + 2) + 8) := by omega
  subst hkn
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_steps_to [ExtendTrusted.Vec_spec_extend]
  have hloc : LocalAddr an ral (rs * cnt) := ⟨ha0, ha1, by rw [Int.natCast_mul]; exact ha2⟩
  minirust_call_vec (specExtend_some o prog gp fp vp ns.ExtendTrusted mf _ rs ral h_ExtendTrusted p_ExtendTrusted hrs hrs2 hral hsz8 hsz hsz0 mb rfl vM pre hM0 cnt d hcnt
    (by exact_mod_cast (show (rs : Int) * cnt ≤ 9223372036854775807 by omega)) hh2 hfe
    (kb := pre.length + (jk.length + (j₁.length + 2) + 8)) (ab := an)) entering 3
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (jk.length + (j₁.length + 2) + 8), an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

/-- `fromIterNested_summary` of an iterator without elements: the empty `Vec`, without a buffer. -/
theorem fromIterNested_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNested.Names) (sz : Nat) (mf : List (Nat × Ty)) (rs ral : Nat)
    (hb : FromIterNested.Body prog ns sz mf rs ral) (hp : FromIterNested.Ptrs fp ns)
    (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807) (hral : ElemAlign ral) (hsz8 : sz % 8 = 0) (hsz : sz ≤ 9223372036854775807) (hsz0 : 0 < sz)
    (mb : Bytes) (hml : mb.length = sz) (vM : Val BasicMemory) (pre : List Allocation) (hM : TypedAt pre (mapV mf sz).ty vM mb) (d : Bytes)
    (hh1 : RefCallIn o prog gp fp vp ns.Map_size_hint sz 8 hintV mb pre (hintBytes 0))
    (hh2 : RefCallIn o prog gp fp vp ns.ExtendTrusted.Map_size_hint sz 8 hintV mb pre (hintBytes 0))
    (hfe : ForEachFills o prog gp fp vp ns.ExtendTrusted.Map_for_each (mapV mf sz) mb rs ral 0 d pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 sz →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr ral none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FromIterNested.Vec_from_iter ns sz mf rs ral) 11 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < ral := by exact_mod_cast hral.pos
  have e1 : (ral : Int) ≤ 8 := by exact_mod_cast hral.le
  have ep := hral.pow2
  subst hml
  have hM0 := hM
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv : vecHdr 0 (vecPtr ral none) 0 = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init (UInt8.ofNat ral) none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by
    rcases hral with rfl | rfl | rfl | rfl <;> rfl
  have hS := specExtend_none o prog gp fp vp ns.ExtendTrusted mf _ rs ral h_ExtendTrusted p_ExtendTrusted hrs hrs2 hral hsz8 hsz hsz0 mb rfl vM pre hM0 d hh2 hfe
  have hW := vecWithCapacity_zero_summary o prog gp fp vp ns.VecWithCapacity rs ral hrs hrs2 hral h_VecWithCapacity p_VecWithCapacity
  simp only [hv, List.toList_toArray] at hS hW ⊢
  clear hv
  obtain ⟨⟨ph, hph⟩, _, lsh, blh, sth, rfl, hnh, HH⟩ := hh1.call
  dsimp only [mapV, hintV] at *
  simp only [FnIn, FnAt, Map.get?] at hph hnh
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 HH entering 2
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecWithCapacity.Vec_with_capacity]
  minirust_call2 hW entering 2
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ExtendTrusted.Vec_spec_extend]
  minirust_call2 hS entering 3
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

/-- **`iter.map(f).collect::<Vec<U>>()`** of an iterator with `cnt > 0` elements: a `Vec` of capacity `cnt` with the bytes `d`. -/
theorem collect_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Collect.Names) (sz : Nat) (mf : List (Nat × Ty)) (rs ral : Nat)
    (hb : Collect.Body prog ns sz mf rs ral) (hp : Collect.Ptrs fp ns)
    (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807) (hral : ElemAlign ral) (hsz8 : sz % 8 = 0) (hsz : sz ≤ 9223372036854775807) (hsz0 : 0 < sz)
    (mb : Bytes) (hml : mb.length = sz) (vM : Val BasicMemory) (pre : List Allocation) (hM : TypedAt pre (mapV mf sz).ty vM mb) (cnt : Nat) (d : Bytes)
    (hcnt : 0 < cnt) (hcs : (rs : Int) * cnt ≤ 9223372036854775800)
    (hh1 : RefCallIn o prog gp fp vp ns.FromIterNested.Map_size_hint sz 8 hintV mb pre (hintBytes cnt))
    (hh2 : RefCallIn o prog gp fp vp ns.FromIterNested.ExtendTrusted.Map_size_hint sz 8 hintV mb pre (hintBytes cnt))
    (hfe : ForEachFills o prog gp fp vp ns.FromIterNested.ExtendTrusted.Map_for_each (mapV mf sz) mb rs ral cnt d pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 sz →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % ral = 0 ∧ 0 < an ∧ an + rs * cnt < 18446744073709551616 ∧ Fresh pre an (rs * cnt)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr cnt (vecPtr ral (some (kn, an))) cnt).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨d.toArray, an, ral, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect ns sz mf rs ral) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < ral := by exact_mod_cast hral.pos
  have e1 : (ral : Int) ≤ 8 := by exact_mod_cast hral.le
  have ep := hral.pow2
  subst hml
  have hM0 := hM
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have n0 : (0 : Int) ≤ rs * cnt := Int.mul_nonneg (by omega) (by omega)
  have n1 : (cnt : Int) ≤ rs * cnt := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ rs by omega) (show (0 : Int) ≤ (cnt : Int) by omega)
    omega
  have n2 : (rs : Int) ≤ rs * cnt := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (cnt : Int) by omega) (show (0 : Int) ≤ rs by omega)
    omega
  dsimp only [mapV] at *
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [FromIterNested.Vec_from_iter]
  minirust_call_h (fromIterNested_summary o prog gp fp vp ns.FromIterNested _ mf rs ral h_FromIterNested p_FromIterNested hrs hrs2 hral hsz8 hsz hsz0 mb rfl vM _ (hM0.append _) cnt d hcnt hcs
    (hh1.append _) (hh2.append _) (hfe.append _)) entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · minirust_lookup_close hpost

/-- `collect_summary` of an iterator without elements: the empty `Vec`, without a buffer. -/
theorem collect_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Collect.Names) (sz : Nat) (mf : List (Nat × Ty)) (rs ral : Nat)
    (hb : Collect.Body prog ns sz mf rs ral) (hp : Collect.Ptrs fp ns)
    (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807) (hral : ElemAlign ral) (hsz8 : sz % 8 = 0) (hsz : sz ≤ 9223372036854775807) (hsz0 : 0 < sz)
    (mb : Bytes) (hml : mb.length = sz) (vM : Val BasicMemory) (pre : List Allocation) (hM : TypedAt pre (mapV mf sz).ty vM mb) (d : Bytes)
    (hh1 : RefCallIn o prog gp fp vp ns.FromIterNested.Map_size_hint sz 8 hintV mb pre (hintBytes 0))
    (hh2 : RefCallIn o prog gp fp vp ns.FromIterNested.ExtendTrusted.Map_size_hint sz 8 hintV mb pre (hintBytes 0))
    (hfe : ForEachFills o prog gp fp vp ns.FromIterNested.ExtendTrusted.Map_for_each (mapV mf sz) mb rs ral 0 d pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 sz →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr ral none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect ns sz mf rs ral) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < ral := by exact_mod_cast hral.pos
  have e1 : (ral : Int) ≤ 8 := by exact_mod_cast hral.le
  have ep := hral.pow2
  subst hml
  have hM0 := hM
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  dsimp only [mapV] at *
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [FromIterNested.Vec_from_iter]
  minirust_call2 (fromIterNested_zero_summary o prog gp fp vp ns.FromIterNested _ mf rs ral h_FromIterNested p_FromIterNested hrs hrs2 hral hsz8 hsz hsz0 mb rfl vM _ (hM0.append _) d
    (hh1.append _) (hh2.append _) (hfe.append _)) entering 2
  simp only [soloMachine, hintBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

end MiniRust.Library
