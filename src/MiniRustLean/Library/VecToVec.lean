import MiniRustLean.Library.VecCopyTo
import MiniRustLean.Library.VecWithCapacity
import MiniRustLean.Library.VecDeref
import MiniRustLean.Proof.CallHeapSplit

/-!
# `<[T]>::to_vec` and `<Vec<T> as Clone>::clone`, for `T: Copy`

`slice::to_vec` (and `Vec::clone`, over `Vec::deref`) ends in `<T as ConvertVec>::to_vec` (generic bundle
`ConvertToVec`, `rust/vec3.json` fn 285, 291, 297), the specialisation for `T: Copy`: `Vec::with_capacity_in(n)`, then for
`n > 0` one `copy_to_nonoverlapping` of the slice into the new buffer and `set_len(n)`. The summaries for `n > 0`
(`convertToVec_summary`, `toVecIn_summary`, `sliceToVec_summary`, `vecClone_summary`) give the new heap allocation and
its bytes, a copy of the slice's (`CallExitH`); `convertToVec_zero_summary` is the empty slice.

The pieces: `with_capacity_in` (over `RawVecInner::with_capacity_in`, `Library/VecWithCapacity.lean`), `<[T]>::as_ptr`,
`Vec::set_len`, and corollaries for a `Vec` held in a local allocation and a copy into a whole new buffer. The slice
pointer is a variable `sp` with `sp = sa + sl.length`, so that a caller's pointer (a buffer's address) matches it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `Vec::<T>::with_capacity_in(n, alloc)`.
minirust_generic_library VecWithCapacityIn from "rust/vec3.json" fn 111 also 141, 170 uses WithCapacityInner
-- `<[T]>::as_ptr(&self)`.
minirust_generic_library SliceAsPtr from "rust/vec3.json" fn 361 also 369, 376
-- `Vec::<T>::set_len(&mut self, new_len)`.
minirust_generic_library SetLen from "rust/vec3.json" fn 215 also 245, 265


/-- **`<*const T>::copy_to_nonoverlapping(src, dst, cnt)` into a whole allocation of uninitialised bytes** (a new
buffer): `copyToNonoverlapping_summary`; the allocation `kd` then holds `S`. -/
theorem copyToNonoverlapping_fresh_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyToNonoverlapping.Names) (sz al : Nat) (M : Int) (hb : CopyToNonoverlapping.Body prog ns sz al M)
    (hp : CopyToNonoverlapping.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      (sa + sl.length) % al = 0 → LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨Array.replicate (sz * cnt).toNat .Uninit, ad, ald, kkd, true, ()⟩ →
      ad % al = 0 → LocalAddr ad 1 (sz * cnt).toNat →
      ks ≠ kd → r ≠ kd →
      (ad + sz * cnt ≤ sa + sl.length ∨ sa + sl.length + sz * cnt ≤ ad) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kd ⟨S.toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd ad).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyToNonoverlappingFrame ns sz al M k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out
          c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd
    hk hslot hr hr' h0 h0' h1 h2 h3 hS hSl hsl has hT htl had hsd hrd hov
  have h := copyToNonoverlapping_summary o prog gp fp vp ns sz al M hb hp hsz hal cnt hc hc' hcs pre k r raddr x0 x1 x2 x3
    acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd [] (List.replicate (sz * cnt).toNat .Uninit) [] hk hslot
    hr hr' h0 h0' h1 h2 h3 hS hSl hsl has (by simpa using hT) (by simp; omega) (by simpa using htl)
    (by simpa [LocalAddr] using had) hsd hrd (by simpa using hov)
  simpa using h

/-- **`Vec::<T>::set_len(&mut self, n2)`**: the length becomes `n2`; nothing else changes. -/
theorem vecSetLen_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SetLen.Names) (sz : Nat) (hb : SetLen.Body prog ns sz) (hp : SetLen.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n n2 : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 ≤ n2 →
      n2 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dl ++ vecHdr cap (vecPtr al p) n2 ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n2, x2, 8, .Stack, true, ()⟩])
          acc ({ func := SetLen.Vec_set_len ns sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap n n2 hk hslot hr h0 h1 h2 hX hdl hax hrk hn0 hn1
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpb⟩ : ∃ p0 p1 p2 p3 p4 p5 p6 p7, vecPtr al p = [p0, p1, p2, p3, p4, p5, p6, p7] := by
    rcases p with _ | ⟨kb, ab⟩ <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [hpb] at hX
  simp only [vecHdr, hpb, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, vecHdr, hpb, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_set_of_getElem? _ _ _ _ _ hrk.symm hR]
  refine ⟨_, _, _, ?_, rfl⟩
  simp

/-- **`Vec::<T>::as_mut_ptr(&mut self)`** of a `Vec` that is a whole allocation (a local): `vecAsMutPtr_summary`. -/
theorem vecAsMutPtr_local_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecAsMutPtr.Names) (hb : VecAsMutPtr.Body prog ns) (hp : VecAsMutPtr.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(vecHdr cap (vecPtr al p) n).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecAsMutPtr.Vec_as_mut_ptr ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd p cap n hk hslot hr h0 h1 hX hax hrk hp0 hp1
  subst hk
  have h := vecAsMutPtr_summary o prog gp fp vp ns hb hp al pre pre.length r raddr x0 x1 acc cf callers nb ub c out kx ax kd
    [] [] p cap n rfl hslot hr h0 h1 (by simpa using hX) (by simp) (by simpa [BoxAddr, LocalAddr] using hax) hrk hp0 hp1
  simpa using h

/-- **`Vec::<T>::set_len(&mut self, n2)`** of a `Vec` that is a whole allocation (a local): `vecSetLen_summary`. -/
theorem vecSetLen_local_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SetLen.Names) (sz : Nat) (hb : SetLen.Body prog ns sz) (hp : SetLen.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Option (Nat × Int)) (cap n n2 : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(vecHdr cap (vecPtr al p) n).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      0 ≤ n2 →
      n2 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(vecHdr cap (vecPtr al p) n2).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n2, x2, 8, .Stack, true, ()⟩])
          acc ({ func := SetLen.Vec_set_len ns sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd p cap n n2 hk hslot hr h0 h1 h2 hX hax hrk hn0 hn1
  subst hk
  have h := vecSetLen_summary o prog gp fp vp ns sz hb hp al pre pre.length r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd
    [] [] p cap n n2 rfl hslot hr h0 h1 h2 (by simpa using hX) (by simp) (by simpa [BoxAddr, LocalAddr] using hax) hrk hn0 hn1
  simpa using h

-- `<T as ConvertVec>::to_vec(s, alloc)` for `T: Copy`: a new `Vec` of capacity `s.len()`, the slice copied into it.
minirust_generic_library ConvertToVec from "rust/vec3.json" fn 285 also 291, 297 uses VecWithCapacityIn, SliceAsPtr,
  VecAsMutPtr, CopyToNonoverlapping, SetLen


/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header (`vecHdr`, `vecPtr`) unfolded to the bytes the executor wrote. -/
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


/-- **`Vec::<T>::with_capacity_in(n, Global)`**, `0 < n`: an empty `Vec` whose buffer is a new live heap allocation
`kn` of `sz * n` uninitialised bytes. -/
theorem vecWithCapacityIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecWithCapacityIn.Names) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)  (hb : VecWithCapacityIn.Body prog ns sz al) (hp : VecWithCapacityIn.Ptrs fp ns) (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 1 0 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (vecPtr al (some (kn, an))) 0).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨Array.replicate (sz * n).toNat .Uninit, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := VecWithCapacityIn.Vec_with_capacity_in ns sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [WithCapacityInner.RawVecInner_with_capacity_in]
  minirust_call_h (withCapacityInner_summary o prog gp fp vp ns.WithCapacityInner h_WithCapacityInner p_WithCapacityInner sz al hsz hsz2 hal n hn0 hn) entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [vecHdr, vecPtr] at ⊢
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · minirust_lookup_close hpost

/-- **`Vec::<T>::with_capacity_in(0, Global)`**: the empty `Vec` without a buffer. -/
theorem vecWithCapacityIn_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecWithCapacityIn.Names) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)  (hb : VecWithCapacityIn.Body prog ns sz al) (hp : VecWithCapacityIn.Ptrs fp ns)  :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 1 0 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr al none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := VecWithCapacityIn.Vec_with_capacity_in ns sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [WithCapacityInner.RawVecInner_with_capacity_in]
  minirust_call2 (withCapacityInner_zero_summary o prog gp fp vp ns.WithCapacityInner h_WithCapacityInner p_WithCapacityInner sz al hsz hsz2 hal) entering 4
  simp only [vecHdr, vecPtr] at ⊢
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<[T]>::as_ptr(&self)`** of the slice of `n` elements `S` at offset `sl.length` of the allocation `ks`: the pointer
to its first element. -/
theorem sliceAsPtr_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceAsPtr.Names) (pt : Ty) (sz al : Nat) (hb : SliceAsPtr.Body prog ns pt sz al) (hp : SliceAsPtr.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (n : Int) (hn : 0 ≤ n)
    (hn2 : sz * n < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      (sa + sl.length) % al = 0 →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks (sa + sl.length)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length) ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceAsPtr.slice_as_ptr ns pt sz al) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out ks sa als kks sl S sr hk hslot hr h0 h1 hS hSl hsl has hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) hn
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<T as ConvertVec>::to_vec(s, Global)`** (`T: Copy`) of the slice of `n > 0` elements `S` at `sp`, offset
`sl.length` of the allocation `ks`: a new `Vec` of capacity and length `n` whose buffer, a new heap allocation `kn`,
holds a copy of `S`. -/
theorem convertToVec_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVec.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : ConvertToVec.Body prog ns pt sz al sz al M) (hp : ConvertToVec.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      (sa + sl.length) % al = 0 →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨S.toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVec.i64_to_vec ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks sl S sr sp hk hslot hr h0 h1 h2 hS hSl hsl has hkr hsp
  subst hk hsp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
  minirust_call_h (vecWithCapacityIn_summary o prog gp fp vp ns.VecWithCapacityIn sz al hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn n hn0 (by omega)) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  have hsplit := CallJunk.split hcj (by simp) hpost (by simpa using hkn)
  clear hcj hpost hkn
  obtain ⟨j₁, j₂, rfl, hkn, hd₁, hd₂⟩ := hsplit
  simp at hkn
  subst hkn
  have hnoheap₁ := CallExit.junk_noHeap hd₁
  have hnoheap₂ := CallExit.junk_noHeap hd₂
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_assoc, List.cons_append] at ⊢
  minirust_store
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.append_assoc, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SliceAsPtr.slice_as_ptr]
  minirust_call2 (sliceAsPtr_summary o prog gp fp vp ns.SliceAsPtr pt sz al h_SliceAsPtr p_SliceAsPtr hsz hal n (by omega) (by omega)) entering 2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  minirust_call_vec (vecAsMutPtr_local_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr al (kd := .Stack) (p := some (pre.length + 15 + j₁.length, an)) (cap := n) (n := 0)) entering 2
  simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
  have hks : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hov : an + sz * n ≤ sa + sl.length ∨ sa + sl.length + sz * n ≤ an := by
    have := hfr.disjoint hS
    simp at this
    omega
  have hloc : LocalAddr an 1 (sz * n).toNat := ⟨by simp, ha1, by omega⟩
  minirust_steps_to [CopyToNonoverlapping.const_ptr_copy_to_nonoverlapping]
  minirust_call2 (copyToNonoverlapping_fresh_summary o prog gp fp vp ns.CopyToNonoverlapping sz al M h_CopyToNonoverlapping p_CopyToNonoverlapping hsz hal n hn0 hM (by omega)) entering 4
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_store
  minirust_steps_to [SetLen.Vec_set_len]
  minirust_call_vec (vecSetLen_local_summary o prog gp fp vp ns.SetLen sz h_SetLen p_SetLen al (kd := .Stack) (p := some (pre.length + 15 + j₁.length, an)) (cap := n) (n := 0)) entering 3
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.append_assoc, List.cons_append, List.nil_append] at ⊢
  minirust_store
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + 15 + j₁.length, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

/-- **`<T as ConvertVec>::to_vec(s, Global)`** (`T: Copy`) of an empty slice at `vecAddr al q`: the empty `Vec`
without a buffer. -/
theorem convertToVec_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVec.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : ConvertToVec.Body prog ns pt sz al sz al M) (hp : ConvertToVec.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      vecAddr al q % al = 0 →
      0 < vecAddr al q →
      vecAddr al q < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr al none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVec.i64_to_vec ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q hk hslot hr h0 h1 h2 hq0 hq1 hq2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  rcases q with _ | ⟨ks, sa⟩
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
    minirust_call2 (vecWithCapacityIn_zero_summary o prog gp fp vp ns.VecWithCapacityIn sz al hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn) entering 3
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
    minirust_call2 (vecWithCapacityIn_zero_summary o prog gp fp vp ns.VecWithCapacityIn sz al hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn) entering 3
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

-- `<[T]>::to_vec_in(&self, alloc)`.
minirust_generic_library ToVecIn from "rust/vec3.json" fn 190 also 198, 205 uses ConvertToVec
-- `<[T]>::to_vec(&self)`.
minirust_generic_library SliceToVec from "rust/vec3.json" fn 74 also 83, 92 uses ToVecIn
-- `<Vec<T> as Clone>::clone(&self)`.
minirust_generic_library VecClone from "rust/vec3.json" fn 75 also 84, 93 uses VecDeref, ToVecIn


/-- **`<[T]>::to_vec_in(&self, Global)`** (`T: Copy`), `n > 0`: `convertToVec_summary`. -/
theorem toVecIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToVecIn.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : ToVecIn.Body prog ns pt sz al sz al M) (hp : ToVecIn.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      (sa + sl.length) % al = 0 →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨S.toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ToVecIn.slice_to_vec_in ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks sl S sr sp hk hslot hr h0 h1 h2 hS hSl hsl has hkr hsp
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ConvertToVec.i64_to_vec]
  minirust_call_h (convertToVec_summary o prog gp fp vp ns.ConvertToVec pt sz al M h_ConvertToVec p_ConvertToVec hsz hsz2 hal n hn0 hn hM) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  (try minirust_store)
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [vecFree_length, List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`<[T]>::to_vec(&self)`** (`T: Copy`), `n > 0`: `convertToVec_summary`. -/
theorem sliceToVec_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceToVec.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : SliceToVec.Body prog ns pt sz al sz al M) (hp : SliceToVec.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      (sa + sl.length) % al = 0 →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨S.toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceToVec.slice_to_vec ns pt sz al sz al M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out ks sa als kks sl S sr sp hk hslot hr h0 h1 hS hSl hsl has hkr hsp
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ToVecIn.slice_to_vec_in]
  minirust_call_h (toVecIn_summary o prog gp fp vp ns.ToVecIn pt sz al M h_ToVecIn p_ToVecIn hsz hsz2 hal n hn0 hn hM) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  (try minirust_store)
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [vecFree_length, List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`<Vec<T> as Clone>::clone(&self)`** (`T: Copy`) of a `Vec` of `n > 0` elements: a new `Vec` of capacity and
length `n` whose buffer, a new heap allocation `kn`, holds a copy of the first `sz * n` bytes of the old one. -/
theorem vecClone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecClone.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : VecClone.Body prog ns pt sz al sz al M) (hp : VecClone.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al) (hsa : sz % al = 0)
    (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (kb : Nat) (ab : Int) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap (some (kb, ab)) d →
      n ≤ cap →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d.take (sz * n).toNat).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecClone.Vec_clone ns pt sz al sz al M) 8 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab cap d hk hslot hr h0 h1 hX hdl hax hrk hB hnc
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  have hB' := hB
  obtain ⟨hc0, hcap, hkb, ⟨hab0, hab1, hab2⟩, hdl'⟩ := hB'
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hkb).1
  have hmc : (sz : Int) * n ≤ sz * cap := Int.mul_le_mul_of_nonneg_left hnc (by omega)
  have hdl2 : (d.length : Int) = sz * cap := by exact_mod_cast hdl'
  have hm : (sz * n).toNat ≤ d.length := by omega
  have hS' : pre[kb]? = some ⟨(([] : Bytes) ++ (d.take (sz * n).toNat) ++ d.drop (sz * n).toNat).toArray, ab, al, .Heap, true, ()⟩ := by
    simpa using hkb
  have hSl' : ((d.take (sz * n).toNat).length : Int) = sz * n := by simp; omega
  have hsl' : (ab + (([] : Bytes).length : Int)) % al = 0 := by simpa using hab0
  have has' : LocalAddr ab 1 (([] : Bytes).length + (d.take (sz * n).toNat).length + (d.drop (sz * n).toNat).length) := by
    simp only [LocalAddr, List.length_nil, List.length_take, List.length_drop]; omega
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecDeref.Vec_deref]
  minirust_call2 (vecDeref_summary o prog gp fp vp ns.VecDeref pt sz al h_VecDeref p_VecDeref hpt hsz hsa hal) entering 2
  simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [ToVecIn.slice_to_vec_in]
  minirust_call_h (toVecIn_summary o prog gp fp vp ns.ToVecIn pt sz al M h_ToVecIn p_ToVecIn hsz hsz2 hal n hn0 hn hM (ks := kb) (sa := ab) (als := al) (kks := .Heap) (sl := []) (S := (d.take (sz * n).toNat)) (sr := d.drop (sz * n).toNat)) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  (try minirust_store)
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [vecFree_length, List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

end MiniRust.Library
