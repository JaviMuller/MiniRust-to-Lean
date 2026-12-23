import MiniRustLean.Library.VecToVec
import MiniRustLean.Library.VecDropAny

/-!
# `<[T]>::to_vec` and `<Vec<T> as Clone>::clone` of an empty slice or `Vec`, for `T: Copy`

The result is the empty `Vec` without a buffer (`convertToVec_zero_summary`, `Library/VecToVec.lean`); no allocation changes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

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

/-- The address of a `Vec`'s buffer pointer, with or without a buffer: aligned, non-null and below `2^64`. -/
theorem VecBuf.addr {sz al : Nat} {A : List Allocation} {cap : Nat} (hal : ElemAlign al) :
    ∀ {p : Option (Nat × Int)} {d : Bytes}, VecBuf sz al A cap p d →
      vecAddr al p % al = 0 ∧ 0 < vecAddr al p ∧ vecAddr al p < 18446744073709551616
  | none, _, _ => by
    have h0 : (0 : Int) < al := by exact_mod_cast hal.pos
    have h1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
    exact ⟨Int.emod_self, h0, by simp only [vecAddr]; omega⟩
  | some (_, a), _, h => by
    obtain ⟨-, -, -, ⟨h0, h1, h2⟩, -⟩ := h
    exact ⟨h0, h1, by simp only [vecAddr]; omega⟩

/-- **`<[T]>::to_vec_in(&self, Global)`** (`T: Copy`) of an empty slice at `vecAddr al q`: the empty `Vec`
without a buffer. -/
theorem toVecIn_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToVecIn.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : ToVecIn.Body prog ns pt sz al sz al M) (hp : ToVecIn.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) :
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
          acc ({ func := ToVecIn.slice_to_vec_in ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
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
    minirust_steps_to [ConvertToVec.i64_to_vec]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => convertToVec_zero_summary o prog gp fp vp ns.ConvertToVec pt sz al M h_ConvertToVec p_ConvertToVec hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out (none) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ConvertToVec.i64_to_vec]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => convertToVec_zero_summary o prog gp fp vp ns.ConvertToVec pt sz al M h_ConvertToVec p_ConvertToVec hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa)) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<[T]>::to_vec(&self)`** (`T: Copy`) of an empty slice at `vecAddr al q`: the empty `Vec`
without a buffer. -/
theorem sliceToVec_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceToVec.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : SliceToVec.Body prog ns pt sz al sz al M) (hp : SliceToVec.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      vecAddr al q % al = 0 →
      0 < vecAddr al q →
      vecAddr al q < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr al none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceToVec.slice_to_vec ns pt sz al sz al M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q hk hslot hr h0 h1 hq0 hq1 hq2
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
    minirust_steps_to [ToVecIn.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn_zero_summary o prog gp fp vp ns.ToVecIn pt sz al M h_ToVecIn p_ToVecIn hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out (none) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ToVecIn.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn_zero_summary o prog gp fp vp ns.ToVecIn pt sz al M h_ToVecIn p_ToVecIn hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa)) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<Vec<T> as Clone>::clone(&self)`** (`T: Copy`) of an empty `Vec`, with or without a buffer: the empty
`Vec` without a buffer. -/
theorem vecClone_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecClone.Names) (pt : Ty) (sz al : Nat) (M : Int)  (hb : VecClone.Body prog ns pt sz al sz al M) (hp : VecClone.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al) (hsa : sz % al = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) 0 ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap p d →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr al none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecClone.Vec_clone ns pt sz al sz al M) 8 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 hX hdl hax hrk hB
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  obtain ⟨hq0, hq1, hq2⟩ := VecBuf.addr hal hB
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecDeref.Vec_deref]
  minirust_call_vec (vecDeref_summary o prog gp fp vp ns.VecDeref pt sz al h_VecDeref p_VecDeref hpt hsz hsa hal (p := p) (n := 0)) entering 2
  rcases p with _ | ⟨ks, sa⟩
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [ToVecIn.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn_zero_summary o prog gp fp vp ns.ToVecIn pt sz al M h_ToVecIn p_ToVecIn hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out (none) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [ToVecIn.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn_zero_summary o prog gp fp vp ns.ToVecIn pt sz al M h_ToVecIn p_ToVecIn hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa)) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
