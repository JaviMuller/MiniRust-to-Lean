import MiniRustLean.Library.BundlesExtend
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Library.VecExtendGrow
import MiniRustLean.Library.CopyFromSlice
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.ClosureCall
import MiniRustLean.Library.IntoIterParts

/-!
# `<Vec<T> as IntoIterator>::into_iter`

The iterator that owns the buffer of the `Vec`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- The callee's return: the machine without unfolding anything, then the dead allocations. -/
local macro "fold_exit" : tactic => `(tactic| (
    first
      | minirust_exit
      | (refine Reaches.here (M := BasicMemory) ?_
         unfold CallExit
         try simp only [List.append_assoc]
         refine ⟨?_, ?_, ?_, ?hj, ?heq⟩
         case heq => first | rfl | (congr 1 <;> rfl)
         case hj => minirust_junk_parts)))

theorem emod_top_byte_cap (cap : Int) (h0 : 0 ≤ cap) (h1 : cap ≤ 9223372036854775807) : cap.toNat / 72057594037927936 % 256 = cap.toNat / 72057594037927936 :=
  Nat.mod_eq_of_lt (by omega)

/-- `into_iter` step: `<ManuallyDrop<Vec<T>> as Deref>::deref`. -/
theorem vecIntoIterOwned_deref (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIntoIterOwned.Names) (sz al : Nat) (M : Int) (hb : VecIntoIterOwned.Body prog ns sz M) (hp : VecIntoIterOwned.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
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
      BoxAddr ax 24 →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kx ax).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIntoIterOwned.ManuallyDrop_deref ns sz M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd p cap n hk hslot hr h0 h1 hX hax hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_run 24 then (fold_exit)

/-- `into_iter` step: `Vec::allocator`, a reference to the zero-sized field behind the pointer. -/
theorem vecIntoIterOwned_allocator (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIntoIterOwned.Names) (sz al : Nat) (M : Int) (hb : VecIntoIterOwned.Body prog ns sz M) (hp : VecIntoIterOwned.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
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
      BoxAddr ax 24 →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kx (ax + 16)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIntoIterOwned.Vec_allocator ns sz M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd p cap n hk hslot hr h0 h1 hX hax hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_run 24 then (fold_exit)

/-- `into_iter` step: `RawVec::non_null`. -/
theorem vecIntoIterOwned_nonNull (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIntoIterOwned.Names) (sz al : Nat) (M : Int) (hb : VecIntoIterOwned.Body prog ns sz M) (hp : VecIntoIterOwned.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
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
      BoxAddr ax 24 →
      kx ≠ r →
      0 < vecAddr al p → vecAddr al p < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIntoIterOwned.RawVec_non_null ns sz M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd p cap n hk hslot hr h0 h1 hX hax hrk hp0 hp1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_run 24 then (fold_exit)

/-- `into_iter` step: `RawVec::capacity`. -/
theorem vecIntoIterOwned_capacity (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIntoIterOwned.Names) (sz al : Nat) (M : Int) (hb : VecIntoIterOwned.Body prog ns sz M) (hp : VecIntoIterOwned.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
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
      BoxAddr ax 24 →
      kx ≠ r →
      0 ≤ cap → cap ≤ 9223372036854775807 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes cap) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIntoIterOwned.RawVec_capacity ns sz M) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd p cap n hk hslot hr h0 h1 hX hax hrk hc0 hc1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [emod_top_byte_cap cap (by omega) (by omega)] at ⊢); fold_exit)

/-- **`<Vec<T> as IntoIterator>::into_iter(self)`**: the iterator takes over the buffer; the memory does not change. -/
theorem vecIntoIterOwned_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIntoIterOwned.Names) (sz al : Nat) (M : Int) (hb : VecIntoIterOwned.Body prog ns sz M) (hp : VecIntoIterOwned.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (p : Option (Nat × Int)) (cap n : Nat) (d : Bytes),
      p = none →
      pre.length = k →
      RetSlot pre r raddr 32 8 →
      LocalAddr raddr 8 32 →
      LocalAddr x0 8 32 →
      LocalAddr x1 8 24 →
      VecBuf sz al pre cap p d →
      n ≤ cap →
      (n : Int) ≤ M →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (intoIterV sz al p cap n).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr cap (vecPtr al p) n).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIntoIterOwned.Vec_into_iter ns sz M) 21 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out p cap n d hpc hk hslot hr h0 h1 hB hnc hnM
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hrl, hR, hR'⟩ := RetSlot.elim32 hslot
  have hB0 := hB
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have e2 : sz * cap ≤ 9223372036854775807 := hB.le
  have e3 : d.length = sz * cap := hB.length
  have e7 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) e2
  have e4 : sz * n ≤ sz * cap := Nat.mul_le_mul_left sz hnc
  have e5 : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have e6 : (n : Int) * (sz : Int) = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have e6' : (sz : Int) * (n : Int) = ((sz * n : Nat) : Int) := by push_cast; rfl
  have e10 : (al : Int) % al = 0 := Int.emod_self
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none ((0 : Nat) : Int) ((0 : Nat) : Int)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.Vec_allocator]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_allocator o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none ((0 : Nat) : Int) ((0 : Nat) : Int)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none ((0 : Nat) : Int) ((0 : Nat) : Int)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.RawVec_non_null]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd g1 g2 g3 g4 g5 g6 g7 g8 => vecIntoIterOwned_nonNull o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none ((0 : Nat) : Int) ((0 : Nat) : Int) g1 g2 g3 g4 g5 g6 g7 g8 (by simp only [vecAddr]; omega) (by simp only [vecAddr]; omega)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none ((0 : Nat) : Int) ((0 : Nat) : Int)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd a1 a2 a3 a4 a5 a6 a7 a8 a9 => vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd [] [] none ((0 : Nat) : Int) ((0 : Nat) : Int) a1 a2 a3 a4 a5 a6 a7 a8 a9 (by omega) (by omega) (by omega)
    (try simp only [vecHdr, vecPtr, vecPtrAt, List.length_nil, Int.natCast_zero, u64Bytes_align hal, u64Bytes_zero] at hC)
    simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none ((0 : Nat) : Int) ((0 : Nat) : Int)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.RawVec_capacity]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd g1 g2 g3 g4 g5 g6 g7 g8 => vecIntoIterOwned_capacity o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none ((0 : Nat) : Int) ((0 : Nat) : Int) g1 g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_run 24 then ((try simp only [e6] at ⊢); fold_exit)
  · cases hpc

/-- **`<Vec<T> as IntoIterator>::into_iter(self)`**: the iterator takes over the buffer; the memory does not change. -/
theorem vecIntoIterOwned_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIntoIterOwned.Names) (sz al : Nat) (M : Int) (hb : VecIntoIterOwned.Body prog ns sz M) (hp : VecIntoIterOwned.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (p : Option (Nat × Int)) (cap n : Nat) (d : Bytes),
      p ≠ none →
      pre.length = k →
      RetSlot pre r raddr 32 8 →
      LocalAddr raddr 8 32 →
      LocalAddr x0 8 32 →
      LocalAddr x1 8 24 →
      VecBuf sz al pre cap p d →
      n ≤ cap →
      (n : Int) ≤ M →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (intoIterV sz al p cap n).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr cap (vecPtr al p) n).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIntoIterOwned.Vec_into_iter ns sz M) 21 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out p cap n d hpc hk hslot hr h0 h1 hB hnc hnM
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hrl, hR, hR'⟩ := RetSlot.elim32 hslot
  have hB0 := hB
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have e2 : sz * cap ≤ 9223372036854775807 := hB.le
  have e3 : d.length = sz * cap := hB.length
  have e7 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) e2
  have e4 : sz * n ≤ sz * cap := Nat.mul_le_mul_left sz hnc
  have e5 : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have e6 : (n : Int) * (sz : Int) = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have e6' : (sz : Int) * (n : Int) = ((sz * n : Nat) : Int) := by push_cast; rfl
  have e10 : (al : Int) % al = 0 := Int.emod_self
  rcases p with _ | ⟨kb, ab⟩
  · exact absurd rfl hpc
  · obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (kb, ab)) (cap : Int) (n : Int)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.Vec_allocator]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_allocator o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (kb, ab)) (cap : Int) (n : Int)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (kb, ab)) (cap : Int) (n : Int)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.RawVec_non_null]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd g1 g2 g3 g4 g5 g6 g7 g8 => vecIntoIterOwned_nonNull o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (kb, ab)) (cap : Int) (n : Int) g1 g2 g3 g4 g5 g6 g7 g8 (by simp only [vecAddr]; omega) (by simp only [vecAddr]; omega)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (kb, ab)) (cap : Int) (n : Int)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd a1 a2 a3 a4 a5 a6 a7 a8 a9 => vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd [] [] (some (kb, ab)) (cap : Int) (n : Int) a1 a2 a3 a4 a5 a6 a7 a8 a9 (by omega) (by omega) (by omega)
    (try simp only [vecHdr, vecPtr, vecPtrAt, List.length_nil, Int.natCast_zero, u64Bytes_align hal, u64Bytes_zero] at hC)
    simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.ManuallyDrop_deref]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => vecIntoIterOwned_deref o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (kb, ab)) (cap : Int) (n : Int)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [VecIntoIterOwned.RawVec_capacity]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd g1 g2 g3 g4 g5 g6 g7 g8 => vecIntoIterOwned_capacity o prog gp fp vp ns sz al M hb0 hp0 hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (kb, ab)) (cap : Int) (n : Int) g1 g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_run 24 then ((try simp only [e6] at ⊢); fold_exit)

/-- **`<Vec<T> as IntoIterator>::into_iter(self)`**: the iterator takes over the buffer; the memory does not change. -/
theorem vecIntoIterOwned_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIntoIterOwned.Names) (sz al : Nat) (M : Int) (hb : VecIntoIterOwned.Body prog ns sz M) (hp : VecIntoIterOwned.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (p : Option (Nat × Int)) (cap n : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 32 8 →
      LocalAddr raddr 8 32 →
      LocalAddr x0 8 32 →
      LocalAddr x1 8 24 →
      VecBuf sz al pre cap p d →
      n ≤ cap →
      (n : Int) ≤ M →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (intoIterV sz al p cap n).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr cap (vecPtr al p) n).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIntoIterOwned.Vec_into_iter ns sz M) 21 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out p cap n d
  by_cases h : p = none
  · exact vecIntoIterOwned_none o prog gp fp vp ns sz al M hb hp hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out p cap n d h
  · exact vecIntoIterOwned_some o prog gp fp vp ns sz al M hb hp hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out p cap n d h

end MiniRust.Library
