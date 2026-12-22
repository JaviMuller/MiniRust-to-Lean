import MiniRustLean.Library.Vec
import MiniRustLean.Proof.BoxPayload

/-!
# `<Vec<T> as Deref>::deref` and `deref_mut`, for every `T`

The slice of a `Vec`: its buffer pointer and its length.
The element type is described by its size `sz` and alignment `al`, the memory of the `Vec` by `vecHdr` and
`VecBuf` (`Proof/VecLayout.lean`). The `Vec` may lie anywhere in an allocation `kx` (`dl` before it, `dr` after
it): a local, a field, a box.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`<Vec<T>>::deref(&self)`**: the slice of the elements. -/
theorem vecDeref_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecDeref.Names)  (pt : Ty) (sz al : Nat) (hb : VecDeref.Body prog ns pt sz al) (hp : VecDeref.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap p d →
      0 ≤ n →
      n ≤ cap →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p ++ (u64Bytes n).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecDeref.Vec_deref ns pt sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap n d hk hslot hr h0 h1 hX hdl hax hrk hB hn0 hnc
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (d.length : Int) = sz * cap := by exact_mod_cast hB.length
  have e4 : (sz : Int) * n ≤ sz * cap := Int.mul_le_mul_of_nonneg_left hnc (by omega)
  have e5 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) hn0
    omega
  have e6 : (sz : Int) * n = n * sz := Int.mul_comm ..
  have e10 : (al : Int) % al = 0 := Int.emod_self
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  have hp0 : 0 < vecAddr al p := by rcases p with _ | ⟨kb, ab⟩ <;> [exact e0; exact hB.2.2.2.1.2.1]
  have hp1 : vecAddr al p < 18446744073709551616 := by
    rcases p with _ | ⟨kb, ab⟩ <;> [(show (al : Int) < _; omega); (have := hB.2.2.2.1.2.2; show ab < _; omega)]
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecAsPtr.Vec_as_ptr]
  minirust_call2 (vecAsPtr_summary o prog gp fp vp ns.VecAsPtr h_VecAsPtr p_VecAsPtr al) entering 2
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<Vec<T>>::deref_mut(&mut self)`**: the slice of the elements. -/
theorem vecDerefMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecDerefMut.Names)  (pt : Ty) (sz al : Nat) (hb : VecDerefMut.Body prog ns pt sz al) (hp : VecDerefMut.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap p d →
      0 ≤ n →
      n ≤ cap →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p ++ (u64Bytes n).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecDerefMut.Vec_deref_mut ns pt sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap n d hk hslot hr h0 h1 hX hdl hax hrk hB hn0 hnc
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (d.length : Int) = sz * cap := by exact_mod_cast hB.length
  have e4 : (sz : Int) * n ≤ sz * cap := Int.mul_le_mul_of_nonneg_left hnc (by omega)
  have e5 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) hn0
    omega
  have e6 : (sz : Int) * n = n * sz := Int.mul_comm ..
  have e10 : (al : Int) % al = 0 := Int.emod_self
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  have hp0 : 0 < vecAddr al p := by rcases p with _ | ⟨kb, ab⟩ <;> [exact e0; exact hB.2.2.2.1.2.1]
  have hp1 : vecAddr al p < 18446744073709551616 := by
    rcases p with _ | ⟨kb, ab⟩ <;> [(show (al : Int) < _; omega); (have := hB.2.2.2.1.2.2; show ab < _; omega)]
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr al) entering 2
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
