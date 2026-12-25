import MiniRustStd.Bundles.Vec
import MiniRustTools.Types.TypedAt
import MiniRustTools.Types.VecLayout

/-!
# `Vec::as_ptr` and `<Vec<T> as Deref>::deref` of a `Vec` in an allocation of any alignment

`vecAsPtr_summary` and `vecDeref_summary` for a `Vec` that lies at an address divisible by 8 in an allocation `kx` whose own
alignment `xal` is not restricted: a field of a structure, an element of a buffer.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`RawVec::<T>::ptr(&self)`**: the buffer's pointer. -/
theorem rawVecPtr_at_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecPtr.Names)  (hb : RawVecPtr.Body prog ns) (hp : RawVecPtr.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (xal : Nat) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, xal, kd, true, ()⟩ →
      (ax + dl.length) % 8 = 0 →
      LocalAddr ax 1 (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RawVecPtr.RawVec_ptr ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax xal kd dl dr p cap n hk hslot hr h0 h1 hX hdl hax hrk hp0 hp1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_run 24 then minirust_return

/-- **`Vec::<T>::as_ptr(&self)`**: the buffer's pointer. -/
theorem vecAsPtr_at_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecAsPtr.Names)  (hb : VecAsPtr.Body prog ns) (hp : VecAsPtr.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (xal : Nat) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, xal, kd, true, ()⟩ →
      (ax + dl.length) % 8 = 0 →
      LocalAddr ax 1 (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecAsPtr.Vec_as_ptr ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax xal kd dl dr p cap n hk hslot hr h0 h1 hX hdl hax hrk hp0 hp1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RawVecPtr.RawVec_ptr]
  minirust_call' (rawVecPtr_at_summary o prog gp fp vp ns.RawVecPtr h_RawVecPtr p_RawVecPtr al) entering 2
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [soloMachine, vecPtr, vecAddr, u64Bytes, ptrBytes] at *
    minirust_run 24 then minirust_return

/-- **`<Vec<T>>::deref(&self)`**: the slice of the elements. -/
theorem vecDeref_at_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecDeref.Names)  (pt : Ty) (sz al : Nat) (hb : VecDeref.Body prog ns pt sz al) (hp : VecDeref.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (xal : Nat) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, xal, kd, true, ()⟩ →
      (ax + dl.length) % 8 = 0 →
      LocalAddr ax 1 (dl.length + 24 + dr.length) →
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
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax xal kd dl dr p cap n d hk hslot hr h0 h1 hX hdl hax hrk hB hn0 hnc
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) * cap ≤ I64_MAX := by exact_mod_cast hB.le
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
  have hp1 : vecAddr al p < U64_MOD := by
    rcases p with _ | ⟨kb, ab⟩ <;> [(show (al : Int) < _; omega); (have := hB.2.2.2.1.2.2; show ab < _; omega)]
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecAsPtr.Vec_as_ptr]
  minirust_call2 (vecAsPtr_at_summary o prog gp fp vp ns.VecAsPtr h_VecAsPtr p_VecAsPtr al) entering 2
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
