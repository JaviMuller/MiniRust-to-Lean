import MiniRustLean.Library.MutPtrAddAt

/-!
# `Vec::<T>::spare_capacity_mut`, for every element type of alignment 8

The places of the buffer behind the elements (`rust/vec11.rs`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

minirust_generic_library SpareCapacity from "rust/vec11.json" fn 273 also 288, 308, 330 uses VecAsMutPtr, RawVecCapacity, MutPtrAdd

/-- **`Vec::<T>::spare_capacity_mut(&mut self)`** of a `Vec` with a buffer: the slice of the `cap - n` places behind its `n` elements. -/
theorem spareCapacity_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SpareCapacity.Names) (pt : Ty) (sz : Nat) (hb : SpareCapacity.Body prog ns pt sz sz) (hp : SpareCapacity.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n ≤ cap →
      sz % 8 = 0 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + (sz * n : Nat)) ++ (u64Bytes ((cap : Int) - n)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := SpareCapacity.Vec_spare_capacity_mut ns pt sz sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n d hk hslot hr h0 h1 hX hdl hax hrk hB hnc hsa
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := hB
  have hos : sz * n ≤ sz * cap := Nat.mul_le_mul_left sz hnc
  have hc2 : cap ≤ 9223372036854775807 := Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hc1
  have hoff : ((n : Nat) : Int) * (sz : Nat) = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hrs : (sz : Int) * ((cap : Int) - n) = ((sz * cap : Nat) : Int) - ((sz * n : Nat) : Int) := by push_cast; rw [Int.mul_sub]
  have hrs' : ((cap : Int) - n) * (sz : Int) = ((sz * cap : Nat) : Int) - ((sz * n : Nat) : Int) := by rw [← hrs]; exact Int.mul_comm ..
  have hoa : ((sz * n : Nat) : Int) % 8 = 0 := by
    have : sz * n % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
    omega
  obtain ⟨hab1, hab2, hab3⟩ := id hab
  have hva : vecAddr 8 (some (kb, ab)) < 18446744073709551616 := by show ab < _; omega
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ ((u64Bytes n).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr, vecPtr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes n).toList ++ dr).length) := by
    have : ((u64Bytes n).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hXs : Unit → _ := fun _ => hX
  have hXs2 : Unit → _ := fun _ => hX2
  clear hX2
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  generalize hoffd : sz * n = off at *
  generalize hcd : sz * cap = cb at *
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd sz h_MutPtrAdd p_MutPtrAdd 8 hal n off (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [RawVecCapacity.RawVec_capacity]
  have hX2 := hXs2 ()
  minirust_call2 (rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity sz hsz hsz2 h_RawVecCapacity p_RawVecCapacity (ptrBytes kb ab) rfl) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_facts
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`Vec::<T>::spare_capacity_mut(&mut self)`** of a `Vec` without a buffer: the empty slice. -/
theorem spareCapacity_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SpareCapacity.Names) (pt : Ty) (sz : Nat) (hb : SpareCapacity.Body prog ns pt sz sz) (hp : SpareCapacity.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr 0 (vecPtr 8 none) 0 ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr 8 none ++ (u64Bytes 0).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := SpareCapacity.Vec_spare_capacity_mut ns pt sz sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr h0 h1 hX hdl hax hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes ((0 : Nat) : Int)).toList ++ vecPtr 8 none ++ ((u64Bytes 0).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes 0).toList ++ dr).length) := by
    have : ((u64Bytes 0).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hva : 0 < vecAddr 8 none := by simp [vecAddr]
  have hva' : vecAddr 8 none < 18446744073709551616 := by simp [vecAddr]
  have hXs : Unit → _ := fun _ => hX
  have hXs2 : Unit → _ := fun _ => hX2
  clear hX2
  simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8 (p := none)) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, vecAddr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [RawVecCapacity.RawVec_capacity]
  have hX2 := hXs2 ()
  minirust_call2 (rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity sz hsz hsz2 h_RawVecCapacity p_RawVecCapacity (vecPtr 8 none) rfl (cap := 0)) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, vecAddr, u64Bytes, ptrBytes] at ⊢
  minirust_facts
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
