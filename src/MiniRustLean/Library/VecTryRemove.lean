import MiniRustLean.Library.VecOptionTy
import MiniRustLean.Library.MutPtrAddAt
import MiniRustLean.Library.PtrCopyMem
import MiniRustLean.Library.VecCopyTo
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.VecLayout
import MiniRustLean.Proof.CallMem
import MiniRustLean.Proof.IntVar

/-!
# `Vec::<T>::try_remove`, for every element type

In bounds: `Some` of the element; the elements behind it move one place forward (`ptr::copy`), the length is one less.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `Vec::<T>::try_remove(&mut self, index)`.
minirust_generic_library VecTryRemove from "rust/vec7.json" fn 72 also 84, 114, 134 uses VecLen, VecAsMutPtr, MutPtrAdd, PtrCopy, SetLen

/-- **`Vec::<T>::try_remove(&mut self, i)`**, `i` less than the length: `Some` of the element `v`, whose bytes are `ob`; the elements
behind it move one place forward (`moveBytes`), the length is one less. -/
theorem vecTryRemove_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecTryRemove.Names) (osz oal : Nat) (t0 : Int) (fo : Nat) (ts : List (Nat × IntType × Int)) (dd : Discriminator) (u0 u1 : Int)
    (de : Discriminator) (cs : List ((Int × Int) × Discriminator)) (pt : Ty) (M : Int) (sz al : Nat) (M2 : Int) (hb : VecTryRemove.Body prog ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M al M2) (hp : VecTryRemove.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0) (hosz : 0 < osz) (hosz2 : osz ≤ 9223372036854775807)
    (hoal : ElemAlign oal) (v : Val BasicMemory) (ob : Bytes) (hob : ob.length = osz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr osz oal →
      LocalAddr raddr oal osz →
      LocalAddr x0 oal osz →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      TypedBeside pre kx (some (kb, ab)) pt v ((d.drop (sz * i)).take sz) →
      TypedBeside pre kx (some (kb, ab)) (tryRemoveTy osz oal t0 [(fo, pt)] ts dd u0 u1 de cs) (.Variant 1 (.Tuple [v])) ob →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz al pre cap (some (kb, ab)) d →
      n ≤ cap →
      i < n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(moveBytes d (sz * i + sz) (sz * i) (sz * (n - i - 1))).toArray, ab, al, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) ((n : Int) - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr oal ob.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate osz .Uninit, x0, oal, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecTryRemove.Vec_try_remove ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M al M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 hT hO hX hdl hax hrk hxb hB hnc hin hnM hnM2
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have o0 : (0 : Int) < oal := by exact_mod_cast hoal.pos
  have o1 : (oal : Int) ≤ 8 := by exact_mod_cast hoal.le
  have op := hoal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hoff : ((i : Nat) : Int) * (sz : Nat) = ((sz * i : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hL : ((sz * (n - i - 1) : Nat) : Int) = sz * ((n : Int) - i - 1) := by rw [Int.natCast_mul]; congr 1; omega
  have hnn : sz * i + sz + sz * (n - i - 1) = sz * n := by
    have h : sz * (i + 1 + (n - i - 1)) = sz * n := by congr 1; omega
    rwa [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h
  have hos : sz * n ≤ sz * cap := Nat.mul_le_mul_left sz hnc
  have hoa : sz * i % al = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hdl0 : d.length = sz * cap := hB.length
  obtain ⟨dA, el, dB, hd, hdA, hel0, hel⟩ : ∃ dA el dB, d = dA ++ (el ++ dB) ∧ dA.length = sz * i ∧ el.length = sz ∧
      (d.drop (sz * i)).take sz = el :=
    ⟨d.take (sz * i), (d.drop (sz * i)).take sz, d.drop (sz * i + sz),
      by rw [← List.drop_drop, List.take_append_drop, List.take_append_drop], by simp; omega, by simp; omega, rfl⟩
  rw [hel] at hT
  clear hel hdl0
  subst hel0 hd hob
  have hne : el ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne2 : ob ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT pre rfl (fun _ _ _ => rfl)
  obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := id hB
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hK] at hR
    simp at hR
  generalize hN : (n : Int) = N at *
  have hN0 : 0 ≤ N := by omega
  have hN1 : N < 9223372036854775808 := by omega
  have hNi : (i : Int) < N := by omega
  have hXs : Unit → _ := fun _ => hX
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hel : (ab + (el.length * i : Nat)) % al = 0 := by
    have h : ((el.length * i : Nat) : Int) % al = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, hab.1, h]; simp
  generalize el.length * i = off at *
  subst hdA
  generalize hLd : el.length * (n - i - 1) = L at *
  have hel3 : (ab + (dA.length : Int) + (el.length : Int)) % al = 0 := by
    have h : ((el.length : Nat) : Int) % al = 0 := by exact_mod_cast hsa
    rw [Int.add_emod, hel, h]; simp
  have hlen3 : dA.length + (el.length + dB.length) = el.length * cap := by simpa only [List.length_append] using hdl'
  obtain ⟨d1, hd1⟩ : ∃ x, x = moveBytes (dA ++ (el ++ dB)) (dA.length + el.length) dA.length L := ⟨_, rfl⟩
  have hd1l : d1.length = (dA ++ (el ++ dB)).length := by
    rw [hd1]; exact moveBytes_length (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  have hab1 : LocalAddr ab 1 (dA ++ (el ++ dB)).length := ⟨by omega, hab.2.1, hab.2.2⟩
  have hpa0 : 0 < vecAddr al (some (kb, ab)) := hab.2.1
  have hpa1 : vecAddr al (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; show ab < _; omega
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp (hXs ())).1
  simp only [← hd1] at ⊢
  obtain ⟨m1, hm1⟩ : ∃ m, m = (pre.set kb ⟨d1.toArray, ab, al, .Heap, true, ()⟩).set kx
      ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) (N - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set, List.length_set]
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, List.getElem?_set_ne hrb.symm]
  have hm1f : ∀ j, j ≠ kx → (∀ k a, some (kb, ab) = some (k, a) → j ≠ k) → m1[j]? = pre[j]? := fun j h1 h2 => by
    rw [hm1, List.getElem?_set_ne h1.symm, List.getElem?_set_ne (h2 kb ab rfl).symm]
  obtain ⟨-, -, hchk1, -, -⟩ := hT m1 hlen1 hm1f
  obtain ⟨hdecO, hencO, hchkO, habiO, hretO⟩ := hO m1 hlen1 hm1f
  have hs2 : ∀ L Y, (pre.set kb ⟨d1.toArray, ab, al, .Heap, true, ()⟩ ++ L).set kx Y =
      (pre.set kb ⟨d1.toArray, ab, al, .Heap, true, ()⟩).set kx Y ++ L := fun L Y =>
    List.set_append_left _ _ (by rw [List.length_set]; exact hkxl)
  rw [← hm1]
  have hms : Unit → _ := fun _ => hm1
  have hds : Unit → _ := fun _ => hd1
  clear hm1 hd1 hT hO hm1f
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  have hX2 := hXs ()
  minirust_call2 (vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al) entering 2
  clear hX2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr al) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd el.length h_MutPtrAdd p_MutPtrAdd al hal i dA.length (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAddAt_summary o prog gp fp vp ns.MutPtrAdd el.length h_MutPtrAdd p_MutPtrAdd al hal 1 el.length (by omega) (by omega) hsz2 (by omega) (by omega) dA.length) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [PtrCopy.ptr_copy]
  have hl1 : dA.length + el.length + L ≤ (dA ++ (el ++ dB)).length := by simp only [List.length_append]; omega
  have hl2 : dA.length + L ≤ (dA ++ (el ++ dB)).length := by simp only [List.length_append]; omega
  minirust_call2 (ptrCopy_at o prog gp fp vp ns.PtrCopy M2 el.length al h_PtrCopy p_PtrCopy hsz hal (N - i - 1) (by omega) (by omega) L hL (by omega) (dA.length + el.length) dA.length) entering 4
  have hd1 := hds ()
  simp only [← hd1] at ⊢
  clear hd1
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [SetLen.Vec_set_len]
  have hX2 := hXs ()
  minirust_call2 (vecSetLen_summary o prog gp fp vp ns.SetLen el.length h_SetLen p_SetLen al) entering 3
  clear hX2
  have hm1 := hms ()
  simp only [hs2, ← hm1] at ⊢
  rw [hR] at hR1
  clear hm1 hms hds hB hs2 hXs hX hK
  simp only [← hlen1] at *
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24 then minirust_exit

/-- `vecTryRemove_summary` with the index as an `Int`. -/
theorem vecTryRemove_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecTryRemove.Names) (osz oal : Nat) (t0 : Int) (fo : Nat) (ts : List (Nat × IntType × Int)) (dd : Discriminator) (u0 u1 : Int)
    (de : Discriminator) (cs : List ((Int × Int) × Discriminator)) (pt : Ty) (M : Int) (sz al : Nat) (M2 : Int) (hb : VecTryRemove.Body prog ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M al M2) (hp : VecTryRemove.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0) (hosz : 0 < osz) (hosz2 : osz ≤ 9223372036854775807)
    (hoal : ElemAlign oal) (v : Val BasicMemory) (ob : Bytes) (hob : ob.length = osz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (iI : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr osz oal →
      LocalAddr raddr oal osz →
      LocalAddr x0 oal osz →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      iI = i →
      TypedBeside pre kx (some (kb, ab)) pt v ((d.drop (sz * i)).take sz) →
      TypedBeside pre kx (some (kb, ab)) (tryRemoveTy osz oal t0 [(fo, pt)] ts dd u0 u1 de cs) (.Variant 1 (.Tuple [v])) ob →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz al pre cap (some (kb, ab)) d →
      n ≤ cap →
      i < n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(moveBytes d (sz * i + sz) (sz * i) (sz * (n - i - 1))).toArray, ab, al, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) ((n : Int) - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr oal ob.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate osz .Uninit, x0, oal, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes iI, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecTryRemove.Vec_try_remove ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M al M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i iI d hk hslot hr h0 h1 h2 hiI hT hO hX hdl hax hrk hxb hB hnc hin hnM hnM2
  subst hiI
  exact vecTryRemove_summary o prog gp fp vp ns osz oal t0 fo ts dd u0 u1 de cs pt M sz al M2 hb hp hpt hsz hsz2 hal hsa hosz hosz2 hoal v ob hob
    pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 hT hO hX hdl hax hrk hxb hB hnc hin hnM hnM2

end MiniRust.Library
