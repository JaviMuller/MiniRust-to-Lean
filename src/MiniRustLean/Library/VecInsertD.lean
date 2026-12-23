import MiniRustLean.Library.VecInsert
import MiniRustLean.Library.MutPtrAddAt
import MiniRustLean.Library.PtrCopyMem
import MiniRustLean.Library.VecPush
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.VecLayout
import MiniRustLean.Proof.CallMem
import MiniRustLean.Proof.IntVar

/-!
# `Vec::<T>::insert`, for element types that own memory

With spare capacity: the elements from the position on move one place (`ptr::copy`), then the new one is written.
`insertBytes d a L pl` are the bytes of the buffer after it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `Vec::<T>::insert_mut(&mut self, index, element)`.
minirust_generic_library VecInsertMutD from "rust/vec9.json" fn 55 also 65, 72, 78 uses VecLen, RawVecCapacity, RawVecGrowOne, VecAsMutPtr, MutPtrAdd, PtrCopy, PtrWrite, SetLen leaving 106, 14
-- `Vec::<T>::insert(&mut self, index, element)`.
minirust_generic_library VecInsertD from "rust/vec9.json" fn 17 also 24, 31, 37 uses VecInsertMutD

/-- **`Vec::<T>::insert_mut(&mut self, i, x)`**, `i < n`, with spare capacity. -/
theorem vecInsertMutD_lt (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecInsertMutD.Names) (pt : Ty) (sz : Nat) (M M2 : Int) (hb : VecInsertMutD.Body prog ns pt sz M sz 8 M2) (hp : VecInsertMutD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
     (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 sz →
      TypedBeside pre kx (some (kb, ab)) pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n < cap →
      i < n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(insertBytes d (sz * i) (sz * (n - i)) pl).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (ptrBytes kb (ab + (sz * i : Nat))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := VecInsertMutD.Vec_insert_mut ns pt sz M sz 8 M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨21⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 h3 hTB hX hdl hax hrk hxb hB hnc hin2 hnM hnM2
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hin : i ≤ n := by omega
  simp only [insertBytes] at ⊢
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hoff : ((i : Nat) : Int) * (sz : Nat) = ((sz * i : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hL : ((sz * (n - i) : Nat) : Int) = sz * ((n : Int) - i) := by rw [Int.natCast_mul, Int.natCast_sub hin]
  have hnn : sz * i + sz * (n - i) = sz * n := by rw [← Nat.mul_add]; congr 1; omega
  have hos : sz * n + sz ≤ sz * cap := by
    have := Nat.mul_le_mul_left sz (show n + 1 ≤ cap by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hoa : sz * i % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ ((u64Bytes n).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr, vecPtr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes n).toList ++ dr).length) := by
    have : ((u64Bytes n).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT := hTB.self
  have hT0 := hT
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := id hB
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hK] at hR
    simp at hR
  generalize hN : (n : Int) = N at *
  have hN0 : 0 ≤ N := by omega
  have hN1 : N < 18446744073709551616 := by omega
  have hNi : (i : Int) ≤ N := by omega
  have hXs : Unit → _ := fun _ => hX
  have hXs2 : Unit → _ := fun _ => hX2
  clear hX2
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hel : (ab + (pl.length * i : Nat)) % 8 = 0 := by
    have h : ((pl.length * i : Nat) : Int) % 8 = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, show ab % 8 = 0 from hab.1, h]; simp
  generalize hoffd : pl.length * i = off at *
  generalize hLd : pl.length * (n - i) = L at *
  have hpa0 : 0 < vecAddr 8 (some (kb, ab)) := hab.2.1
  have hpa1 : vecAddr 8 (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; show ab < _; omega
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  have hX2 := hXs ()
  minirust_call2 (vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen 8) entering 2
  clear hX2
  simp only [soloMachine, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [RawVecCapacity.RawVec_capacity]
  have hX2 := hXs2 ()
  minirust_call2 (rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity pl.length hsz hsz2 h_RawVecCapacity p_RawVecCapacity (ptrBytes kb ab) rfl) entering 2
  clear hX2
  simp only [soloMachine, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd pl.length h_MutPtrAdd p_MutPtrAdd 8 hal i off (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  have hlt : (i : Int) < N := by omega
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAddAt_summary o prog gp fp vp ns.MutPtrAdd pl.length h_MutPtrAdd p_MutPtrAdd 8 hal 1 pl.length (by omega) (by omega) hsz2 (by omega) (by omega) off) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [PtrCopy.ptr_copy]
  have hl1 : off + L ≤ d.length := by omega
  have hl2 : (off + pl.length) + L ≤ d.length := by omega
  have hel2 : (ab + ((off + pl.length : Nat) : Int)) % 8 = 0 := by
    have h : ((pl.length : Nat) : Int) % 8 = 0 := by exact_mod_cast hsa
    push_cast; rw [← Int.add_assoc, Int.add_emod, hel, h]; simp
  have hel3 : (ab + (off : Int) + (pl.length : Int)) % 8 = 0 := by rw [← hel2]; push_cast; rw [Int.add_assoc]
  minirust_call2 (ptrCopy_at o prog gp fp vp ns.PtrCopy M2 pl.length 8 h_PtrCopy p_PtrCopy hsz hal (N - i) (by omega) (by omega) L hL (by omega) off (off + pl.length)) entering 4
  -- the memory with the elements moved gets a name: `v` is typed there too (`TypedBeside`)
  obtain ⟨d1, hd1⟩ : ∃ x, x = moveBytes d off (off + pl.length) L := ⟨_, rfl⟩
  have hd1l : d1.length = d.length := by rw [hd1]; exact moveBytes_length hl1 hl2
  simp only [← hd1] at ⊢
  obtain ⟨m1, hm1⟩ : ∃ m, m = pre.set kb ⟨d1.toArray, ab, 8, .Heap, true, ()⟩ := ⟨_, rfl⟩
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set]
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrb.symm]
  have hX1 : m1[kx]? = pre[kx]? := by rw [hm1, List.getElem?_set_ne hxb.symm]
  have hK1 : m1[kb]? = some ⟨d1.toArray, ab, 8, .Heap, true, ()⟩ := by rw [hm1, List.getElem?_set_self hkbl]
  have hTm := hTB m1 hlen1 fun j h1 h2 => by rw [hm1, List.getElem?_set_ne (h2 kb ab rfl).symm]
  have hs1 : ∀ B, pre.set kb B = m1.set kb B := fun B => by rw [hm1, List.set_set]
  have hsP : ∀ L X, (pre ++ L).set kb X = pre.set kb X ++ L := fun L X => List.set_append_left _ _ hkbl
  simp only [hsP] at ⊢
  simp only [← hm1] at ⊢
  simp only [hs1] at ⊢
  rw [hR] at hR1
  have hXs1 : Unit → _ := fun _ => hX1.trans (hXs ())
  rw [hX] at hX1
  obtain ⟨-, -, hchk1, -, -⟩ := id hTm
  have hab' : LocalAddr ab 8 d1.length := by rw [hd1l]; exact hab
  clear hm1 hd1 hT0 hTB hB hK hR hX hs1 hchk
  simp only [← hlen1] at *
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  minirust_call2 (ptrWrite_summary o prog gp fp vp ns.PtrWrite pt h_PtrWrite p_PtrWrite pl.length 8 hpt0 hsz hsz2 hal v pl rfl off) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [SetLen.Vec_set_len]
  have hX2 := hXs1 ()
  minirust_call2 (vecSetLen_summary o prog gp fp vp ns.SetLen pl.length h_SetLen p_SetLen 8) entering 3
  clear hX2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24
  minirust_exit

/-- **`Vec::<T>::insert_mut(&mut self, i, x)`**, `i = n`, with spare capacity. -/
theorem vecInsertMutD_eq (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecInsertMutD.Names) (pt : Ty) (sz : Nat) (M M2 : Int) (hb : VecInsertMutD.Body prog ns pt sz M sz 8 M2) (hp : VecInsertMutD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
     (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 sz →
      TypedBeside pre kx (some (kb, ab)) pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n < cap →
      i = n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(insertBytes d (sz * i) (sz * (n - i)) pl).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (ptrBytes kb (ab + (sz * i : Nat))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := VecInsertMutD.Vec_insert_mut ns pt sz M sz 8 M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨21⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 h3 hTB hX hdl hax hrk hxb hB hnc hin2 hnM hnM2
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  obtain rfl : n = i := hin2.symm
  have hin : n ≤ n := Nat.le_refl n
  simp only [insertBytes, Nat.sub_self, Nat.mul_zero, moveBytes_zero] at ⊢
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hoff : ((n : Nat) : Int) * (sz : Nat) = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hL : ((sz * (n - n) : Nat) : Int) = sz * ((n : Int) - n) := by rw [Int.natCast_mul, Int.natCast_sub hin]
  have hnn : sz * n + sz * (n - n) = sz * n := by rw [← Nat.mul_add]; congr 1; omega
  have hos : sz * n + sz ≤ sz * cap := by
    have := Nat.mul_le_mul_left sz (show n + 1 ≤ cap by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hoa : sz * n % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ ((u64Bytes n).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr, vecPtr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes n).toList ++ dr).length) := by
    have : ((u64Bytes n).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT := hTB.self
  have hT0 := hT
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := id hB
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hK] at hR
    simp at hR
  generalize hN : (n : Int) = N at *
  have hN0 : 0 ≤ N := by omega
  have hN1 : N < 18446744073709551616 := by omega
  have hNi : (n : Int) ≤ N := by omega
  have hXs : Unit → _ := fun _ => hX
  have hXs2 : Unit → _ := fun _ => hX2
  clear hX2
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hel : (ab + (pl.length * n : Nat)) % 8 = 0 := by
    have h : ((pl.length * n : Nat) : Int) % 8 = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, show ab % 8 = 0 from hab.1, h]; simp
  generalize hoffd : pl.length * n = off at *
  clear hL
  have hpa0 : 0 < vecAddr 8 (some (kb, ab)) := hab.2.1
  have hpa1 : vecAddr 8 (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; show ab < _; omega
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  have hX2 := hXs ()
  minirust_call2 (vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen 8) entering 2
  clear hX2
  simp only [soloMachine, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [RawVecCapacity.RawVec_capacity]
  have hX2 := hXs2 ()
  minirust_call2 (rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity pl.length hsz hsz2 h_RawVecCapacity p_RawVecCapacity (ptrBytes kb ab) rfl) entering 2
  clear hX2
  simp only [soloMachine, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd pl.length h_MutPtrAdd p_MutPtrAdd 8 hal N off (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  minirust_call2 (ptrWrite_summary o prog gp fp vp ns.PtrWrite pt h_PtrWrite p_PtrWrite pl.length 8 hpt0 hsz hsz2 hal v pl rfl off) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [SetLen.Vec_set_len]
  have hX2 := hXs ()
  minirust_call2 (vecSetLen_summary o prog gp fp vp ns.SetLen pl.length h_SetLen p_SetLen 8) entering 3
  clear hX2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24
  minirust_exit

/-- **`Vec::<T>::insert_mut(&mut self, i, x)`**, `i` at most the length, with spare capacity: `x` at position `i`, the elements
from there one place further; the result is the pointer to the new element. -/
theorem vecInsertMutD_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecInsertMutD.Names) (pt : Ty) (sz : Nat) (M M2 : Int) (hb : VecInsertMutD.Body prog ns pt sz M sz 8 M2) (hp : VecInsertMutD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
     (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 sz →
      TypedBeside pre kx (some (kb, ab)) pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n < cap →
      i ≤ n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(insertBytes d (sz * i) (sz * (n - i)) pl).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (ptrBytes kb (ab + (sz * i : Nat))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := VecInsertMutD.Vec_insert_mut ns pt sz M sz 8 M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨21⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 h3 hT hX hdl hax hrk hxb hB hnc hin hnM hnM2
  rcases Nat.lt_or_eq_of_le hin with hlt | heq
  · exact vecInsertMutD_lt o prog gp fp vp ns pt sz M M2 hb hp hpt hsz hsz2 v pl hl hsa pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out
      kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 h3 hT hX hdl hax hrk hxb hB hnc hlt hnM hnM2
  · exact vecInsertMutD_eq o prog gp fp vp ns pt sz M M2 hb hp hpt hsz hsz2 v pl hl hsa pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out
      kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 h3 hT hX hdl hax hrk hxb hB hnc heq hnM hnM2

/-- `vecInsertMutD_summary` with the index as an `Int`. -/
theorem vecInsertMutD_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecInsertMutD.Names) (pt : Ty) (sz : Nat) (M M2 : Int) (hb : VecInsertMutD.Body prog ns pt sz M sz 8 M2) (hp : VecInsertMutD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
     (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (iI : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 sz →
      iI = i →
      TypedBeside pre kx (some (kb, ab)) pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n < cap →
      i ≤ n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(insertBytes d (sz * i) (sz * (n - i)) pl).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (ptrBytes kb (ab + (sz * i : Nat))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes iI, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := VecInsertMutD.Vec_insert_mut ns pt sz M sz 8 M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨21⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i iI d hk hslot hr h0 h1 h2 h3 hiI hT hX hdl hax hrk hxb hB hnc hin hnM hnM2
  subst hiI
  exact vecInsertMutD_summary o prog gp fp vp ns pt sz M M2 hb hp hpt hsz hsz2 v pl hl hsa pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out
      kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 h3 hT hX hdl hax hrk hxb hB hnc hin hnM hnM2

/-- **`Vec::<T>::insert(&mut self, i, x)`**, `i` at most the length, with spare capacity: the argument's bytes `pl` (the value `v`
of type `pt`) at position `i`, the elements from there one place further, the length one more. -/
theorem vecInsertD_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecInsertD.Names) (pt : Ty) (sz : Nat) (M M2 : Int) (hb : VecInsertD.Body prog ns pt sz M sz 8 M2) (hp : VecInsertD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
     (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (iI : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 sz →
      iI = i →
      TypedBeside pre kx (some (kb, ab)) pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n < cap →
      i ≤ n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(insertBytes d (sz * i) (sz * (n - i)) pl).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes iI, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := VecInsertD.Vec_insert ns pt sz M sz 8 M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i iI d hk hslot hr h0 h1 h2 h3 hiI hTB hX hdl hax hrk hxb hB hnc hin hnM hnM2
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hT := hTB.self
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hi64 : iI < 9223372036854775808 := by omega
  have hi0 : 0 ≤ iI := by omega
  have hiIs : Unit → iI = i := fun _ => hiI
  clear hiI
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT0 := hT
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hrb : r ≠ kb := hB.ne_slot hslot kb ab rfl
  have hXs : Unit → _ := fun _ => hX
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have hab := hB.2.2.2.1
  have hdl' := hB.2.2.2.2
  obtain ⟨m1, hm1⟩ : ∃ m, m = ((pre.set kb ⟨(insertBytes d (pl.length * i) (pl.length * (n - i)) pl).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) := ⟨_, rfl⟩
  rw [← hm1]
  have hms : Unit → _ := fun _ => hm1
  clear hm1
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecInsertMutD.Vec_insert_mut]
  clear hX
  have hX := hXs ()
  have hiI := hiIs ()
  minirust_call2 (vecInsertMutD_at o prog gp fp vp ns.VecInsertMutD pt pl.length M M2 h_VecInsertMutD p_VecInsertMutD hpt0 hsz hsz2 v pl rfl hsa) entering 4
  clear hX hiI
  have hkxl := (List.getElem?_eq_some_iff.mp (hXs ())).1
  have hs1 : ∀ L X, (pre ++ L).set kb X = pre.set kb X ++ L := fun L X => List.set_append_left _ _ hkbl
  have hs2 : ∀ L X Y, (pre.set kb Y ++ L).set kx X = (pre.set kb Y).set kx X ++ L := fun L X Y =>
    List.set_append_left _ _ (by rw [List.length_set]; exact hkxl)
  have hm1 := hms ()
  simp only [hs1, hs2, ← hm1] at ⊢
  have hos : pl.length * n + pl.length ≤ pl.length * cap := by
    have := Nat.mul_le_mul_left pl.length (show n + 1 ≤ cap by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hnn : pl.length * i + pl.length * (n - i) = pl.length * n := by rw [← Nat.mul_add]; congr 1; omega
  have hoi : pl.length * i + pl.length ≤ d.length := by omega
  have hel : (ab + (pl.length * i : Nat)) % 8 = 0 := by
    have h : ((pl.length * i : Nat) : Int) % 8 = 0 := by exact_mod_cast (by rw [Nat.mul_mod, hsa]; simp : pl.length * i % 8 = 0)
    rw [Int.add_emod, show ab % 8 = 0 from hab.1, h]; simp
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, List.getElem?_set_ne hrb.symm]
  have hK1 : m1[kb]? = some ⟨(insertBytes d (pl.length * i) (pl.length * (n - i)) pl).toArray, ab, 8, .Heap, true, ()⟩ := by
    rw [hm1, List.getElem?_set_ne hxb, List.getElem?_set_self hkbl]
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set, List.length_set]
  have hd1 : (insertBytes d (pl.length * i) (pl.length * (n - i)) pl).length = d.length :=
    insertBytes_length (by omega)
  generalize insertBytes d (pl.length * i) (pl.length * (n - i)) pl = d1 at *
  rw [hR] at hR1
  generalize pl.length * i = off at *
  clear hm1 hms hB hs1 hs2 hT0 hXs
  simp only [← hlen1] at *
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  have hsr : m1.set r ⟨#[], raddr, 1, .Stack, true, ()⟩ = m1 := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hR1
    rw [← h2]; exact List.set_getElem_self h1
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [hsr]
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      true_and]
    repeat' apply And.intro
    all_goals assumption)

end MiniRust.Library
