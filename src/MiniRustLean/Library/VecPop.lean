import MiniRustLean.Library.VecOptionTy
import MiniRustLean.Library.VecPush
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.VecLayout
import MiniRustLean.Proof.CallMem
import MiniRustLean.Proof.IntVar

/-!
# `Vec::<T>::pop`, for every element type

`Some` of the last element, or `None` of an empty vector. The bytes of the result are an argument, with `TypedBytes`
(`Proof/TypedCopy.lean`) for the `Option<T>`: the layout of `T` decides between a tag and a niche.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `Vec::<T>::pop(&mut self)`.
minirust_generic_library VecPop from "rust/vec7.json" fn 17 also 24, 31, 38, 45, 52, 59, 65 uses VecLen

/-- **`Vec::<T>::pop(&mut self)`** of `i + 1` elements: `Some` of the last one, the value `v`, whose bytes are `ob`; the length is `i`. -/
theorem vecPop_some_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPop.Names) (osz oal : Nat) (t0 : Int) (fo : Nat) (ts : List (Nat × IntType × Int)) (dd : Discriminator) (u0 u1 : Int)
    (de : Discriminator) (cs : List ((Int × Int) × Discriminator)) (pt : Ty) (M : Int) (sz al : Nat) (hb : VecPop.Body prog ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M) (hp : VecPop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0) (hosz : 0 < osz) (hosz2 : osz ≤ 9223372036854775807)
    (hoal : ElemAlign oal) (v : Val BasicMemory) (ob : Bytes) (hob : ob.length = osz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap i : Nat) (nI : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr osz oal →
      LocalAddr raddr oal osz →
      LocalAddr x0 oal osz →
      LocalAddr x1 8 8 →
      TypedBeside pre kx (some (kb, ab)) pt v ((d.drop (sz * i)).take sz) →
      TypedBeside pre kx (some (kb, ab)) (tryRemoveTy osz oal t0 [(fo, pt)] ts dd u0 u1 de cs) (.Variant 1 (.Tuple [v])) ob →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) nI ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz al pre cap (some (kb, ab)) d →
      nI = (i : Int) + 1 →
      i < cap →
      nI ≤ M →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) i ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr oal ob.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate osz .Uninit, x0, oal, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecPop.Vec_pop ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M) 10 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab cap i nI d hk hslot hr h0 h1 hT hO hX hdl hax hrk hxb hB hnI hic hnM
  subst hk
  minirust_open hb hp
  minirust_open h_VecLen p_VecLen
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have o0 : (0 : Int) < oal := by exact_mod_cast hoal.pos
  have o1 : (oal : Int) ≤ 8 := by exact_mod_cast hoal.le
  have op := hoal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hoff : (nI - 1) * (sz : Int) = ((sz * i : Nat) : Int) := by rw [hnI]; push_cast; rw [Int.add_sub_cancel]; exact Int.mul_comm ..
  have hos : sz * i + sz ≤ sz * cap := by
    have := Nat.mul_le_mul_left sz (show i + 1 ≤ cap by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hoa : sz * i % al = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  have hdl0 : d.length = sz * cap := hB.length
  obtain ⟨dA, el, dB, hd, hdA, hel0, hel⟩ : ∃ dA el dB, d = dA ++ (el ++ dB) ∧ dA.length = sz * i ∧ el.length = sz ∧
      (d.drop (sz * i)).take sz = el :=
    ⟨d.take (sz * i), (d.drop (sz * i)).take sz, d.drop (sz * i + sz),
      by rw [← List.drop_drop, List.take_append_drop, List.take_append_drop], by simp; omega, by simp; omega, rfl⟩
  rw [hel] at hT
  clear hel
  subst hel0 hd hob
  have hne : el ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne2 : ob ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hc0, hc1, hK, hab, -⟩ := id hB
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hK] at hR
    simp at hR
  have hn0 : 0 < nI := by omega
  have hn1 : nI < 9223372036854775808 := by omega
  have hnc : nI ≤ cap := by omega
  have hel : (ab + (el.length * i : Nat)) % al = 0 := by
    have h : ((el.length * i : Nat) : Int) % al = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, hab.1, h]; simp
  obtain ⟨hab1, hab2, hab3⟩ := hab
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hiI : Unit → nI = (i : Int) + 1 := fun _ => hnI
  generalize el.length * i = off at *
  subst hdA
  rw [show (i : Int) = nI - 1 by omega]
  clear hnI
  simp only [vecPtr, vecPtrAt, vecAddr, vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, vecHdr, vecPtr, vecPtrAt, vecAddr] at ⊢
  minirust_steps_to_block 2 2
  -- the memory with the new length gets a name
  obtain ⟨m1, hm1⟩ : ∃ m, m = pre.set kx ⟨(dl ++ vecHdr cap (ptrBytes kb ab) (nI - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set]
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk]
  have hK1 : m1[kb]? = pre[kb]? := by rw [hm1, List.getElem?_set_ne hxb]
  have hX1 : m1[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) (nI - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hm1, List.getElem?_set_self hkxl]
  have hm1f : ∀ j, j ≠ kx → (∀ k a, some (kb, ab) = some (k, a) → j ≠ k) → m1[j]? = pre[j]? := fun j h1 _ => by
    rw [hm1, List.getElem?_set_ne h1.symm]
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT m1 hlen1 hm1f
  obtain ⟨hdecO, hencO, hchkO, habiO, hretO⟩ := hO m1 hlen1 hm1f
  rw [hR] at hR1
  rw [hK] at hK1
  simp only [Int.toNat_natCast, vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX1 hm1
  simp only [← hm1] at ⊢
  clear hm1 hm1f hT hO hX hK hR hB
  try simp only [← hlen1] at *
  minirust_facts
  -- the address of the last element, as the offset of its bytes in the buffer
  have hoffc : (el.length : Int) * (nI - 1) = dA.length := by rw [Int.mul_comm]; exact hoff
  minirust_steps_to [VecPop.ptr_read]
  simp only [hoff, hoffc] at ⊢
  minirust_run 40
  minirust_exit

/-- **`Vec::<T>::pop(&mut self)`** of an empty vector: `None`, whose bytes are `ob`. -/
theorem vecPop_none_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPop.Names) (osz oal : Nat) (t0 : Int) (fo : Nat) (ts : List (Nat × IntType × Int)) (dd : Discriminator) (u0 u1 : Int)
    (de : Discriminator) (cs : List ((Int × Int) × Discriminator)) (pt : Ty) (M : Int) (sz al : Nat) (hb : VecPop.Body prog ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M) (hp : VecPop.Ptrs fp ns) (hosz : 0 < osz) (hosz2 : osz ≤ 9223372036854775807)
    (hoal : ElemAlign oal) (ob : Bytes) (hob : ob.length = osz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (cap : Int) (p : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr osz oal →
      LocalAddr raddr oal osz →
      LocalAddr x0 oal osz →
      LocalAddr x1 8 8 →
      TypedBytes (tryRemoveTy osz oal t0 [(fo, pt)] ts dd u0 u1 de cs) (.Variant 0 (.Tuple [])) ob →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) 0 ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr oal ob.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate osz .Uninit, x0, oal, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecPop.Vec_pop ns osz oal t0 [(fo, pt)] ts dd u0 u1 de cs pt sz M) 10 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr cap p hk hslot hr h0 h1 hO hX hdl hax hrk
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have o0 : (0 : Int) < oal := by exact_mod_cast hoal.pos
  have o1 : (oal : Int) ≤ 8 := by exact_mod_cast hoal.le
  have op := hoal.pow2
  subst hob
  have hne2 : ob ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdecO, hencO, hchkO, habiO, hretO⟩ := hO
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 40 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
