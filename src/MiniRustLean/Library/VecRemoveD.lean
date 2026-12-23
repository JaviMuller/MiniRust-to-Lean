import MiniRustLean.Library.VecTryRemoveD
import MiniRustLean.Library.DropEnum

/-!
# `Vec::<T>::remove`, for element types that own memory

In bounds. `remove` takes the element out of the `Option<T>` of `Library/VecTryRemoveD.lean`. One theorem for every layout of `Option<T>`
with the tag or the niche at offset 0: `TagIs` (`Library/DropEnum.lean`) says that the bytes of `Some(v)` lead to the variant 1.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

open scoped Simps.DropEnum
open _root_.MiniRust.Entry (branchAt)
attribute [-minirust_unfold] decode_discriminant findChild

-- `Vec::<T>::remove(&mut self, index)`.
minirust_generic_library VecRemoveD from "rust/vec9.json" fn 18 also 25, 32, 38, 47 uses VecTryRemoveD, VecLen leaving 57

/-- **`Vec::<T>::remove(&mut self, i)`** in bounds: the element, with those behind it one place forward and the length one less.
`ob` are the bytes of `Some(v)`: `TagIs` says that its first bytes lead to the variant 1, `v` is at offset `fo` (0 for a niche). -/
theorem vecRemoveD_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecRemoveD.Names) (pt : Ty) (M : Int) (sz : Nat) (M2 : Int) (osz : Nat) (t0 : Int) (fo : Nat) (ts : List (Nat × IntType × Int)) (dd : Discriminator) (u0 u1 : Int) (de : Discriminator) (cs : List ((Int × Int) × Discriminator)) (hb : VecRemoveD.Body prog ns pt osz t0 [(fo, pt)] ts dd u0 u1 de cs M sz 8 M2) (hp : VecRemoveD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz)
    (hosz : fo + sz ≤ osz) (hsz2 : osz ≤ 9223372036854775807) (hosa : osz % 8 = 0) (hfa : fo % 8 = 0)  (hsa : sz % 8 = 0) (v : Val BasicMemory)
    (ob : Bytes) (hob : ob.length = osz) (htag : TagIs 0 ⟨.Unsigned, 8⟩ dd (((u0, u1), de) :: cs) 1 ob) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap n i : Nat) (iI : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr sz 8 →
      LocalAddr raddr 8 sz →
      LocalAddr x0 8 sz →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      iI = i →
      TypedBeside pre kx (some (kb, ab)) pt v ((d.drop (sz * i)).take sz) →
      (ob.drop fo).take sz = (d.drop (sz * i)).take sz →
      TypedBeside pre kx (some (kb, ab)) (tryRemoveTy osz 8 t0 [(fo, pt)] ts dd u0 u1 de cs) (.Variant 1 (.Tuple [v])) ob →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n ≤ cap →
      i < n →
      (n : Int) ≤ M →
      (n : Int) ≤ M2 →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(moveBytes d (sz * i + sz) (sz * i) (sz * (n - i - 1))).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) ((n : Int) - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 ((d.drop (sz * i)).take sz).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate sz .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes iI, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecRemoveD.Vec_remove ns pt osz t0 [(fo, pt)] ts dd u0 u1 de cs M sz 8 M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨7⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i iI d hk hslot hr h0 h1 h2 hiI hT hpl hO hX hdl hax hrk hxb hB hnc hin hnM hnM2
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hos : sz * i + sz ≤ sz * cap := by
    have := Nat.mul_le_mul_left sz (show i + 1 ≤ cap by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hel0 : ((d.drop (sz * i)).take sz).length = sz := by have := hB.length; simp; omega
  obtain ⟨hc0', hc1', hK, hab, hdl'⟩ := id hB
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hK] at hR
    simp at hR
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hXs : Unit → _ := fun _ => hX
  have hTs : Unit → _ := fun _ => hT
  have hOs : Unit → _ := fun _ => hO
  have hi64 : iI < 9223372036854775808 := by omega
  have hi0 : 0 ≤ iI := by omega
  have hiIs : Unit → iI = i := fun _ => hiI
  obtain ⟨m1, hm1⟩ : ∃ m, m = (pre.set kb ⟨(moveBytes d (sz * i + sz) (sz * i) (sz * (n - i - 1))).toArray, ab, 8, .Heap, true, ()⟩).set kx
      ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) ((n : Int) - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set, List.length_set]
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, List.getElem?_set_ne hrb.symm]
  have hm1f : ∀ j, j ≠ kx → (∀ k a, some (kb, ab) = some (k, a) → j ≠ k) → m1[j]? = pre[j]? := fun j h1 h2 => by
    rw [hm1, List.getElem?_set_ne h1.symm, List.getElem?_set_ne (h2 kb ab rfl).symm]
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT m1 hlen1 hm1f
  obtain ⟨hdecO, hencO, hchkO, habiO, hretO⟩ := hO m1 hlen1 hm1f
  rw [hR] at hR1
  rw [← hm1]
  have hms : Unit → _ := fun _ => hm1
  have hs2 : ∀ L, ((pre ++ L).set kb ⟨(moveBytes d (sz * i + sz) (sz * i) (sz * (n - i - 1))).toArray, ab, 8, .Heap, true, ()⟩).set kx
      ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) ((n : Int) - 1) ++ dr).toArray, ax, 8, kd, true, ()⟩ = m1 ++ L := fun L => by
    rw [List.set_append_left _ _ (List.getElem?_eq_some_iff.mp hK).1, List.set_append_left _ _ (by rw [List.length_set]; exact hkxl), ← hms ()]
  clear hm1 hm1f hT hO hiI
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecTryRemoveD.Vec_try_remove]
  clear hX
  have hX := hXs ()
  have hiI := hiIs ()
  have hT := hTs ()
  have hO := hOs ()
  minirust_call2 (vecTryRemoveD_at o prog gp fp vp ns.VecTryRemoveD osz t0 fo ts dd u0 u1 de cs pt M sz M2 h_VecTryRemoveD p_VecTryRemoveD hpt0 hsz (by omega) hsa (by omega) (by omega) v ob hob) entering 3
  clear hX hiI hT hO
  simp only [hs2] at ⊢
  clear hs2 hXs hTs hOs hms
  simp only [← hlen1] at *
  generalize hel : (d.drop (sz * i)).take sz = el at *
  have hne : el ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hals : 8 ≤ sz := Nat.le_of_dvd hsz (Nat.dvd_of_mod_eq_zero hsa)
  obtain ⟨tg, htg1, htg2⟩ := htag
  rw [List.drop_zero] at htg1
  have htg := fun acc => tagCase_known htg1 htg2 (m := MachineM BasicMemory) acc
  have hal1 : 0 < 8 := hal.pos
  -- the size of `Option<T>` is a multiple of its alignment
  have hru : (osz + 8 - 1) / 8 * 8 = osz := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hosa
    rw [hq, Nat.add_sub_assoc hal1, Nat.mul_add_div hal1, Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mul_comm]
  subst hel0 hob
  have hne2 : ob ≠ [] := List.ne_nil_of_length_pos (by omega)
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  first | minirust_return | minirust_return_junk

end MiniRust.Library
