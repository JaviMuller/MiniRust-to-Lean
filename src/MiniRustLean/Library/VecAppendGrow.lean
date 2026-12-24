import MiniRustLean.Library.BundlesExtend
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Library.VecExtendGrow
import MiniRustLean.Library.CopyFromSlice
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.ClosureCall

/-!
# `Vec::append_elements` that has to grow the buffer

The capacity becomes `growCap`; the elements go into a new heap allocation.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- **`Vec::<T>::append_elements(&mut self, other)`** when the capacity does not suffice, a buffer that was never allocated included: the capacity
becomes `growCap`, the buffer a new heap allocation `kn` with the old bytes `d` and the `n` elements of `ds` from offset `a` on behind the `len` first ones. -/
theorem appendElements_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AppendElements.Names) (sz al : Nat) (M M2 : Int) (hb : AppendElements.Body prog ns M sz al M2) (hp : AppendElements.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (len n : Nat) (hn : 0 < n) (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (ps : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb ∧ ks ≠ kb) →
      VecBuf sz al pre cap p d →
      len ≤ cap →
      cap < len + n →
      sz * growCap sz cap (len + n) ≤ 9223372036854775800 →
      pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩ →
      ps = sa + a →
      a + sz * n ≤ ds.length →
      ps % al = 0 →
      LocalAddr sa 1 ds.length →
      ks ≠ kx → ks ≠ r →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + n) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (len + n))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ vecHdr (growCap sz cap (len + n)) (ptrBytes kn an) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(d.take (sz * len) ++ ((ds.drop a).take (sz * n) ++ (d ++ List.replicate ((sz * growCap sz cap (len + n)).toNat - d.length)
              (AbstractByte.Uninit : AbstractByte BasicProvenance)).drop (sz * len + sz * n))).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks ps ++ (u64Bytes n).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (AppendElements.Vec_append_elements ns M sz al M2) 10 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d ks sa als kks ds a ps hk hslot hr h0 h1 h2 hX hdl hax hrk hxb hB hlc hlt hsg hS hps hsl0 hsm hsa2 hsx hsr
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hlM0 := Int.natCast_nonneg len
  have hLen := fun (hl64 : (len : Int) < 18446744073709551616) pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap (len : Int)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 hlM0 hlM hl64
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hdl' : d.length = sz * cap := hB.length
  have hgc0 : (len : Int) + n ≤ growCap sz cap (len + n) := le_growCap ..
  obtain ⟨nc, hnc⟩ : ∃ nc : Nat, (nc : Int) = growCap sz cap (len + n) :=
    ⟨(growCap sz cap (len + n)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hgc : len + n ≤ nc := by omega
  have hos : sz * len + sz * n ≤ sz * nc := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left sz hgc
  have hsN : sz * nc ≤ 9223372036854775800 := by rw [← hnc] at hsg; exact_mod_cast hsg
  have hncI : (sz : Int) * growCap sz cap (len + n) = ((sz * nc : Nat) : Int) := by rw [← hnc]; push_cast; rfl
  have hgd : d.length ≤ sz * nc := by rw [hdl']; exact Nat.mul_le_mul_left sz (by omega)
  have hoff : ((len : Nat) : Int) * (sz : Nat) = ((sz * len : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hoa : sz * len % al = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hL0 : 0 < sz * n := Nat.mul_pos hsz hn
  have hnL : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have hlL : len ≤ sz * len := Nat.le_mul_of_pos_left len hsz
  have hLc : ((sz * n : Nat) : Int) = sz * (n : Int) := by push_cast; rfl
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  replace hLen := hLen (by omega)
  have hXs : Unit → _ := fun _ => hX
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hsgs : Unit → (sz : Int) * growCap sz cap (len + n) ≤ 9223372036854775800 := fun _ => hsg
  clear hsg
  minirust_facts
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecReserve.Vec_reserve]
  have hX2 := hXs ()
  have hsg := hsgs ()
  have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => vecReserve_grow_summary o prog gp fp vp ns.VecReserve sz al h_VecReserve p_VecReserve hsz hsz2 hal len n (by omega) (by omega) pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d
  have hxb' : ∀ kb ab, p = some (kb, ab) → kx ≠ kb := fun kb ab h => (hxb kb ab h).1
  minirust_call_h hC entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  clear hX2 hC
  simp only [vecFree_append hB.lt_length] at ⊢
  have hsl : ∀ L X, (vecFree pre al p d ++ L).set kx X = (vecFree pre al p d).set kx X ++ L := fun L X =>
    List.set_append_left _ _ (by rw [vecFree_length]; exact hkxl)
  simp only [hsl] at ⊢
  have hR1 : (vecFree pre al p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hS1 : (vecFree pre al p d)[ks]? = pre[ks]? := vecFree_get (fun kb ab h => (hxb kb ab h).2)
  have hlen1 : (vecFree pre al p d).length = pre.length := vecFree_length ..
  obtain ⟨m1, hm1⟩ : ∃ m, m = (vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (len + n))).toList ++ ptrBytes kn an ++ ((u64Bytes len).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hR2 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, hR1]
  have hS2 : m1[ks]? = pre[ks]? := by rw [hm1, List.getElem?_set_ne (Ne.symm hsx), hS1]
  have hlen2 : m1.length = pre.length := by rw [hm1, List.length_set, hlen1]
  have hov : an + (sz * nc : Nat) ≤ ps ∨ ps + (ds.length - a : Nat) ≤ an := by
    have := hfr.disjoint hS
    rw [hncI, List.size_toArray] at this
    omega
  have hsm2 : (sa + (a : Int)) % al = 0 := hps ▸ hsm
  rw [hR] at hR2
  rw [hS] at hS2
  simp only [← hm1] at ⊢
  have hX3 : m1[kx]? = some ⟨(dl ++ vecHdr nc (vecPtr al (some (kn, an))) len ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hm1, List.getElem?_set_self (by rw [hlen1]; exact hkxl), ← hnc]; simp [vecHdr, vecPtr]
  have hm2 : Unit → _ := fun _ => hm1
  have hXs3 : Unit → _ := fun _ => hX3
  have hX4 := hX3
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX4
  clear hX3 hm1 hR1 hS1 hS hX hB hsl hlen1 hxb hxb'
  clear hsgs
  generalize growCap sz (cap : Int) ((len : Int) + (n : Int)) = gc at *
  subst hnc
  (try simp only [hncI] at ha2)
  (try simp only [hncI] at hfr)
  have hfrs : Unit → _ := fun _ => hfr
  clear hfr
  simp only [← hlen2] at *
  have hpa0 : 0 < vecAddr al (some (kn, an)) := ha1
  have hpa1 : vecAddr al (some (kn, an)) < 18446744073709551616 := by
    show an < _
    have : (0 : Int) ≤ (sz * nc : Nat) := Int.natCast_nonneg _
    omega
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  rw [push_index_13] at hkn
  subst hkn
  have hTv : ((sz : Int) * (nc : Int)).toNat = sz * nc := by rw [← Int.natCast_mul]; exact Int.toNat_natCast _
  generalize ((sz : Int) * (nc : Int)).toNat = T at *
  have hT2 : (((sz * nc : Nat) : Int)).toNat = T := by rw [hTv]; exact Int.toNat_natCast _
  (try simp only [hT2] at ⊢)
  have hnl : (d ++ List.replicate (T - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).length = sz * nc := by
    rw [List.length_append, List.length_replicate]; omega
  generalize hD : d ++ List.replicate (T - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance) = D at *
  have hTD : D.take (sz * len) = d.take (sz * len) := by
    rw [← hD]; exact List.take_append_of_le_length (by rw [hdl']; exact Nat.mul_le_mul_left sz hlc)
  have hel : (an + (sz * len : Nat)) % al = 0 := by
    have h : ((sz * len : Nat) : Int) % al = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, ha0, h]; simp
  have hncM : (nc : Int) ≤ 9223372036854775800 := by
    have := Nat.le_mul_of_pos_left nc hsz
    omega
  have han : LocalAddr an al D.length := ⟨ha0, ha1, by rw [hnl]; omega⟩
  have han1 : LocalAddr an 1 D.length := ⟨by omega, ha1, by rw [hnl]; omega⟩
  generalize sz * n = L at *
  generalize sz * len = off at *
  minirust_facts
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  have hX2 := hXs3 ()
  minirust_call2 hLen entering 2
  clear hX2
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs3 ()
  have hpb0 : 0 < vecAddr al (some (kn0, an)) := by simpa only [vecAddr] using hpa0
  have hpb1 : vecAddr al (some (kn0, an)) < 18446744073709551616 := by simpa only [vecAddr] using hpa1
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 g8 g9 => vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr al
    pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr (some (kn0, an)) (nc : Int) (len : Int) g1 g2 g3 g4 g5 g6 g7 g8 g9 hpb0 hpb1
  rw [hk0] at hC
  minirust_call2 hC entering 2
  clear hC
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  have hP := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 => mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd sz h_MutPtrAdd p_MutPtrAdd al hal len off (by omega) (by omega) hsz2 (by omega) hoff
    pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn0 an .Heap D g1 g2 g3 g4 g5 g6 g7 han (by omega) (by omega)
  rw [hk0] at hP
  minirust_call2 hP entering 3
  clear hP
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyNonoverlapping.ptr_copy_nonoverlapping]
  minirust_call2 (copyNonoverlapping_at o prog gp fp vp ns.CopyNonoverlapping sz al M2 h_CopyNonoverlapping p_CopyNonoverlapping hsz hal n (by omega) hnM L hLc (by omega) a off) entering 4
  minirust_store
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_facts
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, by omega, ⟨ha0, ha1, ha2, hfrs ()⟩, ?_⟩
  subst hk0
  rw [show ∀ X, (vecFree pre al p d).set kx X = m1.set kx X from fun X => by rw [hm2 (), List.set_set]]
  unfold CallExitH
  rw [set_slot_self (A := List.set _ _ _) ((List.getElem?_set_ne hrk).trans hR2)]
  simp only [vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · rw [← hTD]
    minirust_lookup

end MiniRust.Library
