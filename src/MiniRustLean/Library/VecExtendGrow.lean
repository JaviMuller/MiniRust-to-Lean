import MiniRustLean.Library.VecExtendWith
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend

/-!
# `Vec::<T>::extend_with` with growth, for every element type

The capacity does not suffice for `n` more elements: `Library/VecReserveGrow.lean`, then the loop of `Library/VecExtendWith.lean`
over the new buffer.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

theorem deadExcept_all {n : Nat} {ids : List Nat} {l : List Allocation} (h : ∀ a ∈ l, a.live = false ∧ a.kind = .Stack) :
    DeadExcept n ids l := fun _ b hb => .inl (h b (List.mem_of_getElem? hb))

/-- `L`: `w` locals, then dead allocations and the new buffer at `kn`. -/
theorem dead_except_from {p l : List Allocation} {n w kn : Nat} (hp : p.length = w) (h : DeadExcept (n + w) [kn] l) (i : Nat)
    (a : Allocation) (hi : w ≤ i) (hne : n + i ≠ kn) (ha : (p ++ l)[i]? = some a) : a.live = false ∧ a.kind = .Stack := by
  subst hp
  rw [List.getElem?_append_right hi] at ha
  rcases h _ a ha with h | h
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega

/-- **`Vec::<T>::extend_with(&mut self, n, value)`** when the capacity does not suffice, a buffer that was never allocated included:
the capacity becomes `growCap`, the buffer a new heap allocation `kn` with the old bytes, then `n` copies of `value`. -/
theorem extendWith_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M) (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n : Nat) (hM : (len : Int) ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 al sz →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      len ≤ cap →
      cap < len + n →
      sz * growCap sz cap (len + n) ≤ 9223372036854775800 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + n) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (len + n))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ vecHdr (growCap sz cap (len + n)) (ptrBytes kn an) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(fillBytes (d ++ List.replicate ((sz * growCap sz cap (len + n)).toNat - d.length)
              (AbstractByte.Uninit : AbstractByte BasicProvenance)) pl (sz * len) n).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, al, .Stack, true, ()⟩])
          acc ({ func := ExtendWith.Vec_extend_with ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨28⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 h3 hX hdl hax hrk hxb hB hlc hlt hsg
  subst hk
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hdl' : d.length = sz * cap := hB.length
  obtain ⟨nc, hnc⟩ : ∃ nc : Nat, (nc : Int) = growCap sz cap (len + n) :=
    ⟨(growCap sz cap (len + n)).toNat, Int.toNat_of_nonneg (by have : (len : Int) + n ≤ growCap sz cap (len + n) := le_growCap ..; omega)⟩
  have hgc : len + n ≤ nc := by have : (len : Int) + n ≤ growCap sz cap (len + n) := le_growCap ..; omega
  have hgs : sz * len + n * sz ≤ sz * nc := by
    have := Nat.mul_le_mul_left sz hgc
    rwa [Nat.mul_add, Nat.mul_comm sz n] at this
  have hsN : sz * nc ≤ 9223372036854775800 := by rw [← hnc] at hsg; exact_mod_cast hsg
  have hncN : ((sz : Int) * growCap sz cap (len + n)).toNat = sz * nc := by rw [← hnc]; exact_mod_cast Int.toNat_natCast (sz * nc)
  have hgd : d.length ≤ sz * nc := by
    have h : (cap : Int) ≤ growCap sz cap (len + n) := by omega
    rw [hdl']; exact Nat.mul_le_mul_left sz (by omega)
  have hln : len + n < 9223372036854775808 := by have := Nat.le_mul_of_pos_left nc hsz; omega
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hXs : Unit → _ := fun _ => hX
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hsz0 := hsz
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  minirust_facts
  minirust_int_var nI hnI : (n : Int)
  have hn0 : 0 < nI := by have := hnI (); omega
  have hn1 : (len : Int) + nI < 9223372036854775808 := by have := hnI (); omega
  have hsgs : Unit → pl.length * growCap pl.length cap (len + nI) ≤ 9223372036854775800 := fun _ => by rw [hnI ()]; exact hsg
  have hlts : Unit → (cap : Int) < len + nI := fun _ => by have := hnI (); omega
  clear hsg
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecReserve.Vec_reserve]
  have hX2 := hXs ()
  have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => vecReserve_grow_summary o prog gp fp vp ns.VecReserve pl.length al h_VecReserve p_VecReserve hsz hsz2 hal len nI (by omega) hn0 pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (hlts ()) (by omega) (hsgs ())
  minirust_call_h hC entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  clear hX2
  simp only [vecFree_append hB.lt_length] at ⊢
  have hsl : ∀ L X, (vecFree pre al p d ++ L).set kx X = (vecFree pre al p d).set kx X ++ L := fun L X =>
    List.set_append_left _ _ (by rw [vecFree_length]; exact hkxl)
  simp only [hsl] at ⊢
  have hR1 : (vecFree pre al p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hlen1 : (vecFree pre al p d).length = pre.length := vecFree_length ..
  obtain ⟨m1, hm1⟩ : ∃ m, m = (vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap pl.length cap (len + nI))).toList ++ ptrBytes kn an ++ ((u64Bytes len).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hR2 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, hR1]
  have hlen2 : m1.length = pre.length := by rw [hm1, List.length_set, hlen1]
  rw [hR] at hR2
  simp only [← hm1] at ⊢
  have hX3 : m1[kx]? = some ⟨(dl ++ vecHdr nc (ptrBytes kn an) len ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hm1, List.getElem?_set_self (by rw [hlen1]; exact hkxl), hnI (), ← hnc]; simp [vecHdr]
  have hm2 : Unit → _ := fun _ => hm1
  have hBs : Unit → _ := fun _ => hB
  have hXs3 : Unit → _ := fun _ => hX3
  clear hm1 hX3 hsl hR1 hlen1 hX hB hXs
  simp only [← hlen2] at *
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to_block 1 3
  obtain rfl := hnI ()
  rw [Nat.add_right_comm, Nat.add_assoc] at hkn
  obtain ⟨D, hD⟩ : ∃ D, D = d ++ List.replicate ((pl.length * growCap pl.length cap (len + n)).toNat - d.length)
      (AbstractByte.Uninit : AbstractByte BasicProvenance) := ⟨_, rfl⟩
  have hDl : D.length = pl.length * nc := by rw [hD]; simp only [List.length_append, List.length_replicate]; omega
  have hab : LocalAddr an al D.length := by
    refine ⟨ha0, ha1, ?_⟩
    have h : ((pl.length * nc : Nat) : Int) = pl.length * growCap pl.length cap (len + n) := by rw [← hnc]; push_cast; rfl
    rw [hDl, h]; exact ha2
  simp only [← hD] at ⊢
  clear hD
  try simp only [List.append_assoc, List.cons_append, List.nil_append] at ⊢
  have hkL : ∀ (L : List Allocation) (j : Nat), (m1 ++ L)[m1.length + j]? = L[j]? := fun L j => by
    rw [List.getElem?_append_right (by omega)]; congr 1; omega
  have hkP : ∀ (L : List Allocation) (i : Nat), i < m1.length → (m1 ++ L)[i]? = m1[i]? := fun L i h =>
    List.getElem?_append_left h
  have hX2 := hXs3 ()
  refine Reaches.mono (extendWith_rest o prog gp fp vp ns pt pl.length al M hb' hp' hsz0 hsz2 hal hpt0 hsa v pl rfl hT0 hcl len n nc
    (by omega) (by omega) (m1 ++ _) m1.length x0 x1 x2 x3 _ _ _ _ cf callers nb ub r raddr out kx ax kd dl dr kn an D
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM _ _)
    (fun m h => ⟨kn, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩) (fun _ _ h => h)
  rotate_right
  · have h1 := CallPost.callExitH h (by simp only [List.length_cons]; omega)
      (dead_except_from (p := [_, _, _, _, _, _, _, _]) rfl (by minirust_dead_except; exact deadExcept_all (by assumption)))
      (by omega) (by omega) (by simp only [List.length_append, List.length_cons]; omega) rfl hrl hrk.symm
    rw [hm2 (), List.set_set, hnc] at h1
    simp only [ptrBytes, List.append_assoc] at h1 ⊢
    exact h1
  all_goals first
    | assumption
    | omega
    | (simp only [List.length_append, List.length_cons]; omega)
    | exact (hkL _ 0).trans rfl
    | exact (hkL _ 1).trans rfl
    | exact (hkL _ 2).trans rfl
    | exact (hkL _ 3).trans rfl
    | exact (hkL _ 4).trans rfl
    | exact (hkL _ 5).trans rfl
    | exact (hkL _ 6).trans rfl
    | exact (hkL _ 7).trans rfl
    | exact (hkP _ _ hrl).trans hR2
    | exact (hkP _ _ hkxl).trans hX2
    | (rw [hkn]; minirust_lookup; done)
    | minirust_call_side

end MiniRust.Library
