import MiniRustStd.Concat.Defs
import MiniRustStd.Vec.ExtendFromSlice

/-!
# `concat`: `extend_from_slice` into the reserved buffer

The buffer never grows.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`Vec::extend_from_slice`** on the `Vec` of `concat`: the buffer has room and lies apart from every allocation of `P`, where the slice is. -/
theorem vecMem_extend (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendFromSlice.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendFromSlice.Body prog ns pt sz al sz al M M2) (hp : ExtendFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (P L0 : List Allocation) (k7 : Nat) (a7 : Int) (h7 : LocalAddr a7 8 24) (g7 : P.length ≤ k7) (hk7 : k7 < (P ++ L0).length)
    (p : Option (Nat × Int)) (N len n : Nat) (d s : Bytes) (hdl : d.length = sz * N) (hN0 : p = none → N = 0)
    (hbf : ∀ kb ab, p = some (kb, ab) → P.length ≤ kb ∧ kb < (P ++ L0).length ∧ kb ≠ k7 ∧ 0 < N ∧ sz * N ≤ 9223372036854775807 ∧ LocalAddr ab al (sz * N) ∧ Fresh P ab ((sz * N : Nat) : Int))
    (hlen : len + n ≤ N) (hM : (N : Int) ≤ M) (hM2 : (N : Int) ≤ M2)
    (q : Option (Nat × Int)) (hQ : SliceBytes sz al P n s q) :
    Fn2To o prog gp fp vp ns.Vec_extend_from_slice ⟨mutRefTy 24 8, 8, 8⟩ (sliceRefV sz al) unitV (ptrBytes k7 a7) (vecPtr al q ++ (u64Bytes n).toList)
      (vecMem al N k7 a7 p (P ++ L0) len d) [] (vecMem al N k7 a7 p (P ++ L0) (len + n) (d.take (sz * len) ++ (s ++ d.drop (sz * len + sz * n)))) := by
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  refine ⟨by rw [vecMem_length, vecMem_length], ⟨_, by constructor <;> assumption⟩, ExtendFromSlice.Vec_extend_from_slice ns pt sz al sz al M M2, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2
  dsimp only [sliceRefV] at *
  unfold Behind at hrl
  rw [vecMem_length] at hrl
  have hlk : k7 < (vecMem al N k7 a7 p (P ++ L0) len d ++ L).length := by rw [List.length_append, vecMem_length]; omega
  have hX : (vecMem al N k7 a7 p (P ++ L0) len d ++ L)[k7]? = some ⟨([] ++ vecHdr N (vecPtr al p) len ++ []).toArray, a7, 8, .Stack, true, ()⟩ := by
    rw [List.getElem?_append_left (by rw [vecMem_length]; exact hk7), List.nil_append, List.append_nil]
    unfold vecMem
    exact List.getElem?_set_self (by rcases p with _ | ⟨kb, ab⟩ <;> simpa using hk7)
  have hB : VecBuf sz al (vecMem al N k7 a7 p (P ++ L0) len d ++ L) N p d := by
    rcases p with _ | ⟨kb, ab⟩
    · obtain rfl := hN0 rfl
      exact ⟨rfl, List.length_eq_zero_iff.mp (by simpa using hdl)⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hbf kb ab rfl
      refine ⟨b4, b5, ?_, by rw [hdl]; exact b6, hdl⟩
      rw [List.getElem?_append_left (by rw [vecMem_length]; exact b2)]
      unfold vecMem
      rw [List.getElem?_set_ne (Ne.symm b3)]
      exact List.getElem?_set_self b2
  -- nothing in `P` changes
  have hP : ∀ (i : Nat) (x : Allocation), P[i]? = some x → (vecMem al N k7 a7 p (P ++ L0) len d ++ L)[i]? = some x := by
    intro i x hx
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    rw [List.getElem?_append_left (by rw [vecMem_length, List.length_append]; omega)]
    unfold vecMem
    rw [List.getElem?_set_ne (by omega)]
    rcases p with _ | ⟨kb, ab⟩
    · exact (List.getElem?_append_left hi).trans hx
    · have := (hbf kb ab rfl).1
      dsimp only
      rw [List.getElem?_set_ne (by omega)]
      exact (List.getElem?_append_left hi).trans hx
  have hax : BoxAddr a7 (([] : Bytes).length + 24 + ([] : Bytes).length) := h7
  have e7 : a7 + (([] : Bytes).length : Int) = a7 := by simp
  have hrk : k7 ≠ r := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s = [] := List.length_eq_zero_iff.mp (by simpa using hQ.length)
    have hq0 : SliceRef sz al (vecMem al N k7 a7 p (P ++ L0) len d ++ L) 0 q := by
      have h := hQ.ref
      rcases q with _ | ⟨ks, a⟩
      · exact h
      · obtain ⟨sa, als, kd, sl, S, sr, g1, g2⟩ := h
        exact ⟨sa, als, kd, sl, S, sr, hP _ _ g1, g2⟩
    have h := vecExtendFromSlice_zero_summary o prog gp fp vp ns pt sz al M M2 hb0 hp0 hpt hsz hsz2 hal hsa _ k r raddr x0 x1 x2 acc cf callers nb ub c out
      k7 a7 .Stack [] [] p N len d hk hslot hr h0 h1 h2 hX rfl hax hrk hB (by omega) (by omega) q hq0
    rw [e7] at h
    subst hs0
    simp only [Nat.mul_zero, Nat.add_zero, List.nil_append, List.take_append_drop]
    exact h
  · rcases p with _ | ⟨kb, ab⟩
    · have := hN0 rfl; omega
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbf kb ab rfl
    rcases q with _ | ⟨ks, ps⟩
    · have := hQ.1; omega
    obtain ⟨sa, als, kks, sl, sr, g1, g2, g3, g4, g5, g6⟩ := hQ
    have hks := (List.getElem?_eq_some_iff.mp g1).1
    have hmul : sz * len + sz * n ≤ sz * N := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hlen
    have hov : ab + sz * len + sz * n ≤ ps ∨ ps + sz * n ≤ ab + sz * len := by
      have hf : (sa : Int) + ((sl.length + s.length + sr.length : Nat) : Int) ≤ (ab : Int) ∨ (ab : Int) + ((sz * N : Nat) : Int) ≤ (sa : Int) := by
        have hf := b7 ks _ g1 rfl
        simp only [List.size_toArray, List.length_append] at hf
        exact hf
      zify at hmul g2 hf ⊢
      have h0 : (0 : Int) ≤ sz * len := Int.mul_nonneg (by omega) (by omega)
      omega
    have h := vecExtendFromSlice_summary o prog gp fp vp ns pt sz al M M2 hb0 hp0 hpt hsz hsz2 hal hsa _ k r raddr x0 x1 x2 acc cf callers nb ub c out
      k7 a7 .Stack [] [] kb ab N len n d hk hslot hr h0 h1 h2 hX rfl hax hrk (Ne.symm b3) hB hlen hn (by omega) (by omega)
      ks sa als kks (sl ++ s ++ sr) sl.length ps (hP _ _ g1) g3 (by simp only [List.length_append]; omega) g4 (by simpa only [List.length_append] using g5) (by omega) (by omega) (by omega) hov
    rw [e7, show ((sl ++ s ++ sr).drop sl.length).take (sz * n) = s by rw [List.append_assoc, List.drop_left, ← g2, List.take_left]] at h
    have hE : appendSpare sz al (vecMem al N k7 a7 (some (kb, ab)) (P ++ L0) len d ++ L) k7 a7 .Stack [] [] kb ab N len n d s =
        vecMem al N k7 a7 (some (kb, ab)) (P ++ L0) (len + n) (d.take (sz * len) ++ (s ++ d.drop (sz * len + sz * n))) ++ L := by
      simp only [appendSpare, vecMem, List.nil_append, List.append_nil]
      rw [List.set_append_left _ _ (by simpa using b2), List.set_append_left _ _ (by simpa using hk7), List.set_comm _ _ (Ne.symm b3), List.set_set, List.set_set]
    rw [hE] at h
    exact h

end MiniRust.Library
