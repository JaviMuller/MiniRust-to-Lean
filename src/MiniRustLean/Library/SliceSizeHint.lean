import MiniRustLean.Library.MapAdaptor
import MiniRustLean.Proof.SliceRef

/-!
# `<slice::Iter<T> as Iterator>::size_hint`

The number of elements left, `(n, Some(n))`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- A `u64` from its low byte and the others, the form in which the executor leaves a value it knows no bound of. -/
theorem recombine (m : Nat) (h : m < 18446744073709551616) : ((m : Int) % 18446744073709551616 / 256 * 256 + (m : Int) % 256).toNat = m := by omega

/-- **`<slice::Iter<T> as Iterator>::size_hint`** over a slice of `n` elements. -/
theorem sliceSizeHint (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceSizeHint.Names) (sz al : Nat) (hb : SliceSizeHint.Body prog ns sz) (hp : SliceSizeHint.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (n : Nat) (q : Option (Nat × Int)) (pre : List Allocation) (hq : SliceRef sz al pre n q) :
    RefCallIn o prog gp fp vp ns.Iter_size_hint 16 8 hintV (vecPtr al q ++ vecPtrAt al q (sz * n)) pre (hintBytes n) := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, SliceSizeHint.Iter_size_hint ns sz, _, _, _, rfl, by assumption, ?_⟩
  intro L kx ax ab kd dl dr hkl hX L2 k r raddr x0 x1 acc cf callers nb ub c out hk hrl hslot hr h0 h1
  have hrk := hrl.2
  obtain ⟨hX, hdl, hax⟩ := hX
  replace hX := getElem?_append_of_some (l₂ := L2) hX
  have hq' := (hq.append L).append L2
  have hqk : ∀ k a, q = some (k, a) → k < pre.length := by
    rintro k a rfl
    obtain ⟨sa, als, kks, sl, S, sr, hS, -⟩ := hq
    exact (List.getElem?_eq_some_iff.mp hS).1
  clear hrl
  have hple : pre.length ≤ (pre ++ L ++ L2).length := by simp only [List.length_append]; omega
  generalize hpl2 : pre.length = pl at *
  clear hq hpl2
  generalize pre ++ L ++ L2 = pre at *
  subst hk
  dsimp only [hintV] at *
  have hpl : (vecPtr al q ++ vecPtrAt al q (sz * n)).length = 16 := by rcases q with _ | ⟨ks, a⟩ <;> simp [vecPtr, vecPtrAt, ptrBytes, u64Bytes]
  rw [hpl] at hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hq'
    have hd0 : (0 : Int).tdiv sz = 0 := Int.zero_tdiv _
    have hm0 : (0 : Int).tmod sz = 0 := Int.zero_tmod _
    simp only [vecPtr, vecPtrAt, u64Bytes, Int.natCast_zero, Int.cast_ofNat_Int, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [hintBytes, callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray,
      List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    simp only [hd0, Int.zero_emod, Int.zero_ediv, Int.zero_mul, Int.add_zero, Int.toNat_zero, Nat.zero_mod, Nat.zero_div]
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hq'
    have hkk : ks < pl := hqk ks _ rfl
    have hSl : (S.length : Int) = sz * n := by exact_mod_cast hSl0
    have hszn' : (sz : Int) * n < 9223372036854775808 := by exact_mod_cast Nat.lt_succ_of_le hszn
    have m1 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
    have m0 : (n : Int) ≤ sz * n := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (n : Int) by omega)
      omega
    have hdiv : (sz : Int) * n / sz = n := Int.mul_ediv_cancel_left _ (by omega)
    have hmod : (sz : Int) * n % sz = 0 := Int.mul_emod_right _ _
    have hdivt : ((sz : Int) * n).tdiv sz = n := Int.mul_tdiv_cancel_left _ (by omega)
    have hmodt : ((sz : Int) * n).tmod sz = 0 := Int.mul_tmod_right _ _
    have hq0 : 0 ≤ ((sz : Int) * n).tdiv sz := by omega
    have hq1 : ((sz : Int) * n).tdiv sz < 18446744073709551616 := by omega
    obtain ⟨has0, has1, has2⟩ := has
    have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
    simp only [vecPtr, vecPtrAt, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [hintBytes, callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray,
      List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    simp only [hdivt, recombine n (by omega)]
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts

end MiniRust.Library
