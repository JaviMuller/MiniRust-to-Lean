import MiniRustStd.Str.Globals
import MiniRustStd.Str.Windows
import MiniRustTools.Calls.Pack
import MiniRustTools.Speed.Seal

/-!
# `str::pattern::simd_contains` for a needle of 4 bytes

In a longer haystack of fewer than 16 bytes, so without SIMD: `windows(n).any(..)`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Library.Rules.SliceHas

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt
attribute [local minirust_simps] List.drop_eq_nil_of_le Int.natCast_nonneg natCast_lt_zero

/-- **`str::pattern::simd_contains`** for a needle of 4 bytes in a longer haystack of fewer than 16 bytes. -/
theorem simdContains_4 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SimdContains.Names) (hb : SimdContains.Body prog ns) (hp : SimdContains.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kn : Nat) (pn : Int) (c0 c1 c2 c3 : UInt8) (kh : Nat) (ph : Int) (hs : List UInt8),
      pre.length = k →
      RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 8 16 →
      SliceHas 1 1 pre ([c0, c1, c2, c3]).length ([c0, c1, c2, c3]) (some (kn, pn)) → kn ≠ r →
      SliceHas 1 1 pre hs.length hs (some (kh, ph)) → kh ≠ r →
      c3 ≠ c0 → 4 < hs.length → hs.length < 16 → GlobalIn gp pre r ns.g1 windowsMsg → GlobalIn gp pre r ns.g2 [.Init 1 none] →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if hasSub ([c0, c1, c2, c3]) hs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn pn ++ (u64Bytes (([c0, c1, c2, c3]).length : Nat)).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ph ++ (u64Bytes hs.length).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SimdContains.pattern_simd_contains ns) 74 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn c0 c1 c2 c3 kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr hne hlt h16 G1 G2
    subst hk
    minirust_open hb hp
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    obtain ⟨kg1, ag1, alg1, hg1, hG1, ⟨_, hga1, hgb1⟩, hgr1⟩ := G1
    obtain ⟨kg2, ag2, alg2, hg2, hG2, ⟨_, hga2, hgb2⟩, hgr2⟩ := G2
    simp only [List.length_cons, List.length_nil] at hgb2
    have hN0 := hN
    obtain ⟨na, nal, nkd, nl, nr, hNs, -, hNp, -, hNa, -⟩ := hN
    obtain ⟨ha, hal, hkd, hl, hr2, hHs, -, hHp, -, hHa, -⟩ := hH
    have hsl : (strBytes hs).length = hs.length := by simp [strBytes]
    have hne' : (c3.toNat : Int) ≠ c0.toNat := fun e => hne (UInt8.toNat_inj.mp (by omega))
    have hC := fun pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax ke ae => winTryFold_summary o prog gp fp vp ns.WinLoop h_WinLoop p_WinLoop
      pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax ke ae kn pn [c0, c1, c2, c3] kh ha ph hal hkd hl hr2 hs
    have hb8 : u64Bytes ((hs : List UInt8).length : Int) = #[.Init (UInt8.ofNat (hs : List UInt8).length) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none,
        .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none] := by minirust_bytes_eq
    simp only [winBytes, ptrBytes, hb8, List.length_cons, List.length_nil] at hC
    simp only [strBytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hNs hNa
    subst hNp hHp
    have hc0 : (c0.toNat : Int) < 256 := by have := c0.toNat_lt; omega
    have hz0 : (0 : Int) ≤ c0.toNat := Int.natCast_nonneg _
    have hc1 : (c1.toNat : Int) < 256 := by have := c1.toNat_lt; omega
    have hz1 : (0 : Int) ≤ c1.toNat := Int.natCast_nonneg _
    have hc2 : (c2.toNat : Int) < 256 := by have := c2.toNat_lt; omega
    have hz2 : (0 : Int) ≤ c2.toNat := Int.natCast_nonneg _
    have hc3 : (c3.toNat : Int) < 256 := by have := c3.toNat_lt; omega
    have hz3 : (0 : Int) ≤ c3.toNat := Int.natCast_nonneg _
    obtain ⟨v, hv⟩ : ∃ v, v = (if hasSub [c0, c1, c2, c3] hs then (1 : UInt8) else 0) := ⟨_, rfl⟩
    have hv1 : Unit → (v = 0 ∨ v = 1) := fun _ => by rw [hv]; split <;> simp
    simp only [← hv] at hC ⊢
    clear hv
    minirust_facts
    simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
    simp only [List.length_cons, List.length_nil] at ⊢
    minirust_walk_at [WinLoop.Windows_try_fold] hC entering 4
    clear hC
    rcases hv1 () with rfl | rfl
    all_goals
      simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
      minirust_walk_to []
      minirust_exit

end MiniRust.Library
