import MiniRustStd.Str.InStrLong
import MiniRustStd.Str.SimdContains
import MiniRustTools.Speed.Seal

/-!
# `<&str as Pattern>::is_contained_in` for a needle of 2 to 4 bytes

In a haystack of fewer than 16 bytes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Library.Rules.SliceHas
open scoped MiniRust.Library.Rules.GlobalIn

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt
attribute [local minirust_simps] List.drop_eq_nil_of_le Int.natCast_nonneg natCast_lt_zero

/-- **`<&str as Pattern>::is_contained_in`** for a needle of 2 to 4 bytes in a longer haystack of fewer than 16 bytes. -/
theorem strInStr_mid (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StrInStr.Names) (hb : StrInStr.Body prog ns) (hp : StrInStr.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kn : Nat) (pn : Int) (nd : List UInt8) (kh : Nat) (ph : Int) (hs : List UInt8),
      pre.length = k →
      RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 8 16 →
      SliceHas 1 1 pre (nd).length (nd) (some (kn, pn)) → kn ≠ r →
      SliceHas 1 1 pre hs.length hs (some (kh, ph)) → kh ≠ r →
      2 ≤ nd.length → nd.length ≤ 4 → nd.getLast? ≠ nd.head? → nd.length < hs.length → hs.length < 16 → GlobalIn gp pre r ns.SimdContains.g1 windowsMsg → GlobalIn gp pre r ns.SimdContains.g2 [.Init 1 none] →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if hasSub (nd) hs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn pn ++ (u64Bytes ((nd).length : Nat)).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ph ++ (u64Bytes hs.length).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (StrInStr._str_is_contained_in ns) 30 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn nd kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr h2n hn4 hne hlt h16 G1 G2
    subst hk
    minirust_open hb hp
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => simdContains_any o prog gp fp vp ns.SimdContains h_SimdContains p_SimdContains
      pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn nd kh ph hs
    have hpna : 0 < pn ∧ pn + (nd.length : Int) < 18446744073709551616 := by
      obtain ⟨na, nal, nkd, nl, nr, -, -, e, -, hNa, -⟩ := hN
      have := hNa.2.1; have := hNa.2.2; omega
    obtain ⟨hpn0, hpn1⟩ := hpna
    have hpha : 0 < ph ∧ ph + (hs.length : Int) < 18446744073709551616 := by
      obtain ⟨na, nal, nkd, nl, nr, -, -, e, -, hNa, -⟩ := hH
      have := hNa.2.1; have := hNa.2.2; omega
    obtain ⟨hph0, hph1⟩ := hpha
    have h2n' : (2 : Int) ≤ nd.length := by omega
    have hn4' : (nd.length : Int) ≤ 4 := by omega
    have hlt' : (nd.length : Int) < hs.length := by omega
    have hnz : ¬ nd = [] := by rintro rfl; simp at h2n
    have hhz : ¬ hs = [] := by rintro rfl; simp at hlt
    have hNr := hN.ref
    obtain ⟨na, nal, nkd, nl, NS, nr, hNs, hNl, hNp, -, hNa, -⟩ := hNr
    subst hNp
    have hHr := hH.ref
    obtain ⟨ha, hal, hkd, hl, HS, hr2, hHs, hHl, hHp, -, hHa, -⟩ := hHr
    subst hHp
    have hb8 : u64Bytes ((hs : List UInt8).length : Int) = #[.Init (UInt8.ofNat (hs : List UInt8).length) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none,
        .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none] := by minirust_bytes_eq
    have hn8 : u64Bytes (nd.length : Int) = #[.Init (UInt8.ofNat nd.length) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none,
        .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none] := by minirust_bytes_eq
    simp only [ptrBytes, hb8, hn8, List.toList_toArray, List.cons_append, List.nil_append] at hC ⊢
    obtain ⟨v, hv⟩ : ∃ v, v = (if hasSub nd hs then (1 : UInt8) else 0) := ⟨_, rfl⟩
    have hv1 : Unit → (v = 0 ∨ v = 1) := fun _ => by rw [hv]; split <;> simp
    simp only [← hv] at hC ⊢
    clear hv
    minirust_facts
    simp only [callFrame2, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_walk_at [SimdContains.pattern_simd_contains] hC entering 3
    clear hC
    rcases hv1 () with rfl | rfl
    all_goals
      minirust_walk_to []
      minirust_exit

end MiniRust.Library
