import MiniRustStd.Str.SimdContainsTwo
import MiniRustStd.Str.SimdContainsThree
import MiniRustStd.Str.SimdContainsFour

/-!
# `str::pattern::simd_contains` for a needle of 2 to 4 bytes

In a longer haystack of fewer than 16 bytes, so without SIMD: `windows(n).any(..)`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`str::pattern::simd_contains`** for a needle of 2 to 4 bytes in a longer haystack of fewer than 16 bytes. -/
theorem simdContains_any (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SimdContains.Names) (hb : SimdContains.Body prog ns) (hp : SimdContains.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kn : Nat) (pn : Int) (nd : List UInt8) (kh : Nat) (ph : Int) (hs : List UInt8),
      pre.length = k →
      RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 8 16 →
      SliceHas 1 1 pre (nd).length (nd) (some (kn, pn)) → kn ≠ r →
      SliceHas 1 1 pre hs.length hs (some (kh, ph)) → kh ≠ r →
      2 ≤ nd.length → nd.length ≤ 4 → nd.getLast? ≠ nd.head? → nd.length < hs.length → hs.length < 16 → GlobalIn gp pre r ns.g1 windowsMsg → GlobalIn gp pre r ns.g2 [.Init 1 none] →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if hasSub (nd) hs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn pn ++ (u64Bytes ((nd).length : Nat)).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ph ++ (u64Bytes hs.length).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SimdContains.pattern_simd_contains ns) 74 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn nd kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr h2n hn4 hne hlt h16 G1 G2
  rcases nd with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, t⟩⟩⟩⟩⟩
  · simp at h2n
  · simp at h2n
  · exact simdContains_2 o prog gp fp vp ns hb hp pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn c0 c1 kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr (by simpa using hne) (by simpa using hlt) h16 G1 G2
  · exact simdContains_3 o prog gp fp vp ns hb hp pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn c0 c1 c2 kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr (by simpa using hne) (by simpa using hlt) h16 G1 G2
  · exact simdContains_4 o prog gp fp vp ns hb hp pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn c0 c1 c2 c3 kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr (by simpa using hne) (by simpa using hlt) h16 G1 G2
  · simp only [List.length_cons] at hn4; omega

end MiniRust.Library
