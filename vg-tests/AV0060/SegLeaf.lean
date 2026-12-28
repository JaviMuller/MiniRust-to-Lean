import AV0060.SegBasic

/-! Summary of `leaf`. -/

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload
attribute [-minirust_unfold] Ty.decode_tuple_cons

/-- `leaf(low, high, x)`. -/
theorem leaf_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Leaf.Names) (hb : Leaf.Body prog ns) (hp : Leaf.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (lo hi x : Int),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 →
      LocalAddr x0 8 40 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      I64_MIN ≤ lo → lo < TWO_POW_63 → I64_MIN ≤ hi → hi < TWO_POW_63 → I64_MIN ≤ x → x < TWO_POW_63 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (nB x lo hi none none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes lo).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes hi).toArray, x2, 8, .Stack, true, ()⟩, ⟨(i64Bytes x).toArray, x3, 8, .Stack, true, ()⟩])
          acc (callFrame3 (Leaf.translation_leaf ns) 1 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out lo hi x hk hslot hr h0 h1 h2 h3 g0 g1 g2 g3 g4 g5
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hrl, hR, hR'⟩ := elim40 hslot
  minirust_facts
  simp only [callFrame3, soloMachine, i64Bytes, i64LE, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.map_cons, List.map_nil] at ⊢
  minirust_run 40 then (
    simp only [nB, optPtrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
    minirust_return_eq)

end MiniRust.VGTest.AV0060
