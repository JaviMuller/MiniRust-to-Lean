import MiniRustLean.Library.Vec.ConvertToVecDZeroNone
import MiniRustLean.Library.Vec.ConvertToVecDZeroSome

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory: the empty slice

No buffer is allocated.
-/

namespace MiniRust.Library
open MiniRust

/-- An empty slice: the empty `Vec` without a buffer. -/
theorem convertToVecD_zero (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      SliceRef sz 8 pre 0 q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 q ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVecD.Node_to_vec ns pt sz sz 8 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨26⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q hk hslot hr h0 h1 h2 hQ hqr
  rcases q with _ | ⟨ks, sp⟩
  · exact convertToVecD_zero_none o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQ
  · exact convertToVecD_zero_some o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sp hk hslot hr h0 h1 h2 hQ (hqr _ _ rfl)

end MiniRust.Library
