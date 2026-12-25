import MiniRustLean.Library.Bundles.Chars
import MiniRustLean.Library.Slice.Basic
import MiniRustLean.Proof.Return

/-!
# `str::chars`

The iterator over the bytes of a string.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`str::chars(&self)`**: the iterator over the string's bytes. -/
theorem strChars_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StrChars.Names) (hb : StrChars.Body prog ns) (hp : StrChars.Ptrs fp ns) (n : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      SliceRef 1 1 pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr 1 q ++ vecPtrAt 1 q n).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 1 q ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (StrChars.str_chars ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q hk hslot hr h0 h1 hQ hqr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hpt0 : (Ty.Int ⟨.Unsigned, 1⟩).layout T = .Sized 1 1 := rfl
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    sliceIter_summary o prog gp fp vp ns.SliceIter (.Int ⟨.Unsigned, 1⟩) 1 1 h_SliceIter p_SliceIter hpt0 (by decide) (.inl rfl)
      pre k r raddr x0 x1 acc cf callers nb ub c out q n n
  simp only [Nat.cast_one, Int.one_mul] at hC
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    simp only [vecPtr, vecPtrAt, vecAddr, Nat.cast_zero, Int.add_zero] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIter.slice_iter]
    minirust_call2 hC entering 2
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, rfl, hsl, has, hszn⟩ := hQ
    have hkr : ks ≠ r := hqr _ _ rfl
    simp only [vecPtr, vecPtrAt] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIter.slice_iter]
    minirust_call2 hC entering 2
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit

end MiniRust.Library
