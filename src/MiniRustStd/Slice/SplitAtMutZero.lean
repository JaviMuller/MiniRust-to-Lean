import MiniRustStd.Slice.SplitAtMutBundle
import MiniRustStd.Common
import MiniRustStd.Bundles.SliceOps
import MiniRustTools.Types.Literals

/-!
# `<[T]>::split_at_mut(0)` of an empty slice at a dangling pointer

One of the two cases of `MiniRustStd/Slice/SplitAtMut.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- `splitAtMut_summary` of an empty slice at a dangling pointer. -/
theorem splitAtMut_none_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SplitAtMut.Names) (pt : Ty) (sz al : Nat) (hb : SplitAtMut.Body prog ns pt sz al sz al) (hp : SplitAtMut.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int) (m : Int),
      pre.length = k →
      RetSlot pre r raddr 32 8 →
      LocalAddr raddr 8 32 →
      LocalAddr x0 8 32 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 8 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      0 ≤ m →
      m ≤ nI →
      q = none →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al q ++ (u64Bytes m).toList ++ vecPtrAt al q (sz * m) ++ (u64Bytes (nI - m)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes m, x2, 8, .Stack, true, ()⟩])
          acc ({ func := SplitAtMut.slice_split_at_mut ns pt sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI m hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1 hq
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hrl, hR, hR'⟩ := hslot.elim32
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  subst hq
  obtain rfl : n = 0 := hQ
  obtain rfl : nI = 0 := hnI
  obtain rfl : m = 0 := by omega
  simp only [vecPtr, vecPtrAt, vecAddr, Int.mul_zero, Int.add_zero, Int.sub_zero] at *
  try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
  minirust_facts
  simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

end MiniRust.Library
