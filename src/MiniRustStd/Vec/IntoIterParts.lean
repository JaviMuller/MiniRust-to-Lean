import MiniRustStd.Bundles.Extend
import MiniRustStd.Bundles.SliceOps
import MiniRustStd.Common
import MiniRustStd.Vec.ExtendWith
import MiniRustTools.Calls.Walk
import MiniRustTools.Closures.Closure
import MiniRustTools.Types.SliceRef

/-!
# Parts of `vec::IntoIter::<T>`

`RawVec::from_nonnull_in`, and the bytes of a `vec::IntoIter` (`intoIterV`).
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload


/-- **`RawVec::<T>::from_nonnull_in(p, cap, alloc)`** of a `T` that is not zero-sized. -/
theorem rawVecFromNonNull_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecFromNonNull.Names) (sz al : Nat) (hb : RawVecFromNonNull.Body prog ns ) (hp : RawVecFromNonNull.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ I64_MAX) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (p : Option (Nat × Int)) (cap : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 1 0 →
      0 ≤ cap →
      cap ≤ I64_MAX →
      0 < vecAddr al p →
      vecAddr al p < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes cap).toList ++ vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al p).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes cap).toList).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩])
          acc (callFrame3 (RawVecFromNonNull.RawVec_from_nonnull_in ns ) 7 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out p cap hk hslot hr h0 h1 h2 h3 hc0 hc1 hp0 hp1
  subst hk
  minirust_open hb hp
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hszI : (0 : Int) < sz := by exact_mod_cast hsz
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  rcases p with _ | ⟨kb, ab⟩
  · (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at *)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes] at *)
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_run 24 then minirust_exit
  · simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_run 24 then minirust_exit

end MiniRust.Library
