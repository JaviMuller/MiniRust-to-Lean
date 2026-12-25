import AV0055.EqNe
import AV0055.EqZero
import AV0055.GrowNe
import AV0055.GrowZero

/-! AV-0055: `dequeue`, all cases. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

/-- **`dequeue(rb)`**, for any capacity `length + n`. -/
theorem dequeue_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Deq.Names) (hb : Deq.Body prog ns) (hp : Deq.Ptrs fp ns)
    (nsK : Clo.Names) (H : CollectFns prog fp ns.FromRing.Collect nsK)
    (nsN : DropSliceNop.Names) (hbN : DropSliceNop.Body prog nsN i64T 8 8) (hpN : DropSliceNop.Ptrs fp nsN)
    (hnN : ns.FromRing.DropRing.DropVec.ptr_drop_in_place_103 = nsN.ptr_drop_in_place)
    (hcl : RefCallTo o prog gp fp vp ns.ToRing.VecResize.ExtendWith.impls_clone 8 8 i64T 8 8 (i64Bytes 0) (i64Bytes 0))
    (v : Int) (tl : List Int) (n : Nat) (hxs : ∀ y ∈ v :: tl, I64 y) (hM : 8 * ((v :: tl).length + n) ≤ I64_MAX)
    (hmb : (v :: tl).length ≤ 140737488355328) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 32 →
      VecBuf 8 8 pre (v :: tl).length (some (kb, ab)) (i64Data (v :: tl)) → kb ≠ r →
      Reaches o (DeqExit prog gp fp vp pre r raddr kb ab v tl n cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr (v :: tl).length (ptrBytes kb ab) (v :: tl).length ++ (u64Bytes (((v :: tl).length : Int) + n)).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Deq.translation_dequeue ns) 10 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab hk hslot hr h0 h1 hB hkr
  have hl : (v :: tl).length = tl.length + 1 := rfl
  have hb8 : 8 * tl.length ≤ I64_MAX := by omega
  by_cases hn : n = 0
  · subst hn
    rw [show (((v :: tl).length : Int) + ((0 : Nat) : Int)) = ((v :: tl).length : Int) from Int.add_zero _]
    by_cases ht : tl.length = 0
    · refine Reaches.mono (dequeue_eq_zero o prog gp fp vp ns hb hp nsK H nsN hbN hpN hnN v tl hxs (by omega) (by omega) ht pre k r raddr x0 x1 acc cf callers nb ub c out
        kb ab hk hslot hr h0 h1 hB hkr) (fun m hm => ?_) (fun _ _ h => h)
      obtain rfl := List.length_eq_zero_iff.mp ht
      exact hm.exit
    · exact Reaches.mono (dequeue_eq_ne o prog gp fp vp ns hb hp nsK H nsN hbN hpN hnN v tl hxs (by omega) (by omega) (by omega) pre k r raddr x0 x1 acc cf callers nb ub c out
        kb ab hk hslot hr h0 h1 hB hkr) (fun m hm => DeqNe.exit (n := 0) (by omega) hb8 hm) (fun _ _ h => h)
  · have hG : 8 * growCap 8 (v :: tl).length ((v :: tl).length + n) ≤ VEC_BYTES_MAX := by
      have h1 : ((v :: tl).length : Int) ≤ 140737488355328 := by exact_mod_cast hmb
      have h2 : 8 * (((v :: tl).length : Int) + n) ≤ I64_MAX := by exact_mod_cast hM
      generalize ((v :: tl).length : Int) = L at *
      have hm : minCap 8 = 4 := by decide
      unfold growCap; rw [hm]; omega
    by_cases ht : tl.length = 0
    · refine Reaches.mono (dequeue_grow_zero o prog gp fp vp ns hb hp nsK H nsN hbN hpN hnN hcl v tl n hxs hM hmb (by omega) ht hG pre k r raddr x0 x1 acc cf callers nb ub c out
        kb ab hk hslot hr h0 h1 hB hkr) (fun m hm => ?_) (fun _ _ h => h)
      obtain rfl := List.length_eq_zero_iff.mp ht
      refine DeqZero.exit (n := n) ?_
      rw [show ((0 + 1 + n : Nat) : Int) = (([v] : List Int).length : Int) + n by simp]
      exact hm
    · refine Reaches.mono (dequeue_grow_ne o prog gp fp vp ns hb hp nsK H nsN hbN hpN hnN hcl v tl n hxs hM hmb (by omega) (by omega) hG pre k r raddr x0 x1 acc cf callers nb ub c out
        kb ab hk hslot hr h0 h1 hB hkr) (fun m hm => DeqNe.exit (n := n) (by omega) hb8 ?_) (fun _ _ h => h)
      rw [show ((tl.length + 1 + n : Nat) : Int) = ((v :: tl).length : Int) + n by simp]
      exact hm

end MiniRust.VGTest.AV0055
