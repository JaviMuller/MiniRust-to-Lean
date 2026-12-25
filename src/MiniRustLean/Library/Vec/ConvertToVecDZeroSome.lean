import MiniRustLean.Library.Vec.ConvertToVecDInv
import MiniRustLean.Proof.Seal

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory: the empty slice

No buffer is allocated.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header unfolded to the bytes the executor wrote. -/
local macro "minirust_call_vec " h:term " entering " k:num : tactic => `(tactic| (
    minirust_split_allocs $k
    apply Reaches.call
    case hd => minirust_depth_le
    case summary =>
      apply $h <;> try minirust_call_side
      all_goals first
        | minirust_call_side
        | (simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
            List.append_nil]; minirust_call_side)
    intro _ hexit
    first | unfold CallExit at hexit | unfold CallExitZ at hexit
    obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
    subst hm
    have hnoheap := CallExit.junk_noHeap hjunk))

set_option hygiene false in
/-- The new buffer among the allocations of the call that made it. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine ⟨by omega, by omega, ?_, (by first | assumption | (rw [hcb]; assumption) | exact ⟨by omega, by omega, by omega⟩), by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      first | done | assumption))

/-- An empty slice of an allocation: the empty `Vec` without a buffer. -/
theorem convertToVecD_zero_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      SliceRef sz 8 pre 0 (some (ks, sp)) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 (some (ks, sp)) ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVecD.Node_to_vec ns pt sz sz 8 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨26⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sp hk hslot hr h0 h1 h2 hQ hkr0
  have hqr : ∀ (k : Nat) (a : Int), some (ks, sp) = some (k, a) → k ≠ r := by rintro k a ⟨⟩; exact hkr0
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hQ0 := hQ
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, hsp, hsp8, ⟨hs1, hs2, hs3⟩, -⟩ := hQ
  have hkr := hqr _ _ rfl
  subst hsp
  minirust_sealed
    minirust_facts
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
    minirust_call2 (vecWithCapacityIn_zero_summary o prog gp fp vp ns.VecWithCapacityIn sz 8 hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn) entering 3
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SpareCapacity.Vec_spare_capacity_mut]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax =>
      spareCapacity_none o prog gp fp vp ns.SpareCapacity pt sz h_SpareCapacity p_SpareCapacity hpt0 hsz hsz2
        pre k r raddr x0 x1 acc cf callers nb ub c out kx ax .Stack [] []
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIter.slice_iter]
    minirust_call2 (sliceIter_summary o prog gp fp vp ns.SliceIter pt sz 8 h_SliceIter p_SliceIter hpt0 hsz hal (q := some (ks, sa + (sl.length : Int))) (n := 0) (nI := 0)) entering 2
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [TakeEnumNext.Take_next]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 =>
      takeEnumNext_none_summary o prog gp fp vp ns.TakeEnumNext pt sz h_TakeEnumNext p_TakeEnumNext hpt0 hsz hsa
        pre k r raddr x0 x1 acc cf callers nb ub c out kx ax .Stack [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]
    simp only [u64Bytes, List.cons_append, List.nil_append] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kx ax a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
      vecSetLen_local_summary o prog gp fp vp ns.SetLen sz h_SetLen p_SetLen 8 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kx ax .Stack
        none 0 0 0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (by decide) (by decide)
    minirust_call_vec hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
