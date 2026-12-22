import MiniRustLean.Library.CurrentMemory
import MiniRustLean.Library.GlobalDeallocAl
import MiniRustLean.Proof.DropSlice

/-!
# `RawVecInner::deallocate`

The free of the buffer of a `Vec`, for any element layout.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`RawVecInner::deallocate(&mut self, elem_layout)`**: the buffer is freed, if there is one. -/
theorem rawVecDealloc_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecDealloc.Names) (hb : RawVecDealloc.Body prog ns) (hp : RawVecDealloc.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap p d →
      Reaches o (CallExit prog gp fp vp (vecFree pre al p d) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := RawVecDealloc.RawVecInner_deallocate ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 hX hdl hax hrk hB
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (sz : Int) * cap = d.length := by exact_mod_cast hB.length.symm
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CurrentMemory.RawVecInner_current_memory]
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    minirust_call2 (currentMemory_none_summary o prog gp fp vp ns.CurrentMemory h_CurrentMemory p_CurrentMemory sz al hsz hsz2 hal) entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, vecFree, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      rw [List.set_of_getElem?_eq hR]
      refine ⟨_, _, _, ?_, rfl⟩
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        true_and]
      repeat' apply And.intro
      all_goals assumption)
  · obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := hB
    have hrb : r ≠ kb := by
      rintro rfl
      rw [hK] at hR
      simp at hR
    have hd0 : 0 < d.length := by rw [hdl']; exact Nat.mul_pos hsz hc0
    have hab2 := hab.2.1
    have hab3 := hab.2.2
    minirust_facts
    minirust_call2 (currentMemory_summary o prog gp fp vp ns.CurrentMemory h_CurrentMemory p_CurrentMemory sz al hsz hsz2 hal) entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, vecFree, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [GlobalDeallocate.Global_deallocate]
    minirust_call2 (globalDealloc_summary o prog gp fp vp ns.GlobalDeallocate h_GlobalDeallocate p_GlobalDeallocate al hal (sz * cap)) entering 4
    simp only [soloMachine] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      rw [List.set_set_of_getElem? _ _ _ _ _ hrb hR]
      refine ⟨_, _, _, ?_, rfl⟩
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        true_and]
      repeat' apply And.intro
      all_goals assumption)

end MiniRust.Library
