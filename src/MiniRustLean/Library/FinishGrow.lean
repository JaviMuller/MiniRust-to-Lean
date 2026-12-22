import MiniRustLean.Library.GrowHelpers
import MiniRustLean.Library.GrowImpl
import MiniRustLean.Library.CurrentMemory
import MiniRustLean.Library.AllocAl
import MiniRustLean.Proof.TypedAppend

/-!
# `RawVecInner::finish_grow`, for any element layout

The new buffer of a `Vec` that grows: a reallocation of the old one, or the first allocation.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `RawVecInner::finish_grow(&self, cap, elem_layout)`.
minirust_library FinishGrow from "rust/lib.json" fn 160 uses LayoutArray, CurrentMemory, LayoutAlign, GlobalGrow,
  GlobalAllocate

/-- **`RawVecInner::finish_grow(&self, n, elem_layout)`** with `n` above the capacity: the buffer moves to a new heap
allocation `kn` of `sz * n` bytes, the old one (if there is one) is freed. -/
theorem finishGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FinishGrow.Names) (hb : FinishGrow.Body prog ns) (hp : FinishGrow.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) (n : Int) (hn : sz * n < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap p d →
      cap < n →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp (vecFree pre al p d) r raddr 8 ((u64Bytes 0).toList ++ ptrBytes kn an ++ (u64Bytes (sz * n)).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate ((sz * n).toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
              an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := FinishGrow.RawVecInner_finish_grow ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨28⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 h3 hX hdl hax hrk hB hcn
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have n3 : (sz : Int) * cap < sz * n := Int.mul_lt_mul_of_pos_left hcn (by omega)
  have n4 : (d.length : Int) = sz * cap := by exact_mod_cast hB.length
  have n5 : (0 : Int) ≤ sz * cap := Int.mul_nonneg (by omega) (by omega)
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [LayoutArray.raw_vec_layout_array]
  minirust_call2 (layoutArray_summary o prog gp fp vp ns.LayoutArray h_LayoutArray p_LayoutArray sz al (by omega) hal n (by omega) (by omega) n0 (by omega)) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CurrentMemory.RawVecInner_current_memory]
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    minirust_call2 (currentMemory_none_summary o prog gp fp vp ns.CurrentMemory h_CurrentMemory p_CurrentMemory sz al hsz hsz2 hal) entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, vecFree, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [GlobalAllocate.Global_allocate]
    minirust_call_h (globalAllocateAl_summary o prog gp fp vp ns.GlobalAllocate h_GlobalAllocate p_GlobalAllocate al hal (sz * n) (by omega) hn) entering 3
    obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_fresh hfr
    simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨kn, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
    try simp only [List.length_nil, Nat.sub_zero, List.nil_append]
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · minirust_call_junk hcj
    · minirust_lookup_close hpost
  · obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    have hrb : r ≠ kb := by
      rintro rfl
      rw [hK] at hR
      simp at hR
    have hd0 : 0 < d.length := by rw [hdl']; exact Nat.mul_pos hsz hc0
    minirust_facts
    minirust_call2 (currentMemory_summary o prog gp fp vp ns.CurrentMemory h_CurrentMemory p_CurrentMemory sz al hsz hsz2 hal) entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, vecFree, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [LayoutAlign.Layout_align]
    minirust_call2 (layoutAlign_summary o prog gp fp vp ns.LayoutAlign h_LayoutAlign p_LayoutAlign al hal (sz * cap)) entering 2
    simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [LayoutAlign.Layout_align]
    minirust_call2 (layoutAlign_summary o prog gp fp vp ns.LayoutAlign h_LayoutAlign p_LayoutAlign al hal (sz * n)) entering 2
    simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [GlobalGrow.Global_grow]
    have hGG := globalGrow_summary o prog gp fp vp ns.GlobalGrow h_GlobalGrow p_GlobalGrow al hal kb ab d (sz * n) hd0 (by omega) hn
    rw [n4] at hGG
    minirust_call_h hGG entering 5
    obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_fresh hfr
    simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨kn, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · minirust_call_junk hcj
    · minirust_lookup_close hpost

end MiniRust.Library
