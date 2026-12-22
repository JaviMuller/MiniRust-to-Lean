import MiniRustLean.Library.UncheckedLayout

/-!
# `RawVecInner::current_memory`

The buffer and its layout, for any element layout: `RawVecInner` is not generic, it takes the layout of the
elements as an argument.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`RawVecInner::current_memory(&self, elem_layout)`** of an allocated buffer: `Some((ptr, layout))`, the layout
of `sz * cap` bytes aligned to `al`. -/
theorem currentMemory_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CurrentMemory.Names) (hb : CurrentMemory.Body prog ns) (hp : CurrentMemory.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (cap : Int) (kb : Nat) (ab : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      0 < ab →
      ab < 18446744073709551616 →
      0 < cap →
      sz * cap ≤ 9223372036854775807 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb ab ++ layoutBytes al (sz * cap)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CurrentMemory.RawVecInner_current_memory ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨15⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr cap kb ab hk hslot hr h0 h1 h2 hX hdl hax hrk hab1 hab2 hc hc2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have e2 : (0 : Int) ≤ sz * cap := Int.mul_nonneg (by omega) (by omega)
  have e3 : cap ≤ sz * cap := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cap by omega)
    omega
  have e4 : (sz : Int) ≤ sz * cap := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ cap by omega) (show (0 : Int) ≤ sz by omega)
    omega
  simp only [u64Bytes, ptrBytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [UncheckedMul.num_unchecked_mul]
  minirust_call2 (uncheckedMul_summary o prog gp fp vp ns.UncheckedMul h_UncheckedMul p_UncheckedMul sz cap (by omega) (by omega) (by omega) (by omega) e2 (by omega)) entering 3
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [LayoutFromSizeAlign.Layout_from_size_align_unchecked]
  minirust_call2 (layoutFromSizeAlign_summary o prog gp fp vp ns.LayoutFromSizeAlign h_LayoutFromSizeAlign p_LayoutFromSizeAlign al hal (sz * cap) e2 (by omega)) entering 3
  simp only [soloMachine, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`RawVecInner::current_memory(&self, elem_layout)`** with capacity 0: `None` (the niche is the alignment, 0). -/
theorem currentMemory_none_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CurrentMemory.Names) (hb : CurrentMemory.Body prog ns) (hp : CurrentMemory.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Bytes) (x : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes 0).toList ++ p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      p.length = 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (List.replicate 8 AbstractByte.Uninit ++ (u64Bytes 0).toList ++ List.replicate 8 AbstractByte.Uninit).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CurrentMemory.RawVecInner_current_memory ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨15⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p x hk hslot hr h0 h1 h2 hX hdl hax hrk hpl
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5 p6 p7, p = [p0, p1, p2, p3, p4, p5, p6, p7] := by
    match p, hpl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [u64Bytes, ptrBytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_return

end MiniRust.Library
