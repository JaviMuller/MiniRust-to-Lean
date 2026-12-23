import MiniRustLean.Library.VecPush
import MiniRustLean.Library.GrowAmortized
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.RefCall
import MiniRustLean.Proof.IntVar
import MiniRustLean.Proof.CallMem

/-!
# `Vec::<T>::reserve` with spare capacity, for every element type

The capacity suffices for `additional` more elements: nothing changes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `RawVecInner::reserve(&mut self, len, additional, elem_layout)`.
minirust_library ReserveInner from "rust/vec2.json" fn 247 uses GrowAmortized
-- `Vec::<T>::reserve(&mut self, additional)`.
minirust_generic_library VecReserve from "rust/vec2.json" fn 152 also 159, 166, 172 uses ReserveInner


/-- **`RawVecInner::reserve(&mut self, len, additional, elem_layout)`** when the capacity suffices: nothing changes. -/
theorem reserveInner_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ReserveInner.Names) (hb : ReserveInner.Body prog ns) (hp : ReserveInner.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) (len add : Int) (hl : 0 ≤ len) (ha : 0 ≤ add) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      LocalAddr x4 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < 18446744073709551616 →
      (cap : Int) ≤ 9223372036854775807 →
      len + add ≤ cap →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes len, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes add, x3, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x4, 8, .Stack, true, ()⟩])
          acc ({ func := ReserveInner.RawVecInner_reserve ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl dr p cap hk hslot hr h0 h1 h2 h3 h4 hX hdl hax hrk hp0 hp1 hc2 hle
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_of_getElem?_eq hR]
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts)

/-- **`Vec::<T>::reserve(&mut self, additional)`** when the capacity suffices: nothing changes. -/
theorem vecReserve_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecReserve.Names) (sz al : Nat) (hb : VecReserve.Body prog ns sz al) (hp : VecReserve.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) (n add : Int) (hl : 0 ≤ n) (ha : 0 ≤ add) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < 18446744073709551616 →
      (cap : Int) ≤ 9223372036854775807 →
      n + add ≤ cap →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes add, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecReserve.Vec_reserve ns sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap hk hslot hr h0 h1 h2 hX hdl hax hrk hp0 hp1 hc2 hle
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ ((u64Bytes n).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes n).toList ++ dr).length) := by
    have : ((u64Bytes n).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hXs2 : Unit → _ := fun _ => hX2
  clear hX2
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ReserveInner.RawVecInner_reserve]
  have hX2 := hXs2 ()
  minirust_call2 (reserveInner_summary o prog gp fp vp ns.ReserveInner h_ReserveInner p_ReserveInner sz al hsz hsz2 hal n add hl ha) entering 5
  clear hX2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_of_getElem?_eq hR]
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts)

end MiniRust.Library
