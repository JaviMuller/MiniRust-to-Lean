import MiniRustLean.Library.BundlesVec
import MiniRustLean.Proof.VecLayout

/-!
# `Vec::<T>::{new, len, is_empty, as_ptr, as_mut_ptr}`, for every `T`

Summaries for every program and every element type.
The element type is described by its size `sz` and alignment `al`, the memory of the `Vec` by `vecHdr` and
`VecBuf` (`Proof/VecLayout.lean`). The `Vec` may lie anywhere in an allocation `kx` (`dl` before it, `dr` after
it): a local, a field, a box.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`Vec::<T>::new()`**: the `Vec` that never allocated (capacity 0, the dangling pointer `al`, length 0);
nothing else changes. -/
theorem vecNew_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecNew.Names) (al : Nat) (hb : VecNew.Body prog ns al) (hp : VecNew.Ptrs fp ns) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr al none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩])
          acc ({ func := VecNew.Vec_new ns al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 acc cf callers nb ub c out  hk hslot hr h0 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e4 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e5 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_return

/-- **`Vec::<T>::len(&self)`**: the length; nothing else changes. `M` is the bound of the `Vec`'s invariant that
`std` asserts (`isize::MAX` divided by the size of `T`). -/
theorem vecLen_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecLen.Names) (M : Int) (hb : VecLen.Body prog ns M) (hp : VecLen.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 ≤ n →
      n ≤ M →
      n < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes n) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecLen.Vec_len ns M) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap n hk hslot hr h0 h1 hX hdl hax hrk hn0 hnM hn1
  subst hk
  minirust_open hb hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpb⟩ : ∃ p0 p1 p2 p3 p4 p5 p6 p7, vecPtr al p = [p0, p1, p2, p3, p4, p5, p6, p7] := by
    rcases p with _ | ⟨kb, ab⟩ <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [hpb] at hX
  clear hpb
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

/-- **`Vec::<T>::is_empty(&self)`**. -/
theorem vecIsEmpty_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIsEmpty.Names) (M : Int) (hb : VecIsEmpty.Body prog ns M) (hp : VecIsEmpty.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 ≤ n →
      n ≤ M →
      n < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if n = 0 then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecIsEmpty.Vec_is_empty ns M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap n hk hslot hr h0 h1 hX hdl hax hrk hn0 hnM hn1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  minirust_call' (vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al) entering 2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_run 24 then minirust_return

/-- **`RawVec::<T>::ptr(&self)`**: the buffer's pointer. -/
theorem rawVecPtr_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecPtr.Names)  (hb : RawVecPtr.Body prog ns) (hp : RawVecPtr.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RawVecPtr.RawVec_ptr ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap n hk hslot hr h0 h1 hX hdl hax hrk hp0 hp1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_run 24 then minirust_return

/-- **`Vec::<T>::as_ptr(&self)`**: the buffer's pointer. -/
theorem vecAsPtr_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecAsPtr.Names)  (hb : VecAsPtr.Body prog ns) (hp : VecAsPtr.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecAsPtr.Vec_as_ptr ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap n hk hslot hr h0 h1 hX hdl hax hrk hp0 hp1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RawVecPtr.RawVec_ptr]
  minirust_call' (rawVecPtr_summary o prog gp fp vp ns.RawVecPtr h_RawVecPtr p_RawVecPtr al) entering 2
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [soloMachine, vecPtr, vecAddr, u64Bytes, ptrBytes] at *
    minirust_run 24 then minirust_return

/-- **`Vec::<T>::as_mut_ptr(&mut self)`**: the buffer's pointer. -/
theorem vecAsMutPtr_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecAsMutPtr.Names)  (hb : VecAsMutPtr.Body prog ns) (hp : VecAsMutPtr.Ptrs fp ns) (al : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap n : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p →
      vecAddr al p < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecAsMutPtr.Vec_as_mut_ptr ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap n hk hslot hr h0 h1 hX hdl hax hrk hp0 hp1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RawVecPtr.RawVec_ptr]
  minirust_call' (rawVecPtr_summary o prog gp fp vp ns.RawVecPtr h_RawVecPtr p_RawVecPtr al) entering 2
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    simp only [soloMachine, vecPtr, vecAddr, u64Bytes, ptrBytes] at *
    minirust_run 24 then minirust_return

end MiniRust.Library
