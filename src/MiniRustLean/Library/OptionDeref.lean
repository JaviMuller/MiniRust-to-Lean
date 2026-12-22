import MiniRustLean.Library.BundlesBox
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose

/-!
# `Option<Box<T>>::as_deref` and `as_deref_mut`, for every `T`

As `Library/Option.lean`; a file of its own because these run longer (a `map` with a closure).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Sublist

/-- **`Option::<Box<T>>::as_deref(&self)`**: `None` for `None`, otherwise a reference to the payload, the box's
own pointer. -/
theorem optBoxAsDeref_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxAsDeref.Names) (sz : Nat) (pt : Ty) (hb : OptBoxAsDeref.Body prog ns sz pt) (hp : OptBoxAsDeref.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxAsDeref.Option_as_deref ns sz pt) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hN
  subst hk
  minirust_open hb hp
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

/-- **`Option::<Box<T>>::as_deref_mut(&mut self)`**: as `as_deref`. -/
theorem optBoxAsDerefMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxAsDerefMut.Names) (sz : Nat) (pt : Ty) (hb : OptBoxAsDerefMut.Body prog ns sz pt) (hp : OptBoxAsDerefMut.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxAsDerefMut.Option_as_deref_mut ns sz pt) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hN
  subst hk
  minirust_open hb hp
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

end MiniRust.Library
