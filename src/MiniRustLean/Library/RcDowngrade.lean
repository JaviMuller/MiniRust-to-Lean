import MiniRustLean.Library.RcWeakCounts

/-!
# `Rc::<RefCell<T>>::downgrade` and `Option::map` over it, in every program

The weak count plus one, the same pointer returned, for every payload (bundles in
`Library/BundlesRcWeak.lean`). `Option::<&Rc<_>>::map(Rc::downgrade)` has the function's name as a
zero-sized argument (`q.as_ref().map(Rc::downgrade)`, SV-0024).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- **`<RcInner<RefCell<T>> as RcInnerPtr>::inc_weak(&self)`**: the node `kn`'s weak count goes
from `w ≥ 1` to `w + 1` (no overflow: `Rc` aborts there). -/
theorem rcIncWeak_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcIncWeak.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : RcIncWeak.Body prog ns pt sT sR sI) (hp : RcIncWeak.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → kn ≠ r → s < 18446744073709551616 → 0 < w → w + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RcIncWeak.RcInner_inc_weak ns pt sT sR sI) 9 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hN hdn hszR hsz hsz8 hsz2 han hnr hs hw hw'
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [u64Bytes] at *
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 400
  minirust_exit

/-- **`Rc::<RefCell<T>>::downgrade(&self)`**: `self` points to an `Rc` (offset `dl.length` of
allocation `kx`) to the node `kn` with weak count `w`: the weak count is `w + 1`, and the call
returns the `Weak`, the same pointer; the strong count `s` and every other byte are unchanged. -/
theorem rcDowngrade_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcDowngrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : RcDowngrade.Body prog ns pt sT sR sI) (hp : RcDowngrade.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → kn ≠ r → s < 18446744073709551616 → 0 < w → w + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RcDowngrade.Rc_downgrade ns pt sT sR sI) 11 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr hxn hN hdn hszR hsz hsz8 hsz2
    han hnr hs hw hw'
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hl : ((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI h_RcInner p_RcInner
    kn an ((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn) kdn kx ax kd dl dr) entering 2
  minirust_call_at [RcIncWeak.RcInner_inc_weak] (rcIncWeak_summary o prog gp fp vp ns.RcIncWeak pt sT sR sI
    h_RcIncWeak p_RcIncWeak kn an s w dn kdn) entering 2
  minirust_run 200
  minirust_exit

/-- **`Option::<&Rc<RefCell<T>>>::map(self, Rc::downgrade)`, `Some(&rc)`**: the reference to an `Rc`
(offset `dl.length` of allocation `kx`) to the node `kn` with weak count `w`: as
`rcDowngrade_summary`, the weak count is `w + 1` and the call returns `Some` of the `Weak`. -/
theorem optMapDowngradeSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptMapDowngrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptMapDowngrade.Body prog ns pt sT sR sI) (hp : OptMapDowngrade.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 → LocalAddr x2 1 0 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → kn ≠ r → s < 18446744073709551616 → 0 < w → w + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (OptMapDowngrade.Rc_downgrade_ ns pt sT sR sI) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hX hdl hax hxr hxn hN hdn hszR hsz hsz8
    hsz2 han hnr hs hw hw'
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame2] at ⊢
  minirust_call_at [RcDowngrade.Rc_downgrade] (rcDowngrade_summary o prog gp fp vp ns.RcDowngrade pt sT sR sI
    h_RcDowngrade p_RcDowngrade kn an s w dn kdn kx ax kd dl dr) entering 2
  minirust_run 80
  minirust_exit

/-- **`Option::<&Rc<RefCell<T>>>::map(self, Rc::downgrade)`, `None`**: returns `None`; nothing
changes. -/
theorem optMapDowngradeNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptMapDowngrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptMapDowngrade.Body prog ns pt sT sR sI) (hp : OptMapDowngrade.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 → LocalAddr x2 1 0 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(optPtrBytes none).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (OptMapDowngrade.Rc_downgrade_ ns pt sT sR sI) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes] at ⊢
  minirust_run 80
  minirust_exit

end MiniRust.Library
