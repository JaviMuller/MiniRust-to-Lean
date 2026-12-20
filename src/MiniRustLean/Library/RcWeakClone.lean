import MiniRustLean.Library.RcWeakCounts
import MiniRustLean.Library.RcOption

/-!
# `Weak::<RefCell<T>>::clone` and `Option<Weak<_>>`'s `clone`, `as_ref` and `unwrap`

`Weak::clone` adds one to the weak count and returns the same pointer; a dangling `Weak` is copied.
`Option::<&Weak<_>>::unwrap` is `optRcUnwrapRef_summary` (`Library/RcOption.lean`): the same body.
Bundles in `Library/BundlesRcWeak.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- `minirust_call`'s discharger for a local of the caller allocated after a callee's junk: its
lookup past the caller's allocations and the junk, its bytes literal. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (simp [getElem?_append_length_add, ptrBytes]; done))

/-- **`<Weak<RefCell<T>> as Clone>::clone(&self)`**: `self` points to a `Weak` (offset `dl.length` of
allocation `kx`) to the node `kn` with weak count `w`: the weak count is `w + 1` and the call
returns the same pointer, whatever the strong count `s`. -/
theorem weakCloneLive_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakClone.Body prog ns pt sT sR sI) (hp : WeakClone.Ptrs fp ns)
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
          acc (callFrame1 (WeakClone.Weak_clone ns pt sT sR sI) 7 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr hxn hN hdn hszR hsz hsz8
    hsz2 han hnr hs hw hw'
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hl : ((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have han' : BoxAddr an (dn.length + 16) := by rw [hdn]; exact han
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakInnerO.Weak_inner] (weakInnerO_summary o prog gp fp vp ns.WeakInnerO pt sT sR sI
    h_WeakInnerO p_WeakInnerO kn an ((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn) kdn kx ax kd dl dr) entering 2
  minirust_call_at [WeakIncWeak.WeakInner_inc_weak] (weakIncWeak_summary o prog gp fp vp ns.WeakIncWeak
    h_WeakIncWeak p_WeakIncWeak kn an s w dn kdn) entering 2
  minirust_run 200
  minirust_exit

/-- **`<Weak<RefCell<T>> as Clone>::clone(&self)`, a dangling `Weak`** (`Weak::new()`): returns a
dangling `Weak`; nothing changes. -/
theorem weakCloneDangling_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakClone.Body prog ns pt sT sR sI) (hp : WeakClone.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ weakDangling ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 weakDangling.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakClone.Weak_clone ns pt sT sR sI) 7 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [weakDangling, List.replicate_succ, List.replicate_zero] at hX
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakInnerO.Weak_inner] (weakInnerODangling_summary o prog gp fp vp ns.WeakInnerO pt sT sR sI
    h_WeakInnerO p_WeakInnerO kx ax kd dl dr) entering 2
  simp only [weakInnerNone, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_run 200
  simp only [weakDangling, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_exit

/-- **`<Option<Weak<RefCell<T>>> as Clone>::clone(&self)`** with `self` pointing to `Some` of a
`Weak` to the node `kn`: as `weakCloneLive_summary`. -/
theorem optWeakCloneLive_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakClone.Body prog ns pt sT sR sI) (hp : OptWeakClone.Ptrs fp ns)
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
          acc (callFrame1 (OptWeakClone.Option_clone ns pt sT sR sI) 6 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr hxn hN hdn hszR hsz hsz8
    hsz2 han hnr hs hw hw'
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakClone.Weak_clone] (weakCloneLive_summary o prog gp fp vp ns.WeakClone pt sT sR sI
    h_WeakClone p_WeakClone kn an s w dn kdn kx ax kd dl dr) entering 2
  minirust_run 40
  minirust_exit

/-- **`<Option<Weak<RefCell<T>>> as Clone>::clone(&self)`, `Some` of a dangling `Weak`**: returns
the same; nothing changes. -/
theorem optWeakCloneDangling_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakClone.Body prog ns pt sT sR sI) (hp : OptWeakClone.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ weakDangling ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 weakDangling.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptWeakClone.Option_clone ns pt sT sR sI) 6 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [weakDangling, List.replicate_succ, List.replicate_zero] at hX
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakClone.Weak_clone] (weakCloneDangling_summary o prog gp fp vp ns.WeakClone pt sT sR sI
    h_WeakClone p_WeakClone kx ax kd dl dr) entering 2
  simp only [weakDangling, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 40
  minirust_exit

/-- **`<Option<Weak<RefCell<T>>> as Clone>::clone(&self)`, `None`**: returns `None`; nothing
changes. -/
theorem optWeakCloneNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakClone.Body prog ns pt sT sR sI) (hp : OptWeakClone.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptWeakClone.Option_clone ns pt sT sR sI) 6 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero] at hX ⊢
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 40
  minirust_exit

/-- **`Option::<Weak<_>>::as_ref(&self)`**: `None` for `None`, otherwise `Some(&weak)`, a
reference to the option's own bytes; nothing else changes. -/
theorem optWeakAsRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakAsRef.Names) (hb : OptWeakAsRef.Body prog ns) (hp : OptWeakAsRef.Ptrs fp ns)
    (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → RcPtr nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (optPtrBytes (nx.map fun _ => (kx, ax + dl.length))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptWeakAsRef.Option_as_ref ns) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr h0 h1 hX hdl hax hxr hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  cases nx with
  | none =>
    simp only [callFrame1, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero] at hX ⊢
    minirust_facts
    minirust_run 80 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨hn0, hn1⟩ := hN kn an rfl
    simp only [callFrame1, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero] at hX ⊢
    minirust_facts
    minirust_run 80 then minirust_return

/-- **`Option::<Weak<_>>::unwrap(Some(w))`**: returns the `Weak` `w`; nothing else changes. `None`
panics and has no summary. -/
theorem optWeakUnwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakUnwrap.Names) (hb : OptWeakUnwrap.Body prog ns) (hp : OptWeakUnwrap.Ptrs fp ns)
    (kn : Nat) (an : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 → 0 < an → an < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptWeakUnwrap.Option_unwrap ns) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hn0 hn1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 80 then minirust_return

end MiniRust.Library
