import MiniRustLean.Library.RcWeakCounts

/-!
# `Weak::<RefCell<T>>::upgrade` and `Option::and_then` over it, in every program

`Some` of the same pointer, the strong count plus one, while the value is alive (strong count
positive); `None`, with nothing changed, when it was dropped (strong count `0`) or the `Weak` is
dangling. For every payload (bundles in `Library/BundlesRcWeak.lean`).
`Option::<&Weak<_>>::and_then(Weak::upgrade)` has the function's name as a zero-sized argument
(`node.prev.as_ref().and_then(Weak::upgrade)`, SV-0031, SV-0038).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- **`Weak::<RefCell<T>>::upgrade(&self)`, the value still alive**: `self` points to a `Weak`
(offset `dl.length` of allocation `kx`) to the node `kn` with strong count `s ≥ 1`: the strong
count is `s + 1` and the call returns `Some(rc)`, the same pointer. -/
theorem weakUpgradeSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakUpgrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakUpgrade.Body prog ns pt sT sR sI) (hp : WeakUpgrade.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → kn ≠ r → 0 < s → s + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakUpgrade.Weak_upgrade ns pt sT sR sI) 16 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr hxn hN hdn hszR hsz hsz8 hsz2
    han hnr hs hs'
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hl : ((u64Bytes s).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have han' : BoxAddr an (dn.length + 8) := by rw [hdn]; exact han
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakInnerO.Weak_inner] (weakInnerO_summary o prog gp fp vp ns.WeakInnerO pt sT sR sI
    h_WeakInnerO p_WeakInnerO kn an ((u64Bytes s).toList ++ dn) kdn kx ax kd dl dr) entering 2
  minirust_call_at [WeakStrong.WeakInner_strong] (weakStrong_summary o prog gp fp vp ns.WeakStrong
    h_WeakStrong p_WeakStrong kn an s dn kdn) entering 2
  simp only [u64Bytes] at ⊢
  minirust_call_at [WeakIncStrong.WeakInner_inc_strong] (weakIncStrong_summary o prog gp fp vp ns.WeakIncStrong
    h_WeakIncStrong p_WeakIncStrong kn an s dn kdn) entering 2
  minirust_run 200
  minirust_exit

/-- **`Weak::<RefCell<T>>::upgrade(&self)`, the value already dropped** (strong count `0`, the node
kept by its `Weak`s): returns `None`; nothing changes. -/
theorem weakUpgradeDead_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakUpgrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakUpgrade.Body prog ns pt sT sR sI) (hp : WeakUpgrade.Ptrs fp ns)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      pre[kn]? = some ⟨((u64Bytes 0).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → kn ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakUpgrade.Weak_upgrade ns pt sT sR sI) 16 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr hN hdn hszR hsz hsz8 hsz2
    han hnr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hl : ((u64Bytes (0 : Nat)).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have han' : BoxAddr an (dn.length + 8) := by rw [hdn]; exact han
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakInnerO.Weak_inner] (weakInnerO_summary o prog gp fp vp ns.WeakInnerO pt sT sR sI
    h_WeakInnerO p_WeakInnerO kn an ((u64Bytes (0 : Nat)).toList ++ dn) kdn kx ax kd dl dr) entering 2
  minirust_call_at [WeakStrong.WeakInner_strong] (weakStrong_summary o prog gp fp vp ns.WeakStrong
    h_WeakStrong p_WeakStrong kn an 0 dn kdn) entering 2
  simp only [u64Bytes] at ⊢
  minirust_run 200
  simp only [optPtrBytes_none] at ⊢
  minirust_exit

/-- **`Weak::<RefCell<T>>::upgrade(&self)`, a dangling `Weak`** (`Weak::new()`): returns `None`;
nothing changes. -/
theorem weakUpgradeDangling_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakUpgrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakUpgrade.Body prog ns pt sT sR sI) (hp : WeakUpgrade.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ weakDangling ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakUpgrade.Weak_upgrade ns pt sT sR sI) 16 k x0 x1 nb ub r raddr :: cf :: callers)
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
  simp only [optPtrBytes_none] at ⊢
  minirust_exit

/-- **`Option::<&Weak<RefCell<T>>>::and_then(self, Weak::upgrade)`, the value still alive**: the
option is `Some` of a reference to a `Weak` (offset `dl.length` of allocation `kx`) to the node `kn`
with strong count `s ≥ 1`: as `weakUpgradeSome_summary`. -/
theorem optAndThenUpgradeSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptAndThenUpgrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptAndThenUpgrade.Body prog ns pt sT sR sI) (hp : OptAndThenUpgrade.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 → LocalAddr x2 1 0 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → kn ≠ r → 0 < s → s + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (OptAndThenUpgrade.Weak_upgrade_ ns pt sT sR sI) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hX hdl hax hxr hxn hN hdn hszR hsz hsz8
    hsz2 han hnr hs hs'
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame2] at ⊢
  minirust_call_at [WeakUpgrade.Weak_upgrade] (weakUpgradeSome_summary o prog gp fp vp ns.WeakUpgrade pt sT sR sI
    h_WeakUpgrade p_WeakUpgrade kn an s dn kdn kx ax kd dl dr) entering 2
  minirust_run 80
  minirust_exit

/-- **`Option::<&Weak<RefCell<T>>>::and_then(self, Weak::upgrade)`, the value already dropped**
(strong count `0`): returns `None`; nothing changes. -/
theorem optAndThenUpgradeDead_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptAndThenUpgrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptAndThenUpgrade.Body prog ns pt sT sR sI) (hp : OptAndThenUpgrade.Ptrs fp ns)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 → LocalAddr x2 1 0 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      pre[kn]? = some ⟨((u64Bytes 0).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → kn ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (OptAndThenUpgrade.Weak_upgrade_ ns pt sT sR sI) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hX hdl hax hxr hN hdn hszR hsz hsz8
    hsz2 han hnr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame2] at ⊢
  minirust_call_at [WeakUpgrade.Weak_upgrade] (weakUpgradeDead_summary o prog gp fp vp ns.WeakUpgrade pt sT sR sI
    h_WeakUpgrade p_WeakUpgrade kn an dn kdn kx ax kd dl dr) entering 2
  simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 80
  minirust_exit

/-- **`Option::<&Weak<RefCell<T>>>::and_then(self, Weak::upgrade)`, a dangling `Weak`**: returns
`None`; nothing changes. -/
theorem optAndThenUpgradeDangling_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptAndThenUpgrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptAndThenUpgrade.Body prog ns pt sT sR sI) (hp : OptAndThenUpgrade.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 → LocalAddr x2 1 0 →
      pre[kx]? = some ⟨(dl ++ weakDangling ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (OptAndThenUpgrade.Weak_upgrade_ ns pt sT sR sI) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hX hdl hax hxr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [weakDangling, List.replicate_succ, List.replicate_zero] at hX
  minirust_facts
  simp only [callFrame2] at ⊢
  minirust_call_at [WeakUpgrade.Weak_upgrade] (weakUpgradeDangling_summary o prog gp fp vp ns.WeakUpgrade pt sT sR sI
    h_WeakUpgrade p_WeakUpgrade kx ax kd dl dr) entering 2
  simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 80
  minirust_exit

/-- **`Option::<&Weak<RefCell<T>>>::and_then(self, Weak::upgrade)`, `None`**: returns `None`;
nothing changes. -/
theorem optAndThenUpgradeNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptAndThenUpgrade.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptAndThenUpgrade.Body prog ns pt sT sR sI) (hp : OptAndThenUpgrade.Ptrs fp ns) :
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
          acc (callFrame2 (OptAndThenUpgrade.Weak_upgrade_ ns pt sT sR sI) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers)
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
