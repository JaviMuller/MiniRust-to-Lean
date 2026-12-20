import MiniRustLean.Library.BundlesRcWeak

/-!
# `Weak`'s counters and the dangling `Weak`, in every program

What `Rc::downgrade`, `Weak::upgrade` and `Weak::clone` call (bundles in
`Library/BundlesRcWeak.lean`): `WeakInner`'s `strong`, `inc_strong` and `inc_weak` (independent of
the payload; a count that would overflow aborts and has no summary), and `Weak::inner` on a
dangling `Weak` (`Weak::new()`); on a live node it is `weakInnerO_summary`
(`Library/RcWeakDropOwned.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- `callFrame1` (`Proof/Drop.lean`) for a function of two arguments: local `2` (the second
argument, at `x2`) is the caller's allocation `k + 2`. -/
def callFrame2 (f : Function) (b : Nat) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- The bytes of a dangling `Weak` (`Weak::new()`): the address `usize::MAX`, no provenance. -/
def weakDangling : List (AbstractByte BasicProvenance) := List.replicate 8 (.Init 255 none)

/-- The bytes of `None : Option<WeakInner<'_>>` as the callee leaves them: a null first reference, the
rest uninitialised. -/
def weakInnerNone : List (AbstractByte BasicProvenance) :=
  List.replicate 8 (.Init 0 none) ++ List.replicate 8 .Uninit

theorem weakDangling_length : weakDangling.length = 8 := rfl

/-- **`<WeakInner<'_> as RcInnerPtr>::strong(&self)`**: `self` points to a `WeakInner` (allocation
`ki`) of the node `kn`; the strong count `s`; nothing changes. -/
theorem weakStrong_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakStrong.Names) (hb : WeakStrong.Body prog ns) (hp : WeakStrong.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (ki : Nat) (ai : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[ki]? = some ⟨(ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray, ai, 8, .Stack, true, ()⟩ →
      LocalAddr ai 8 16 → ki ≠ r →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ → 8 ≤ dn.length →
      BoxAddr an (dn.length + 8) → kn ≠ r → s < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ki ai).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakStrong.WeakInner_strong ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hI hai hir hN hdn han hnr hs
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at *
  minirust_run 400 then minirust_return

/-- **`<WeakInner<'_> as RcInnerPtr>::inc_strong(&self)`**: the node `kn`'s strong count goes from
`s ≥ 1` to `s + 1` (no overflow: `Rc` aborts there). -/
theorem weakIncStrong_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakIncStrong.Names) (hb : WeakIncStrong.Body prog ns) (hp : WeakIncStrong.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (ki : Nat) (ai : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      pre[ki]? = some ⟨(ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray, ai, 8, .Stack, true, ()⟩ →
      LocalAddr ai 8 16 → ki ≠ r → ki ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ → 8 ≤ dn.length →
      BoxAddr an (dn.length + 8) → kn ≠ r → 0 < s → s + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ki ai).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakIncStrong.WeakInner_inc_strong ns) 9 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hI hai hir hin hN hdn han hnr hs hs'
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakStrong.WeakInner_strong]
    (weakStrong_summary o prog gp fp vp ns.WeakStrong h_WeakStrong p_WeakStrong kn an s dn kdn ki ai) entering 2
  simp only [u64Bytes] at ⊢
  minirust_run 400
  minirust_exit

/-- **`<WeakInner<'_> as RcInnerPtr>::inc_weak(&self)`**: the node `kn`'s weak count goes from
`w ≥ 1` to `w + 1` (no overflow: `Rc` aborts there). -/
theorem weakIncWeak_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakIncWeak.Names) (hb : WeakIncWeak.Body prog ns) (hp : WeakIncWeak.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (ki : Nat) (ai : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      pre[ki]? = some ⟨(ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray, ai, 8, .Stack, true, ()⟩ →
      LocalAddr ai 8 16 → ki ≠ r → ki ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      BoxAddr an (dn.length + 16) → kn ≠ r → s < 18446744073709551616 → 0 < w →
      w + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ki ai).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakIncWeak.WeakInner_inc_weak ns) 9 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hI hai hir hin hN han hnr hs hw hw'
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [WeakWeak.WeakInner_weak]
    (weakWeak_summary o prog gp fp vp ns.WeakWeak h_WeakWeak p_WeakWeak kn an s w dn kdn ki ai) entering 2
  simp only [u64Bytes] at ⊢
  minirust_run 400
  minirust_exit

/-- **`Weak::<RefCell<T>>::inner(&self)`, a dangling `Weak`**: returns `None`; nothing changes. -/
theorem weakInnerODangling_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakInnerO.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakInnerO.Body prog ns pt sT sR sI) (hp : WeakInnerO.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ weakDangling ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          weakInnerNone.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakInnerO.Weak_inner ns pt sT sR sI) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hX hdl hax hxr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [weakDangling, List.replicate_succ, List.replicate_zero] at hX
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, weakInnerNone, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_run 400 then minirust_return

end MiniRust.Library
