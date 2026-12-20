import MiniRustLean.Library.BundlesRc
import MiniRustLean.Proof.Compose

/-!
# The parts of `Rc<RefCell<T>>`'s and `Weak`'s drop, in every program

Summaries of the small functions `Rc`'s and `Weak`'s drop call (bundles in
`Library/BundlesRc.lean`, from `rust/rc.rs`): `Rc::inner`, `RcInnerPtr::strong` and `dec_strong`,
`Weak::inner`, `WeakInner`'s `weak` and `dec_weak`, and `Layout::for_value_raw` of an
`RcInner<RefCell<T>>`. The node is `rcNodeBytes` (`Proof/LayoutRc.lean`) anywhere in memory.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- `Rc::inner`'s frame right after the `Call` (block 2 is its start block). -/
def rcInnerFrame (ns : RcInner.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RcInner.Rc_inner ns pt sT sR sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`Rc::<RefCell<T>>::inner(&self)`**: `self` points to an `Rc` (offset `dl.length` of
allocation `kx`) to the node `kn`; it returns that pointer, and nothing changes. -/
theorem rcInner_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcInner.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : RcInner.Body prog ns pt sT sR sI) (hp : RcInner.Ptrs fp ns)
    (kn : Nat) (an : Int) (dnode : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      pre[kn]? = some ⟨dnode.toArray, an, 8, kdn, true, ()⟩ → dnode.length = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI → kn ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcInnerFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hX hdl hax hxr hN hdn hszR hsz hsz8 hsz2 han hnr
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨dnode.toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨ha0, ha1, ha2⟩ := hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [rcInnerFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hX hX' ⊢
  minirust_run 400 then minirust_return

/-- `RcInnerPtr::strong`'s frame right after the `Call` (block 3 is its start block). -/
def rcStrongFrame (ns : RcStrong.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RcStrong.RcInner_strong ns pt sT sR sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`<RcInner<RefCell<T>> as RcInnerPtr>::strong(&self)`**: the strong count `s` of the node
`kn`; nothing changes. -/
theorem rcStrong_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcStrong.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : RcStrong.Body prog ns pt sT sR sI) (hp : RcStrong.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI → kn ≠ r → s < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcStrongFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hN hdn hszR hsz hsz8 hsz2 han hnr hs
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [rcStrongFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hN hN' ⊢
  minirust_run 400 then minirust_return

/-- `RcInnerPtr::dec_strong`'s frame right after the `Call` (block 4 is its start block). -/
def rcDecStrongFrame (ns : RcDecStrong.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RcDecStrong.RcInner_dec_strong ns pt sT sR sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **`<RcInner<RefCell<T>> as RcInnerPtr>::dec_strong(&self)`**: the node `kn`'s strong count
goes from `s + 1` to `s`. -/
theorem rcDecStrong_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcDecStrong.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : RcDecStrong.Body prog ns pt sT sR sI) (hp : RcDecStrong.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI → kn ≠ r → s + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩) r raddr 1 #[]
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcDecStrongFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' h0 h0' h1 h1' h1''
    hN hdn hszR hsz hsz8 hsz2 han hnr hs
  subst hk
  have hS := hb.RcStrong; have pS := hp.RcStrong
  have := hS.RcInner_strong; have := pS.RcInner_strong
  revert hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hS pS
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [rcDecStrongFrame] at ⊢
  minirust_call_at [RcStrong.RcInner_strong]
    (rcStrong_summary o prog gp fp vp ns.RcStrong pt sT sR sI hS pS kn an (s + 1) dn kdn) entering 2
  simp only [u64Bytes] at ⊢
  minirust_run 400
  minirust_exit

/-- **`Weak::<RefCell<T>, &Global>::inner(&self)`**: `self` points to a `Weak` (allocation `kw`:
the node pointer, then the `&Global`), to the live node `kn`: `Some(WeakInner)` with the
addresses of the weak count (`an + 8`) and the strong count (`an`); nothing changes. -/
theorem weakInner_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakInner.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : WeakInner.Body prog ns pt sT sR sI) (hp : WeakInner.Ptrs fp ns)
    (kn : Nat) (an : Int) (dnode : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kw : Nat) (aw : Int) (dg : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kw]? = some ⟨(ptrBytes kn an ++ dg).toArray, aw, 8, .Stack, true, ()⟩ →
      dg.length = 8 → aw % 8 = 0 → 0 < aw → aw + 16 < 18446744073709551616 → kw ≠ r →
      pre[kn]? = some ⟨dnode.toArray, an, 8, kdn, true, ()⟩ → dnode.length = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI → kn ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kw aw).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakInner.Weak_inner ns pt sT sR sI) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hW hdg haw0 haw1 haw2 hwr hN hdn hszR hsz hsz8 hsz2 han hnr
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkw : kw < pre.length := (List.getElem?_eq_some_iff.mp hW).1
  have hW' : ∀ hh : kw < pre.length, pre[kw] = ⟨(ptrBytes kn an ++ dg).toArray, aw, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hW)
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨dnode.toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [ptrBytes] at hW hW'
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_run 400 then minirust_return

/-- **`<WeakInner<'_> as RcInnerPtr>::weak(&self)`**: `self` points to a `WeakInner` (allocation
`ki`) of the node `kn`; the weak count `w`; nothing changes. -/
theorem weakWeak_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakWeak.Names) (hb : WeakWeak.Body prog ns) (hp : WeakWeak.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (ki : Nat) (ai : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[ki]? = some ⟨(ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray, ai, 8, .Stack, true, ()⟩ →
      ai % 8 = 0 → 0 < ai → ai + 16 < 18446744073709551616 → ki ≠ r →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      BoxAddr an (dn.length + 16) → kn ≠ r → s < 18446744073709551616 → w < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes w) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ki ai).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakWeak.WeakInner_weak ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hI hai0 hai1 hai2 hir hN han hnr hs hw
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hki : ki < pre.length := (List.getElem?_eq_some_iff.mp hI).1
  have hI' : ∀ hh : ki < pre.length,
      pre[ki] = ⟨(ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray, ai, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hI)
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length,
      pre[kn] = ⟨((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [ptrBytes] at hI hI'
  simp only [u64Bytes] at hN hN'
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_run 400 then minirust_return

-- The linter takes the `simp only [hround]` after the run for a no-op (it checks one goal).
set_option linter.unusedTactic false in
/-- **`Layout::for_value_raw::<RcInner<RefCell<T>>>(ptr)`**: `(size 40, align 8)` (the
`Layout` is `{ align: 8 at 0, size: 40 at 8 }`); nothing changes. -/
theorem layoutForValueRc_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : LayoutForValueRc.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : LayoutForValueRc.Body prog ns pt sT sR sI)
    (hp : LayoutForValueRc.Ptrs fp ns) (kn : Nat) (an : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 → sI % 8 = 0 → sI < 4611686018427387904 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 8).toList ++ (u64Bytes sI).toList).toArray
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (LayoutForValueRc.Layout_for_value_raw ns pt sT sR sI) 4 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' hs8 hsB h0 h0' h0'' h1 h1' h1''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  have hround : ((↑sI + 7 : Int) / 8 * 8).toNat = sI := by omega
  minirust_run 400 then (simp only [hround]; skip)
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨?_, ?_, ?_, ?hj, ?heq⟩
  case heq => rfl
  case hj => first | minirust_junk_parts | minirust_junk_dead

/-- **`<WeakInner<'_> as RcInnerPtr>::dec_weak(&self)`**: the node `kn`'s weak count goes from
`w + 1` to `w`. -/
theorem weakDecWeak_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakDecWeak.Names) (hb : WeakDecWeak.Body prog ns) (hp : WeakDecWeak.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (ki : Nat) (ai : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[ki]? = some ⟨(ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray, ai, 8, .Stack, true, ()⟩ →
      ai % 8 = 0 → 0 < ai → ai + 16 < 18446744073709551616 → ki ≠ r → ki ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      BoxAddr an (dn.length + 16) → kn ≠ r → s < 18446744073709551616 →
      w + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes w).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ki ai).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakDecWeak.WeakInner_dec_weak ns) 4 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' h0 h0' h1 h1' h1''
    hI hai0 hai1 hai2 hir hin hN han hnr hs hw
  subst hk
  have hS := hb.WeakWeak; have pS := hp.WeakWeak
  have := hS.WeakInner_weak; have := pS.WeakInner_weak
  revert hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hS pS
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hki : ki < pre.length := (List.getElem?_eq_some_iff.mp hI).1
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hN' : ∀ hh : kn < pre.length,
      pre[kn] = ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hI' : ∀ hh : ki < pre.length,
      pre[ki] = ⟨(ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray, ai, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hI)
  have hu1 : (u64Bytes ((w : Int) + 1) : Array (AbstractByte BasicProvenance)).toList.length = 8 := by simp [u64Bytes]
  have hu0 : (u64Bytes (s : Int) : Array (AbstractByte BasicProvenance)).toList.length = 8 := by simp [u64Bytes]
  have hu2 : (u64Bytes (w : Int) : Array (AbstractByte BasicProvenance)).toList.length = 8 := by simp [u64Bytes]
  obtain ⟨hn0, hn1, hn2⟩ := han
  simp only [u64Bytes] at hN'
  simp only [ptrBytes] at hI'
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [WeakWeak.WeakInner_weak]
  minirust_call (weakWeak_summary o prog gp fp vp ns.WeakWeak hS pS kn an s (w + 1) dn kdn ki ai)
    entering 2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_run 400
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_set_of_getElem? _ _ _ _ _ (Ne.symm hnr) hR]
  refine ⟨_, _, _, ?_, rfl⟩
  simp
  simp only [or_imp, forall_and, forall_eq]
  simp only [and_true]
  repeat' constructor
  all_goals intro x hx
  all_goals solve_by_elim [And.left, And.right]

end MiniRust.Library
