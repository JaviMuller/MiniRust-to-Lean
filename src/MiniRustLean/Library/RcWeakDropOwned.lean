import MiniRustLean.Library.RcParts

/-!
# The drop of an owned `Weak<RefCell<T>>` that is not the last, in every program

`drop_in_place::<Weak<RefCell<T>>>` (a `Weak` field of a node, e.g. a doubly linked list's
`prev`, `Global` allocator) with `Weak::drop` inline, through `Weak::inner` (`WeakInnerO`, the
owned `Weak`) and the summaries of `Library/RcParts.lean`: the weak count `w + 2 → w + 1`,
nothing is deallocated, whatever the strong count.
-/
namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

minirust_generic_library WeakInnerO from "rust/rc.json" fn 130
  also 175 in "rust/rc2.json", 160 in "rust/rc3.json", 184 in "rust/rc3.json"

minirust_generic_library WeakDropOwned from "rust/rc.json" fn 62
  also 105 in "rust/rc2.json", 42 in "rust/rc3.json", 71 in "rust/rc3.json"
  uses WeakInnerO, WeakDecWeak, WeakWeak, LayoutForValueRc, GlobalDeallocate

/-- **`Weak::<RefCell<T>>::inner(&self)`** (an owned `Weak`, `Global` allocator): `self` points to
a `Weak` (at offset `dl.length` of allocation `kx`, e.g. a node's `prev` field), to the live node `kn`: `Some(WeakInner)` with the
addresses of the weak count (`an + 8`) and the strong count (`an`); nothing changes. -/
theorem weakInnerO_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakInnerO.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : WeakInnerO.Body prog ns pt sT sR sI) (hp : WeakInnerO.Ptrs fp ns)
    (kn : Nat) (an : Int) (dnode : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      pre[kn]? = some ⟨dnode.toArray, an, 8, kdn, true, ()⟩ → dnode.length = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI → kn ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (ptrBytes kn (an + 8) ++ ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (WeakInnerO.Weak_inner ns pt sT sR sI) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hW hdl hax hwr hN hdn hszR hsz hsz8 hsz2 han hnr
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkw : kx < pre.length := (List.getElem?_eq_some_iff.mp hW).1
  have hW' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hW)
  obtain ⟨ha0, ha1, ha2⟩ := hax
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

/-- **`drop_in_place::<Weak<RefCell<T>>>(p)`, a weak reference that is not the last**: `p`
points to a `Weak` (at offset `dl.length` of allocation `kx`) to the node `kn` with weak count `w + 2`:
the weak count is `w + 1`, nothing is deallocated. -/
theorem weakDropOwnedDec_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakDropOwned.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakDropOwned.Body prog ns pt sT sR sI) (hp : WeakDropOwned.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → s < 18446744073709551616 → w + 2 < 18446744073709551616 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (WeakDropOwned.ptr_drop_in_place ns pt sT sR sI) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk h0 h0' h1 h1' h1'' hW hdl hax hwn
    hN hdn hszR hsz hsz8 hsz2 han hs hw
  subst hk
  have hI := hb.WeakInnerO; have pI := hp.WeakInnerO
  have hD := hb.WeakDecWeak; have pD := hp.WeakDecWeak
  have hS := hb.WeakWeak; have pS := hp.WeakWeak
  have := hI.Weak_inner; have := pI.Weak_inner
  have := hD.WeakInner_dec_weak; have := pD.WeakInner_dec_weak
  have := hS.WeakInner_weak; have := pS.WeakInner_weak
  revert hI pI hD pD hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hI pI hD pD hS pS
  have hkw : kx < pre.length := (List.getElem?_eq_some_iff.mp hW).1
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hW' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hW)
  have ⟨ha0, ha1, ha2⟩ := hax
  have hN' : ∀ hh : kn < pre.length,
      pre[kn] = ⟨((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have ⟨hn0, hn1, hn2⟩ := han
  simp only [ptrBytes] at hW'
  simp only [u64Bytes] at hN'
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  have hl2 : ((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn).length = sI := by
    simp [u64Bytes]; omega
  minirust_steps_to [WeakInnerO.Weak_inner]
  minirust_call (weakInnerO_summary o prog gp fp vp ns.WeakInnerO pt sT sR sI hI pI kn an
      ((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn) kdn kx ax kd dl dr) entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [WeakDecWeak.WeakInner_dec_weak]
  minirust_call (weakDecWeak_summary o prog gp fp vp ns.WeakDecWeak hD pD kn an s (w + 1) dn kdn _ _)
    entering 2
  have hN2 : (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kn]? =
      some ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ := by
    simp [hkn]
  have hN2' : ∀ hh : kn < (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩).length,
      (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kn] =
        ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN2)
  simp only [u64Bytes] at hN2'
  simp only [soloMachine] at ⊢
  minirust_steps_to [WeakWeak.WeakInner_weak]
  minirust_call (weakWeak_summary o prog gp fp vp ns.WeakWeak hS pS kn an s (w + 1) dn kdn _ _)
    entering 2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_run 200
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitZ
  try simp only [List.append_assoc]
  refine ⟨?wdJunk, ?wdAcc, ?wdCh, ?wdHj, ?heq⟩
  case heq => congr 1 <;> rfl
  case wdHj =>
    simp only [List.forall_mem_cons, List.forall_mem_append, true_and, and_self]
    repeat' constructor
    all_goals assumption

minirust_generic_library OptWeakDrop from "rust/rc.json" fn 53
  also 96 in "rust/rc2.json", 33 in "rust/rc3.json", 62 in "rust/rc3.json", 91 in "rust/rc3.json",
    120 in "rust/rc3.json"
  uses WeakDropOwned

/-- **`drop_in_place::<Option<Weak<RefCell<T>>>>(p)`, `None`**: `p` points to a null link (at
offset `dl.length` of allocation `kx`): nothing changes. -/
theorem optWeakDropNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakDrop.Body prog ns pt sT sR sI) (hp : OptWeakDrop.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
      Reaches o (CallExitZ prog gp fp vp pre cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (OptWeakDrop.ptr_drop_in_place ns pt sT sR sI) 3 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero] at hX
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 24
  minirust_exit

/-- **`drop_in_place::<Option<Weak<RefCell<T>>>>(p)`, `Some`**: `p` points to a `Weak` (at offset
`dl.length` of allocation `kx`) to the node `kn` with weak count `w + 2`: the weak count is
`w + 1`, nothing is deallocated. -/
theorem optWeakDropSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakDrop.Body prog ns pt sT sR sI) (hp : OptWeakDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      BoxAddr an sI → s < 18446744073709551616 → w + 2 < 18446744073709551616 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (OptWeakDrop.ptr_drop_in_place ns pt sT sR sI) 3 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax hxn hN hdn hszR hsz hsz8 hsz2 han hs hw
  subst hk
  have hO := hb.WeakDropOwned; have pO := hp.WeakDropOwned
  have := hO.ptr_drop_in_place; have := pO.ptr_drop_in_place
  revert hO pO
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hO pO
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hknl : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_call_at [WeakDropOwned.ptr_drop_in_place] (weakDropOwnedDec_summary o prog gp fp vp ns.WeakDropOwned
    pt sT sR sI hO pO kn an s w dn kdn kx ax kd dl dr) entering 2
  minirust_run 24
  minirust_exit

end MiniRust.Library
