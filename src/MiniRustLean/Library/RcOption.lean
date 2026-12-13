import MiniRustLean.Library.BundlesRc

/-!
# `Option<Rc<RefCell<Node>>>`'s helpers, in every program

Summaries of the `Option` methods VerificationGym's translations of shared chains call (bundles
in `Library/BundlesRc.lean`): `take`, `is_some`, `is_none`, `as_ref`, and `unwrap` on
`Option<Rc<RefCell<Node>>>` and `Option<&Rc<RefCell<Node>>>`, as `Library/Option.lean` for
`Option<Box<Node>>`, whose proofs these follow. The option is anywhere in an allocation (a local,
a node's `next`, a header's `head`). An `Rc` holds a `NonNull` pointer, which validity does not
require to point anywhere: the option only has to be `None` or a non-null address (`RcPtr`).

`unwrap` has a summary for `Some` only (`None` panics).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Sublist

/-- An `Option<Rc<_>>` (or `Option<Weak<_>>`) as a pointer: `None`, or a non-null address in
range (its bytes decode as `Some`). -/
def RcPtr (nx : Option (Nat × Int)) : Prop :=
  ∀ k a, nx = some (k, a) → 0 < a ∧ a < 18446744073709551616

/-- `Option::<Rc<RefCell<Node>>>::take`'s frame right after the `Call` (block 3 is its start block): the
return place `x0` and the argument `self` at `x1`, allocations `k` and `k + 1`. -/
def rcTakeFrame (ns : OptRcTakeNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptRcTakeNode.Option_take ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`Option::<Rc<RefCell<Node>>>::take(self)`** with `self` pointing to `nx` (offset `dl.length` of
allocation `kx`): the call returns `nx`, the option at `self` is `None` afterwards, every other
byte and allocation of the caller is unchanged and the call's own allocations are dead. -/
theorem optRcTake_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcTakeNode.Names) (hb : OptRcTakeNode.Body prog ns)
    (hp : OptRcTakeNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      RcPtr nx →
      Reaches o (CallExit prog gp fp vp
          (pre.set kx ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8
          (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcTakeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hdl hax hrk hN
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  cases nx with
  | none =>
    simp only [soloMachine, rcTakeFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨hn0, hn1⟩ := hN kn an rfl
    simp only [soloMachine, rcTakeFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return

/-- `Option::<Rc<RefCell<Node>>>::is_some`'s frame right after the `Call` (block 4 is its start block). -/
def rcIsSomeFrame (ns : OptRcIsSomeNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptRcIsSomeNode.Option_is_some ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- `Option::<Rc<RefCell<Node>>>::is_none`'s frame right after the `Call` (block 2 is its start block). -/
def rcIsNoneFrame (ns : OptRcIsNoneNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptRcIsNoneNode.Option_is_none ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- `Option::<Rc<RefCell<Node>>>::as_ref`'s frame right after the `Call` (block 5 is its start block). -/
def rcAsRefFrame (ns : OptRcAsRefNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptRcAsRefNode.Option_as_ref ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- `Option::<&Rc<RefCell<Node>>>::unwrap`'s frame right after the `Call` (block 5 is its start block). -/
def rcUnwrapRefFrame (ns : OptRcUnwrapRefNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptRcUnwrapRefNode.Option_unwrap ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- `Option::<Rc<RefCell<Node>>>::unwrap`'s frame right after the `Call` (block 5 is its start block). -/
def rcUnwrapFrame (ns : OptRcUnwrapNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptRcUnwrapNode.Option_unwrap ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`Option::<Rc<RefCell<Node>>>::is_some(&self)`** with `self` pointing to `nx` (offset `dl.length` of
allocation `kx`): returns whether `nx` is `Some`; nothing else changes. -/
theorem optRcIsSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcIsSomeNode.Names) (hb : OptRcIsSomeNode.Body prog ns) (hp : OptRcIsSomeNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 1 1 →
      0 < raddr → raddr + 1 < 18446744073709551616 →
      0 < x0 → x0 + 1 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      RcPtr nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if nx.isSome then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcIsSomeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr' hr'' h0' h0''
    h1 h1' h1'' hX hdl hax hrk hN
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  cases nx with
  | none =>
    simp only [rcIsSomeFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨hn0, hn1⟩ := hN kn an rfl
    simp only [rcIsSomeFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return

/-- **`Option::<Rc<RefCell<Node>>>::is_none(&self)`**: returns whether `nx` is `None`; nothing else
changes. -/
theorem optRcIsNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcIsNoneNode.Names) (hb : OptRcIsNoneNode.Body prog ns) (hp : OptRcIsNoneNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 1 1 →
      0 < raddr → raddr + 1 < 18446744073709551616 →
      0 < x0 → x0 + 1 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      RcPtr nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if nx.isSome then 0 else 1) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcIsNoneFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr' hr'' h0' h0''
    h1 h1' h1'' hX hdl hax hrk hN
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  cases nx with
  | none =>
    simp only [rcIsNoneFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨hn0, hn1⟩ := hN kn an rfl
    simp only [rcIsNoneFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return

/-- **`Option::<Rc<RefCell<Node>>>::as_ref(&self)`**: `None` for `None`, otherwise `Some(&rc)`, a
reference to the option's own bytes (the `Box` is its only field); nothing else changes. -/
theorem optRcAsRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcAsRefNode.Names) (hb : OptRcAsRefNode.Body prog ns) (hp : OptRcAsRefNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      RcPtr nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes (nx.map fun _ => (kx, ax + dl.length))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcAsRefFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hdl hax hrk hN
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  cases nx with
  | none =>
    simp only [rcAsRefFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨hn0, hn1⟩ := hN kn an rfl
    simp only [rcAsRefFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 80 then minirust_return

/-- **`Option::<&Rc<RefCell<Node>>>::unwrap(Some(p))`**: returns `p`, a reference that must be
dereferenceable (8 bytes inside a live allocation `kp`, aligned); nothing else changes. `None`
panics and has no summary. -/
theorem optRcUnwrapRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcUnwrapRefNode.Names) (hb : OptRcUnwrapRefNode.Body prog ns) (hp : OptRcUnwrapRefNode.Ptrs fp ns) (kp : Nat) (ap : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (d : List (AbstractByte BasicProvenance)) (a : Int) (al : Nat) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kp]? = some ⟨d.toArray, a, al, kd, true, ()⟩ → a ≤ ap → ap + 8 ≤ a + d.length →
      ap % 8 = 0 → 0 < ap → ap + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kp ap).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcUnwrapRefFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out d a al kd hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hP ha hap hap0 hap1 hap2
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkp : kp < pre.length := (List.getElem?_eq_some_iff.mp hP).1
  have hP' : ∀ hh : kp < pre.length, pre[kp] = ⟨d.toArray, a, al, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hP)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [rcUnwrapRefFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 80 then minirust_return

/-- **`Option::<Rc<RefCell<Node>>>::unwrap(Some(b))`**: returns the `Rc` `b`; nothing
else changes. -/
theorem optRcUnwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcUnwrapNode.Names) (hb : OptRcUnwrapNode.Body prog ns) (hp : OptRcUnwrapNode.Ptrs fp ns) (kn : Nat) (an : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      0 < an → an < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcUnwrapFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hn0 hn1
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [rcUnwrapFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 80 then minirust_return

end MiniRust.Library
