import MiniRustLean.Library.BoxNew

/-!
# `Option<Box<Node>>`'s helpers, in every program

Summaries of the `Option` methods VerificationGym's list translations call (bundles in
`Library/Bundles.lean`, fns 5-12 of `rust/lib.json`): `take`, `is_some`, `is_none`, `as_ref`,
`as_mut`, and `unwrap` on `Option<Box<Node>>`, `Option<&Box<Node>>` and `Option<&mut Box<Node>>`.

The methods that take `&self`/`&mut self` reach the option (8 bytes, the null niche) anywhere in
an allocation `kx` of any kind: its data is `dl ++ optPtrBytes nx ++ dr` and `self` points to
offset `dl.length`, so one summary serves a local `Option<Box<Node>>` (`dl = dr = []`), a list
node's `next` (`dl = i64Bytes v`) and a tree node's children. `nx` is null or a pointer that
`Box` validity accepts (`BoxTarget`, `Library/BoxNew.lean`); for `take`, which loads the old
value, it may even point to `kx` itself. The steps read and write the option through
`List.drop`/`List.take` of `dl ++ …`: the list lemmas for that are local `minirust_simps` here.

`unwrap` has a summary for `Some` only (`None` panics).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- loads and stores of the option at offset `dl.length` of `dl ++ … ++ dr`
attribute [local minirust_simps] List.drop_left List.take_left' List.drop_append_of_le_length
  List.take_append_of_le_length List.drop_length List.take_length

/-- `Option::<Box<Node>>::take`'s frame right after the `Call` (block 3 is its start block): the
return place `x0` and the argument `self` at `x1`, allocations `k` and `k + 1`. -/
def optionTakeFrame (ns : OptionTakeNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionTakeNode.Option_take ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`Option::<Box<Node>>::take(self)`** with `self` pointing to `nx` (offset `dl.length` of
allocation `kx`): the call returns `nx`, the option at `self` is `None` afterwards, every other
byte and allocation of the caller is unchanged and the call's own allocations are dead. -/
theorem optionTake_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionTakeNode.Names) (hb : OptionTakeNode.Body prog ns)
    (hp : OptionTakeNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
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
      BoxTarget pre nx →
      Reaches o (CallExit prog gp fp vp
          (pre.set kx ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8
          (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (optionTakeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
    simp only [soloMachine, optionTakeFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨⟨hn0, hn1, hn2⟩, dn, kdn, hdn, hNn⟩ := hN
    by_cases hxn : kx = kn
    · -- `next` points to the start of the option's own allocation (a cycle)
      subst hxn
      have he := hX.symm.trans hNn
      simp only [Option.some.injEq, Allocation.mk.injEq, true_and, and_true] at he
      obtain ⟨hd, rfl, rfl⟩ := he
      have hlen : dl.length + 8 + dr.length = 16 := by
        have := congrArg Array.size hd; simp only [List.size_toArray, List.length_append,
          optPtrBytes_length] at this; omega
      clear hNn hd
      simp only [soloMachine, optionTakeFrame, ptrBytes, optPtrBytes, Array.replicate,
        List.replicate_succ, List.replicate_zero] at hX hX' ⊢
      minirust_run 24 then minirust_return
    · have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hNn).1
      have hNn' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, kdn, true, ()⟩ :=
        fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hNn)
      simp only [soloMachine, optionTakeFrame, ptrBytes, optPtrBytes, Array.replicate,
        List.replicate_succ, List.replicate_zero] at hX hX' ⊢
      minirust_run 24 then minirust_return

/-- `Option::<Box<Node>>::is_some`'s frame right after the `Call` (block 4 is its start block). -/
def isSomeFrame (ns : OptionIsSomeNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionIsSomeNode.Option_is_some ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- `Option::<Box<Node>>::is_none`'s frame right after the `Call` (block 2 is its start block). -/
def isNoneFrame (ns : OptionIsNoneNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionIsNoneNode.Option_is_none ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- `Option::<Box<Node>>::as_ref`'s frame right after the `Call` (block 5 is its start block). -/
def asRefFrame (ns : OptionAsRefNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionAsRefNode.Option_as_ref ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- `Option::<Box<Node>>::as_mut`'s frame right after the `Call` (block 5 is its start block). -/
def asMutFrame (ns : OptionAsMutNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionAsMutNode.Option_as_mut ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- `Option::<&Box<Node>>::unwrap`'s frame right after the `Call` (block 5 is its start block). -/
def unwrapRefFrame (ns : OptionUnwrapRefNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionUnwrapRefNode.Option_unwrap ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- `Option::<&mut Box<Node>>::unwrap`'s frame right after the `Call` (block 5 is its start block). -/
def unwrapMutFrame (ns : OptionUnwrapMutNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionUnwrapMutNode.Option_unwrap ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- `Option::<Box<Node>>::unwrap`'s frame right after the `Call` (block 5 is its start block). -/
def unwrapFrame (ns : OptionUnwrapNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionUnwrapNode.Option_unwrap ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`Option::<Box<Node>>::is_some(&self)`** with `self` pointing to `nx` (offset `dl.length` of
allocation `kx`): returns whether `nx` is `Some`; nothing else changes. -/
theorem optionIsSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionIsSomeNode.Names) (hb : OptionIsSomeNode.Body prog ns) (hp : OptionIsSomeNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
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
      BoxTarget pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if nx.isSome then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (isSomeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
    simp only [isSomeFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨⟨hn0, hn1, hn2⟩, dn, kdn, hdn, hNn⟩ := hN
    simp only [isSomeFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return

/-- **`Option::<Box<Node>>::is_none(&self)`**: returns whether `nx` is `None`; nothing else
changes. -/
theorem optionIsNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionIsNoneNode.Names) (hb : OptionIsNoneNode.Body prog ns) (hp : OptionIsNoneNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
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
      BoxTarget pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if nx.isSome then 0 else 1) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (isNoneFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
    simp only [isNoneFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨⟨hn0, hn1, hn2⟩, dn, kdn, hdn, hNn⟩ := hN
    simp only [isNoneFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return

/-- **`Option::<Box<Node>>::as_ref(&self)`**: `None` for `None`, otherwise `Some(&box)`, a
reference to the option's own bytes (the `Box` is its only field); nothing else changes. -/
theorem optionAsRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionAsRefNode.Names) (hb : OptionAsRefNode.Body prog ns) (hp : OptionAsRefNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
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
      BoxTarget pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes (nx.map fun _ => (kx, ax + dl.length))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (asRefFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
    simp only [asRefFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨⟨hn0, hn1, hn2⟩, dn, kdn, hdn, hNn⟩ := hN
    simp only [asRefFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return

/-- **`Option::<Box<Node>>::as_mut(&mut self)`**: as `as_ref`, with a mutable reference. -/
theorem optionAsMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionAsMutNode.Names) (hb : OptionAsMutNode.Body prog ns) (hp : OptionAsMutNode.Ptrs fp ns) (nx : Option (Nat × Int)) :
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
      BoxTarget pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes (nx.map fun _ => (kx, ax + dl.length))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (asMutFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
    simp only [asMutFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨⟨hn0, hn1, hn2⟩, dn, kdn, hdn, hNn⟩ := hN
    simp only [asMutFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return

/-- **`Option::<&Box<Node>>::unwrap(Some(p))`**: returns `p`, a reference that must be
dereferenceable (8 bytes inside a live allocation `kp`, aligned); nothing else changes. `None`
panics and has no summary. -/
theorem optionUnwrapRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionUnwrapRefNode.Names) (hb : OptionUnwrapRefNode.Body prog ns) (hp : OptionUnwrapRefNode.Ptrs fp ns) (kp : Nat) (ap : Int) :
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
          acc (unwrapRefFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
  simp only [unwrapRefFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

/-- **`Option::<&mut Box<Node>>::unwrap(Some(p))`**: as `optionUnwrapRef_summary`. -/
theorem optionUnwrapMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionUnwrapMutNode.Names) (hb : OptionUnwrapMutNode.Body prog ns) (hp : OptionUnwrapMutNode.Ptrs fp ns) (kp : Nat) (ap : Int) :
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
          acc (unwrapMutFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
  simp only [unwrapMutFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

/-- **`Option::<Box<Node>>::unwrap(Some(b))`**: returns the box `b` (a `BoxTarget`); nothing
else changes. -/
theorem optionUnwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionUnwrapNode.Names) (hb : OptionUnwrapNode.Body prog ns) (hp : OptionUnwrapNode.Ptrs fp ns) (kn : Nat) (an : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      BoxTarget pre (some (kn, an)) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (unwrapFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hN
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨⟨hn0, hn1, hn2⟩, dn, kdn, hdn, hNn⟩ := hN
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hNn).1
  have hNn' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hNn)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [unwrapFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

end MiniRust.Library
