import MiniRustLean.Library.BundlesRc
import MiniRustLean.Proof.Compose

/-!
# `Rc<RefCell<T>>::clone` and `Option<Rc<RefCell<T>>>::clone`, in every program

The strong count plus one, the same pointer returned; `Option::clone` of `None` returns `None`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- `<Rc<RefCell<T>> as Clone>::clone`'s frame right after the `Call` (block 6 is its start
block). -/
def rcCloneFrame (ns : RcClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RcClone.Rc_clone ns pt sT sR sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

theorem rcClone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : RcClone.Body prog ns pt sT sR sI) (hp : RcClone.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI → kn ≠ kx → kn ≠ r →
      0 < s → s + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩) r raddr 8
          (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcCloneFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hdl hax hrk hN hdn hszR hsz hsz8 hsz2 han hnx hnr hs hs'
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [rcCloneFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hX hX' hN hN' ⊢
  minirust_run 400 then minirust_return

/-- `<Option<Rc<RefCell<T>>> as Clone>::clone`'s frame right after the `Call` (block 6 is its
start block). -/
def optRcCloneFrame (ns : OptRcClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptRcClone.Option_clone ns pt sT sR sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`<Option<Rc<RefCell<T>>> as Clone>::clone(&self)`** with `self` pointing to `Some` of an
`Rc` to the node `kn` (strong count `s`): as `rcClone_summary`, the strong count is `s + 1` and
the call returns the same pointer. -/
theorem optRcCloneSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : OptRcClone.Body prog ns pt sT sR sI) (hp : OptRcClone.Ptrs fp ns)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ →
      dn.length + 8 = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI → kn ≠ kx → kn ≠ r →
      0 < s → s + 1 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩) r raddr 8
          (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (optRcCloneFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hdl hax hrk hN hdn hszR hsz hsz8 hsz2 han hnx hnr hs hs'
  subst hk
  have hC := hb.RcClone; have pC := hp.RcClone
  have := hC.Rc_clone; have := pC.Rc_clone
  revert hC pC
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hC pC
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [optRcCloneFrame, soloMachine, ptrBytes] at ⊢
  minirust_call_at [RcClone.Rc_clone] (rcClone_summary o prog gp fp vp ns.RcClone pt sT sR sI hC pC kn an s dn)
    entering 2
  minirust_run 24
  minirust_exit

/-- **`<Option<Rc<RefCell<T>>> as Clone>::clone(&self)`** with `self` pointing to `None`: the
call returns `None`; nothing changes. -/
theorem optRcCloneNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcClone.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : OptRcClone.Body prog ns pt sT sR sI) (hp : OptRcClone.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (optRcCloneFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hdl hax hrk
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [optPtrBytes, List.replicate_succ, List.replicate_zero] at hX ⊢
  minirust_facts
  simp only [optRcCloneFrame, soloMachine, ptrBytes] at ⊢
  minirust_run 24
  minirust_exit

end MiniRust.Library
