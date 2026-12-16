import MiniRustLean.Library.BundlesRc
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.LayoutRc

/-!
# `Rc<RefCell<T>>`'s deref, `ptr_eq`, `borrow`, `borrow_mut` and their guards, in every program

`Rc::deref`, `Rc::ptr_eq`, `RefCell::borrow` and `borrow_mut` (their panics excluded by the
borrow flag), `Ref`'s and `RefMut`'s `deref` and drop (the flag back), on a node anywhere in
memory (bundles in `Library/BundlesRc.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- **`<Rc<RefCell<T>> as Deref>::deref(&self)`** with `self` pointing to an `Rc` (offset
`dl.length` of allocation `kx`) to the node `kn` (40 bytes at `an`): returns the address of the
node's `RefCell` (`an + 16`); nothing changes. The `Rc` may be inside the node itself. -/
theorem rcDeref_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcDeref.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : RcDeref.Body prog ns pt sT sR sI) (hp : RcDeref.Ptrs fp ns)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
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
      pre[kn]? = some ⟨dn.toArray, an, 8, kdn, true, ()⟩ → dn.length = sI → sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 → BoxAddr an sI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn (an + 16)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RcDeref.Rc_deref ns pt sT sR sI) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hdl hax hrk hN hdn hszR hsz hsz8 hsz2 han
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hX hX' ⊢
  minirust_run 200 then minirust_return

/-- **`Rc::<RefCell<T>>::ptr_eq(a, b)`** with `a` and `b` pointing to `Rc`s (at offsets
`dl₁.length` of `k₁` and `dl₂.length` of `k₂`) to nodes at `a₁` and `a₂`: returns whether
`a₁ = a₂`; nothing changes. -/
theorem rcPtrEq_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcPtrEq.Names) (hb : RcPtrEq.Body prog ns) (hp : RcPtrEq.Ptrs fp ns)
    (n₁ n₂ : Nat) (a₁ a₂ : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (k₁ k₂ : Nat) (ax₁ ax₂ : Int) (kd₁ kd₂ : AllocationKind)
      (dl₁ dr₁ dl₂ dr₂ : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 1 1 →
      0 < raddr → raddr + 1 < 18446744073709551616 →
      0 < x0 → x0 + 1 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      pre[k₁]? = some ⟨(dl₁ ++ ptrBytes n₁ a₁ ++ dr₁).toArray, ax₁, 8, kd₁, true, ()⟩ →
      dl₁.length % 8 = 0 → BoxAddr ax₁ (dl₁.length + 8 + dr₁.length) → k₁ ≠ r →
      pre[k₂]? = some ⟨(dl₂ ++ ptrBytes n₂ a₂ ++ dr₂).toArray, ax₂, 8, kd₂, true, ()⟩ →
      dl₂.length % 8 = 0 → BoxAddr ax₂ (dl₂.length + 8 + dr₂.length) → k₂ ≠ r →
      0 < a₁ → a₁ < 18446744073709551616 → 0 < a₂ → a₂ < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if a₁ = a₂ then 1 else 0) none]
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes k₁ (ax₁ + dl₁.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes k₂ (ax₂ + dl₂.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := RcPtrEq.Rc_ptr_eq ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
                   (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨4⟩
                 next_stmt := 0
                 extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out k₁ k₂ ax₁ ax₂ kd₁ kd₂ dl₁ dr₁ dl₂ dr₂
    hk hslot hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' hX₁ hdl₁ hax₁ hr₁ hX₂ hdl₂ hax₂ hr₂ ha₁ ha₁' ha₂ ha₂'
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hk₁ : k₁ < pre.length := (List.getElem?_eq_some_iff.mp hX₁).1
  have hX₁' : ∀ hh : k₁ < pre.length, pre[k₁] = ⟨(dl₁ ++ ptrBytes n₁ a₁ ++ dr₁).toArray, ax₁, 8, kd₁, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX₁)
  have hk₂ : k₂ < pre.length := (List.getElem?_eq_some_iff.mp hX₂).1
  have hX₂' : ∀ hh : k₂ < pre.length, pre[k₂] = ⟨(dl₂ ++ ptrBytes n₂ a₂ ++ dr₂).toArray, ax₂, 8, kd₂, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX₂)
  obtain ⟨hx₁0, hx₁1, hx₁2⟩ := hax₁
  obtain ⟨hx₂0, hx₂1, hx₂2⟩ := hax₂
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hX₁ hX₁' hX₂ hX₂' ⊢
  by_cases he : a₁ = a₂
  · subst he
    minirust_run 200 then minirust_return
  · minirust_run 200 then minirust_return

/-- `RefCell::<Node>::borrow`'s frame right after the `Call` (block 6 is its start block): the
return place `x0` (a `Ref`, 16 bytes) and the argument `self` at `x1`. -/
def refCellBorrowFrame (ns : RefCellBorrow.Names) (pt : List (Nat × Ty)) (sT sR : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RefCellBorrow.RefCell_borrow ns pt sT sR
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`RefCell::<Node>::borrow(&self)`** with `self` the `RefCell` at offset `dh.length` of
allocation `kn` (in a node, offset 16 of `RcInner`), not mutably borrowed (flag `f ≥ 0`): the
flag is `f + 1`, and the call returns the `Ref` (the value's address, the flag's). -/
theorem refCellBorrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefCellBorrow.Names) (pt : List (Nat × Ty)) (sT sR : Nat) (hb : RefCellBorrow.Body prog ns pt sT sR)
    (hp : RefCellBorrow.Ptrs fp ns)
    (kn : Nat) (an : Int) (f : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length = sT → sR = sT + 8 → sR < 4611686018427387904 → BoxAddr an (dh.length + sR) → kn ≠ r →
      0 ≤ f → f + 1 < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨(dh ++ i64Bytes (f + 1) ++ dn).toArray, an, 8, kdn, true, ()⟩) r raddr 8
          (ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn (an + dh.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (refCellBorrowFrame ns pt sT sR k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hN hdh hdn hsz hsz2 han hnr hf hf'
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  rw [i64Bytes_of_nonneg hf (by omega)] at hN hN'
  rw [i64Bytes_of_nonneg (by omega) (by omega)]
  simp only [refCellBorrowFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hN hN' ⊢
  minirust_run 400 then minirust_return

/-- `RefCell::<Node>::borrow_mut`'s frame right after the `Call` (block 6 is its start block):
the return place `x0` (a `RefMut`, 16 bytes) and the argument `self` at `x1`. -/
def refCellBorrowMutFrame (ns : RefCellBorrowMut.Names) (pt : List (Nat × Ty)) (sT sR : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RefCellBorrowMut.RefCell_borrow_mut ns pt sT sR
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`RefCell::<Node>::borrow_mut(&self)`** with `self` the `RefCell` at offset `dh.length` of
allocation `kn`, not borrowed (flag `0`): the flag is `-1`, and the call returns the `RefMut`
(the value's address, the flag's). -/
theorem refCellBorrowMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefCellBorrowMut.Names) (pt : List (Nat × Ty)) (sT sR : Nat) (hb : RefCellBorrowMut.Body prog ns pt sT sR)
    (hp : RefCellBorrowMut.Ptrs fp ns)
    (kn : Nat) (an : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨(dh ++ i64Bytes 0 ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length = sT → sR = sT + 8 → sR < 4611686018427387904 → BoxAddr an (dh.length + sR) → kn ≠ r →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨(dh ++ i64Bytes (-1) ++ dn).toArray, an, 8, kdn, true, ()⟩) r raddr 8
          (ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn (an + dh.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (refCellBorrowMutFrame ns pt sT sR k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hN hdh hdn hsz hsz2 han hnr
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨(dh ++ i64Bytes 0 ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [refCellBorrowMutFrame, soloMachine, ptrBytes, i64Bytes, i64LE, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil, Int.reduceMod,
    Int.reduceNeg, Int.reduceToNat, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat] at hN hN' ⊢
  minirust_run 600 then minirust_return

/-- `drop_in_place::<Ref<'_, T>>`'s frame right after the `Call` (block 2 is its start block):
the return place `x0` (`()`) and the argument, a raw pointer to the guard, at `x1`. -/
def refDropFrame (ns : RefDrop.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RefDrop.ptr_drop_in_place ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`drop_in_place::<Ref<'_, T>>`**, the end of a shared borrow: the guard at allocation
`kg` (what `RefCell::borrow` returned: the value's address, then the flag's, at offset
`dh.length` of allocation `kn`), the flag `f + 1` with `f ≥ 0`: the flag is `f`. -/
theorem refDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefDrop.Names) (hb : RefDrop.Body prog ns) (hp : RefDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (f : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨(dh ++ i64Bytes (f + 1) ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length + 8 < 4611686018427387904 → BoxAddr an (dh.length + 8 + dn.length) → kn ≠ r →
      pre[kg]? = some ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray,
        ag, 8, .Stack, true, ()⟩ →
      ag % 8 = 0 → 0 < ag → ag + 16 < 18446744073709551616 → kg ≠ kn →
      0 ≤ f → f + 1 < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩) r raddr 1 #[]
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩])
          acc (refDropFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr' hr'' h0' h0'' h1 h1' h1''
    hN hdh hsz han hnr hG hg0 hg1 hg2 hgn hf hf'
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨(dh ++ i64Bytes (f + 1) ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hkg : kg < pre.length := (List.getElem?_eq_some_iff.mp hG).1
  have hG' : ∀ hh : kg < pre.length, pre[kg] = ⟨(ptrBytes kn (an + dh.length + 8) ++
      ptrBytes kn (an + dh.length)).toArray, ag, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hG)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  rw [i64Bytes_of_nonneg (by omega) (by omega)] at hN hN'
  rw [i64Bytes_of_nonneg hf (by omega)]
  simp only [refDropFrame, soloMachine, ptrBytes, u64Bytes] at hN hN' hG hG' ⊢
  minirust_run 400 then (
    refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    unfold CallExit
    rw [List.set_set_of_getElem? _ _ _ _ _ (Ne.symm hnr) hR]
    refine ⟨_, _, _, ?_, rfl⟩
    first
      | (simp; done)
      | simpa using ‹∀ a ∈ _, Allocation.live a = false ∧ Allocation.kind a = AllocationKind.Stack›)

/-- **`<Ref<'_, T> as Deref>::deref(&self)`**: the address of the node's value, from the
guard at allocation `kg` (as `RefCell::borrow` returned it); nothing changes. -/
def refDerefFrame (ns : RefDeref.Names) (pt : List (Nat × Ty)) (sT : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RefDeref.Ref_deref ns pt sT
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

theorem refDeref_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefDeref.Names) (pt : List (Nat × Ty)) (sT : Nat) (hb : RefDeref.Body prog ns pt sT) (hp : RefDeref.Ptrs fp ns)
    (kn : Nat) (an : Int) (f : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length = sT → sT + 8 < 4611686018427387904 → BoxAddr an (dh.length + 8 + sT) → kn ≠ r →
      pre[kg]? = some ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray,
        ag, 8, .Stack, true, ()⟩ →
      ag % 8 = 0 → 0 < ag → ag + 16 < 18446744073709551616 → kg ≠ kn → kg ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn (an + dh.length + 8)).toArray
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩])
          acc (refDerefFrame ns pt sT k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hN hdh hdn hsz han hnr hG hg0 hg1 hg2 hgn hgr
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hkg : kg < pre.length := (List.getElem?_eq_some_iff.mp hG).1
  have hG' : ∀ hh : kg < pre.length, pre[kg] = ⟨(ptrBytes kn (an + dh.length + 8) ++
      ptrBytes kn (an + dh.length)).toArray, ag, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hG)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  have hfl := i64Bytes_length f
  simp only [refDerefFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hN hN' hG hG' ⊢
  minirust_run 400 then minirust_return

/-- **`<RefMut<'_, T> as DerefMut>::deref_mut(&mut self)`**: the address of the node's
value, from the guard at allocation `kg` (as `RefCell::borrow_mut` returned it); nothing changes. -/
def refMutDerefFrame (ns : RefMutDeref.Names) (pt : List (Nat × Ty)) (sT : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RefMutDeref.RefMut_deref_mut ns pt sT
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

theorem refMutDeref_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefMutDeref.Names) (pt : List (Nat × Ty)) (sT : Nat) (hb : RefMutDeref.Body prog ns pt sT) (hp : RefMutDeref.Ptrs fp ns)
    (kn : Nat) (an : Int) (f : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length = sT → sT + 8 < 4611686018427387904 → BoxAddr an (dh.length + 8 + sT) → kn ≠ r →
      pre[kg]? = some ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray,
        ag, 8, .Stack, true, ()⟩ →
      ag % 8 = 0 → 0 < ag → ag + 16 < 18446744073709551616 → kg ≠ kn → kg ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn (an + dh.length + 8)).toArray
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩])
          acc (refMutDerefFrame ns pt sT k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hN hdh hdn hsz han hnr hG hg0 hg1 hg2 hgn hgr
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hkg : kg < pre.length := (List.getElem?_eq_some_iff.mp hG).1
  have hG' : ∀ hh : kg < pre.length, pre[kg] = ⟨(ptrBytes kn (an + dh.length + 8) ++
      ptrBytes kn (an + dh.length)).toArray, ag, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hG)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  have hfl := i64Bytes_length f
  simp only [refMutDerefFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hN hN' hG hG' ⊢
  minirust_run 400 then minirust_return

/-- `drop_in_place::<RefMut<'_, T>>`'s frame right after the `Call` (block 2 is its start block):
the return place `x0` (`()`) and the argument, a raw pointer to the guard, at `x1`. -/
def refMutDropFrame (ns : RefMutDrop.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RefMutDrop.ptr_drop_in_place ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`drop_in_place::<RefMut<'_, T>>`**, the end of a mutable borrow: the guard at allocation
`kg` (what `RefCell::borrow_mut` returned: the value's address, then the flag's, at offset
`dh.length` of allocation `kn`), the flag `-1`: the flag is `0`. -/
theorem refMutDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefMutDrop.Names) (hb : RefMutDrop.Body prog ns) (hp : RefMutDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kn]? = some ⟨(dh ++ i64Bytes (-1) ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length + 8 < 4611686018427387904 → BoxAddr an (dh.length + 8 + dn.length) → kn ≠ r →
      pre[kg]? = some ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray,
        ag, 8, .Stack, true, ()⟩ →
      ag % 8 = 0 → 0 < ag → ag + 16 < 18446744073709551616 → kg ≠ kn →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨(dh ++ i64Bytes 0 ++ dn).toArray, an, 8, kdn, true, ()⟩) r raddr 1 #[]
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩])
          acc (refMutDropFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr' hr'' h0' h0'' h1 h1' h1''
    hN hdh hsz han hnr hG hg0 hg1 hg2 hgn
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨(dh ++ i64Bytes (-1) ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hkg : kg < pre.length := (List.getElem?_eq_some_iff.mp hG).1
  have hG' : ∀ hh : kg < pre.length, pre[kg] = ⟨(ptrBytes kn (an + dh.length + 8) ++
      ptrBytes kn (an + dh.length)).toArray, ag, 8, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hG)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  rw [show i64Bytes 0 = (u64Bytes 0).toList by rfl]
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hN hN'
  simp only [refMutDropFrame, soloMachine, ptrBytes, u64Bytes] at hN hN' hG hG' ⊢
  minirust_run 400 then (
    refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    unfold CallExit
    rw [List.set_set_of_getElem? _ _ _ _ _ (Ne.symm hnr) hR]
    refine ⟨_, _, _, ?_, rfl⟩
    first
      | (simp; done)
      | simpa using ‹∀ a ∈ _, Allocation.live a = false ∧ Allocation.kind a = AllocationKind.Stack›)

end MiniRust.Library
