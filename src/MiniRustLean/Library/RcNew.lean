import MiniRustLean.Library.BoxNewUninit
import MiniRustLean.Library.BundlesRc
import MiniRustLean.Proof.LayoutRc
import MiniRustLean.Proof.TypedCopy

/-!
# `Rc::<RefCell<T>>::new`, for every payload layout

`Rc::new(value)` builds an `RcInner { strong: 1, weak: 1, value }` on the stack, moves it into a new
heap allocation (`Box::new`, `boxNewRc_summary`) and leaks the box (`Box::leak`,
`boxLeakRc_summary`): `rcNew_summary`. The payload's type (`pt`, its fields; `sT`, `sR`, `sI`, the
sizes of `T`, `RefCell<T>` and `RcInner<RefCell<T>>`) and its bytes `pl` are parameters; the bytes
must be those of some valid value of `T` (`TypedBytes`, `Proof/TypedCopy.lean`; the node types of
`rust/rc.rs` are in `Proof/PayloadLayouts.lean`), since the body moves `value` as a typed value.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The node is stored into the new allocation, in the `junk` of `box_new_uninit`'s call.
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload

/-- `Box::leak`'s frame right after the `Call` (block 4 is its start block). -/
def boxLeakRcFrame (ns : BoxLeakRcInner.Names) (pt : List (Offset × Ty)) (sT sR sI : Nat) (k : Nat)
    (x0 x1 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := BoxLeakRcInner.Box_leak ns pt sT sR sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **`Box::<RcInner<RefCell<T>>>::leak(b)`**: the box's pointer, as a `&mut`; nothing changes. -/
theorem boxLeakRc_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxLeakRcInner.Names) (pt : List (Offset × Ty)) (sT sR sI : Nat)
    (hb : BoxLeakRcInner.Body prog ns pt sT sR sI) (hp : BoxLeakRcInner.Ptrs fp ns)
    (hR : sR = sT + 8) (hI : sI = sT + 24) (hT8 : sT % 8 = 0) (hI' : sI < 4611686018427387904)
    (kh : Nat) (ah : Int) (dnode : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kh]? = some ⟨dnode.toArray, ah, 8, .Heap, true, ()⟩ → dnode.length = sI →
      BoxAddr ah sI → kh ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩])
          acc (boxLeakRcFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
    hN hdn han hnr
  subst hk hR hI
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkn : kh < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kh < pre.length, pre[kh] = ⟨dnode.toArray, ah, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  obtain ⟨hn0, hn1, hn2⟩ := han
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [boxLeakRcFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_run 400 then minirust_return

/-- `Box::new`'s frame right after the `Call` (block 5 is its start block): the return place `x0`
and the argument (an `RcInner<RefCell<T>>`) at `x1`. -/
def boxNewRcFrame (ns : BoxNewRcInner.Names) (pt : List (Offset × Ty)) (sT sR sI : Nat) (k : Nat)
    (x0 x1 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := BoxNewRcInner.Box_new ns sI pt sT sR sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`Box::<RcInner<RefCell<T>>>::new(x)`**: a new live heap allocation `kh` (`sI` bytes at `ah`, an
address where no allocation of the caller lies) holding the node `x`; every allocation of the
caller is unchanged and every other allocation the call made is dead. -/
theorem boxNewRc_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNewRcInner.Names) (pt : List (Offset × Ty)) (sT sR sI : Nat)
    (hb : BoxNewRcInner.Body prog ns sI pt sT sR sI) (hp : BoxNewRcInner.Ptrs fp ns)
    (hR : sR = sT + 8) (hI : sI = sT + 24) (hT8 : sT % 8 = 0) (hT0 : 0 < sT)
    (hI' : sI < 4611686018427387904)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < 18446744073709551616)
    (v : Val BasicMemory) (pl : List (AbstractByte BasicProvenance)) (hl : pl.length = sT)
    (hT : TypedBytes (.Tuple pt ⟨sT, 8, none⟩ none) v pl) (st : RcState)
    (hs : st.strong < 18446744073709551616) (hw : st.weak < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + sI < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (BoxAddr ah sI ∧ Fresh pre ah sI) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨(rcBytes st pl).toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(rcBytes st pl).toArray, x1, 8, .Stack, true, ()⟩])
          acc (boxNewRcFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1''
  subst hk hR hI; subst hl
  have hne : pl ≠ [] := List.ne_nil_of_length_pos hT0
  have hA := hb.BoxNewUninit; have pA := hp.BoxNewUninit
  have := hA.boxed_box_new_uninit; have := pA.boxed_box_new_uninit
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  obtain ⟨s, w, f⟩ := st
  simp only at hs hw
  simp only [soloMachine, boxNewRcFrame, rcBytes, i64Bytes, i64LE, u64Bytes, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Array.replicate] at ⊢
  minirust_steps_to [BoxNewUninit.boxed_box_new_uninit]
  minirust_call_h (boxNewUninit_summary o prog gp fp vp ns.BoxNewUninit hA pA ag kg hg hag hag'
    ((pl.length + 24 : Nat) : Int) (by omega) (by omega)) entering 2
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  obtain ⟨j, rfl⟩ : ∃ j, kh = pre.length + (j + 6) := ⟨kh - (pre.length + 6), by omega⟩
  minirust_lookup at hpost
  replace hpost : junk[j]? = some _ := getElem?_of_index_eq hpost (by omega)
  simp only [Int.toNat_natCast] at hpost
  have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
  have hJ' := fun hh : j < junk.length =>
    Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 300
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (j + 6), ah, by omega, ⟨⟨ha0, ha1, by omega⟩, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · simp only [CallJunk.cons_iff, CallJunk.append_iff, CallJunk.nil, true_and, and_true,
      reduceCtorEq, false_and, or_false]
    refine CallJunk.set_heap ?_ rfl (by simp only [List.mem_singleton]; omega)
    convert hcj using 1
    simp only [List.length_append, List.length_cons, List.length_nil]
  · minirust_lookup

/-- `Rc::<RefCell<T>>::new`'s frame right after the `Call` (block 10 is its start block): the return
place `x0` and the argument (a `RefCell<T>`) at `x1`. -/
def rcNewFrame (ns : RcNew.Names) (pt : List (Offset × Ty)) (sT sR sI : Nat) (k : Nat)
    (x0 x1 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := RcNew.Rc_new ns pt sT sR sI sI
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨10⟩
    next_stmt := 0
    extra := () }

/-- **`Rc::<RefCell<T>>::new(RefCell::new(value))`**: the call returns a pointer to a new live heap
allocation `kh` (`sI` bytes at `ah`, an address where no allocation of the caller lies) holding the
node with both counts `1` and the borrow flag `0`; every allocation of the caller is unchanged and
every other allocation the call made is dead. -/
theorem rcNew_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcNew.Names) (pt : List (Offset × Ty)) (sT sR sI : Nat)
    (hb : RcNew.Body prog ns pt sT sR sI sI) (hp : RcNew.Ptrs fp ns)
    (hR : sR = sT + 8) (hI : sI = sT + 24) (hT8 : sT % 8 = 0) (hT0 : 0 < sT)
    (hI' : sI < 4611686018427387904)
    (ag : Int) (kg : Nat)
    (hg : List.lookup ns.BoxNewRcInner.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < 18446744073709551616)
    (v : Val BasicMemory) (pl : List (AbstractByte BasicProvenance)) (hl : pl.length = sT)
    (hT : TypedBytes (.Tuple pt ⟨sT, 8, none⟩ none) v pl) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + sR < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (BoxAddr ah sI ∧ Fresh pre ah sI) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨(rcBytes ⟨1, 1, 0⟩ pl).toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes 0 ++ pl).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcNewFrame ns pt sT sR sI k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1''
  subst hk hR hI; subst hl
  have hne : pl ≠ [] := List.ne_nil_of_length_pos hT0
  have hB := hb.BoxNewRcInner; have pB := hp.BoxNewRcInner
  have hL := hb.BoxLeakRcInner; have pL := hp.BoxLeakRcInner
  have := hB.Box_new; have := pB.Box_new; have := hL.Box_leak; have := pL.Box_leak
  revert hB pB hL pL
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hB pB hL pL
  have hT' := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [soloMachine, rcNewFrame, i64Bytes, i64LE, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero,
    Array.replicate] at ⊢
  minirust_steps_to [BoxNewRcInner.Box_new]
  minirust_call_h (boxNewRc_summary o prog gp fp vp ns.BoxNewRcInner pt pl.length _ _ hB pB rfl rfl
    hT8 hT0 hI' ag kg hg hag hag' v pl rfl hT' ⟨1, 1, 0⟩ (by simp) (by simp)) entering 2
  obtain ⟨kh, ah, hkh, ⟨⟨ha0, ha1, ha2⟩, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  obtain ⟨j, rfl⟩ : ∃ j, kh = pre.length + (j + 25) := ⟨kh - (pre.length + 25), by omega⟩
  minirust_lookup at hpost
  replace hpost : junk[j]? = some _ := getElem?_of_index_eq hpost (by omega)
  have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
  have hJ' := fun hh : j < junk.length =>
    Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [BoxLeakRcInner.Box_leak]
  minirust_call (boxLeakRc_summary o prog gp fp vp ns.BoxLeakRcInner pt pl.length _ _ hL pL rfl rfl
    hT8 hI' (pre.length + (j + 25)) ah _) entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 300
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (j + 25), ah, by omega, ⟨⟨ha0, ha1, by omega⟩, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · simp only [CallJunk.cons_iff, CallJunk.append_iff, CallJunk.nil, true_and, and_true,
      reduceCtorEq, false_and, or_false]
    constructorm* _ ∧ _
    all_goals first
      | (refine CallJunk.of_eq hcj ?_; simp)
      | exact CallJunk.of_dead (by assumption)
  · minirust_lookup
    convert hpost using 2; omega

end MiniRust.Library
