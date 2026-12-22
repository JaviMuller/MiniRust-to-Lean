import MiniRustLean.Library.RcWeakDropOwned
import MiniRustLean.Library.RcWeakDrop

/-!
# The drop of a `Weak`, whatever the weak count

One weak reference less, and the node deallocated if it was the last: `weakDropG_summary` for the implicit `Weak` of
the strong references (`Weak<_, &Global>`, the end of `Rc::drop_slow`), `weakDropOwnedG_summary` for a program's own
`Weak` (`Library/RcWeakDrop.lean` and `Library/RcWeakDropOwned.lean` have one case each). In a file of its own: the
two cases that deallocate and decrement are long symbolic executions.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- The sizes of a node type: `T`, `RefCell<T>` and `RcInner<RefCell<T>>`, aligned to 8. -/
structure RcSizes (sT sR sI : Nat) : Prop where
  hR : sT + 8 = sR
  hI : sR + 16 = sI
  I8 : sI % 8 = 0
  I62 : sI < 4611686018427387904

/-- **`drop_in_place::<Weak<RefCell<T>, &Global>>(p)`, not the last weak reference** (the implicit `Weak` of the
strong references, when others hold a `Weak` to the dead value): the weak count `w + 2` is `w + 1`, and the node
stays allocated. -/
theorem weakDropDec_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : WeakDrop.Body prog ns pt sT sR sI) (hp : WeakDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kw : Nat) (aw : Int) (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kw]? = some ⟨(ptrBytes kn an ++ ptrBytes kg ag).toArray, aw, 8, .Stack, true, ()⟩ →
      aw % 8 = 0 → 0 < aw → aw + 16 < 18446744073709551616 → kw ≠ kn →
      0 < ag → ag < 18446744073709551616 →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → sI % 8 = 0 → sI < 4611686018427387904 → 24 ≤ sI → BoxAddr an sI →
      s < 18446744073709551616 → w + 2 < 18446744073709551616 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kw aw).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (WeakDrop.ptr_drop_in_place ns pt sT sR sI) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk hx0 hx1 hW haw0 haw1 haw2 hwn hag hag'
    hN hdn hszR hsz8 hsz2 hsz han hs hw
  subst hk
  minirust_open hb hp
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hl2 : ((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn).length = sI := by
    simp [u64Bytes]; omega
  have hW2 : (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kw]? =
      some ⟨(ptrBytes kn an ++ ptrBytes kg ag).toArray, aw, 8, .Stack, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hwn)]; exact hW
  have hN2 : (pre.set kn ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kn]? =
      some ⟨((u64Bytes s).toList ++ (u64Bytes (w + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ := by
    simp [hkn]
  revert hW2 hN2
  minirust_facts
  intro hW2 hN2
  have hN3 := List.getElem_of_getElem?_some hN2
  simp only [u64Bytes] at hN3
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_call_at [WeakInner.Weak_inner] (weakInner_summary o prog gp fp vp ns.WeakInner pt sT sR sI h_WeakInner
      p_WeakInner kn an ((u64Bytes s).toList ++ (u64Bytes (w + 2)).toList ++ dn) kdn kw aw (ptrBytes kg ag)) entering 2
  minirust_call_at [WeakDecWeak.WeakInner_dec_weak] (weakDecWeak_summary o prog gp fp vp ns.WeakDecWeak h_WeakDecWeak
      p_WeakDecWeak kn an s (w + 1) dn kdn _ _) entering 2
  minirust_call_at [WeakWeak.WeakInner_weak] (weakWeak_summary o prog gp fp vp ns.WeakWeak h_WeakWeak p_WeakWeak
      kn an s (w + 1) dn kdn _ _) entering 2
  simp only [u64Bytes] at ⊢
  minirust_run 24
  minirust_exit

/-- **`drop_in_place::<Weak<RefCell<T>>>(p)`, the last weak reference to a dead value**: `p` points to a `Weak` (at
offset `dl.length` of allocation `kx`) to the node `kn` with strong count `0` and weak count `1`: the weak count is
`0` and the node is deallocated. -/
theorem weakDropOwnedLast_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakDropOwned.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakDropOwned.Body prog ns pt sT sR sI) (hp : WeakDropOwned.Ptrs fp ns)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance))
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → sI % 8 = 0 → sI < 4611686018427387904 → 24 ≤ sI → BoxAddr an sI →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, false, ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (WeakDropOwned.ptr_drop_in_place ns pt sT sR sI) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk hx0 hx1 hW hdl hax hwn hN hdn hszR hsz8 hsz2 hsz han
  subst hk
  minirust_open hb hp
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hl1 : ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have hl0 : ((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have hW2 : (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩)[kx]? =
      some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hwn)]; exact hW
  have hN2 : (pre.set kn ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩)[kn]? =
      some ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn).toArray, an, 8, .Heap, true, ()⟩ := by
    simp [hkn]
  revert hW2 hN2
  minirust_facts
  intro hW2 hN2
  have hW3 := List.getElem_of_getElem?_some hW2
  simp only [ptrBytes] at hW3
  have hN3 := List.getElem_of_getElem?_some hN2
  simp only [u64Bytes] at hN3
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_call_at [WeakInnerO.Weak_inner] (weakInnerO_summary o prog gp fp vp ns.WeakInnerO pt sT sR sI h_WeakInnerO
      p_WeakInnerO kn an ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ dn) .Heap kx ax kd dl dr) entering 2
  minirust_call_at [WeakDecWeak.WeakInner_dec_weak] (weakDecWeak_summary o prog gp fp vp ns.WeakDecWeak h_WeakDecWeak
      p_WeakDecWeak kn an 0 0 dn .Heap _ _) entering 2
  minirust_call_at [WeakWeak.WeakInner_weak] (weakWeak_summary o prog gp fp vp ns.WeakWeak h_WeakWeak p_WeakWeak
      kn an 0 0 dn .Heap _ _) entering 2
  simp only [u64Bytes] at ⊢
  minirust_call_at [LayoutForValueRc.Layout_for_value_raw] (layoutForValueRc_summary o prog gp fp vp ns.LayoutForValueRc
      pt sT sR sI h_LayoutForValueRc p_LayoutForValueRc kn an) entering 2
  simp only [u64Bytes] at ⊢
  minirust_call_at [GlobalDeallocate.Global_deallocate] (globalDeallocate_summary o prog gp fp vp ns.GlobalDeallocate
      h_GlobalDeallocate p_GlobalDeallocate kn an ((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ dn) sI hl0 (by omega) (by omega)) entering 4
  minirust_run 24
  try simp only [List.append_assoc] at ⊢
  minirust_exit

/-- The implicit `Weak` of the strong references dropped: the weak count `w + 1` is `w`, and the node is
deallocated if that is `0`. -/
theorem weakDropG_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat) (hb : WeakDrop.Body prog ns pt sT sR sI) (hp : WeakDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (w : Nat) (dn : List (AbstractByte BasicProvenance))
    (kw : Nat) (aw : Int) (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kw]? = some ⟨(ptrBytes kn an ++ ptrBytes kg ag).toArray, aw, 8, .Stack, true, ()⟩ →
      aw % 8 = 0 → 0 < aw → aw + 16 < 18446744073709551616 → kw ≠ kn →
      0 < ag → ag < 18446744073709551616 →
      pre[kn]? = some ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩ →
      dn.length + 16 = sI → sR + 16 = sI → sI % 8 = 0 → sI < 4611686018427387904 → 24 ≤ sI → BoxAddr an sI →
      w + 1 < 18446744073709551616 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes w).toList ++ dn)).toArray, an, 8, .Heap, decide (w ≠ 0), ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kw aw).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (WeakDrop.ptr_drop_in_place ns pt sT sR sI) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk hx0 hx1 hW h1 h2 h3 h4 h5 h6 hN h7 h8 h9 h10 h11 h12 h13
  rw [← List.append_assoc] at hN ⊢
  cases w with
  | zero =>
    obtain ⟨a1, a2, a3⟩ := hx0
    obtain ⟨b1, b2, b3⟩ := hx1
    exact weakDropLast_summary o prog gp fp vp ns pt sT sR sI hb hp kn an dn kw aw kg ag pre k x0 x1 acc cf callers nb
      ub c out hk a2 (by omega) b1 b2 b3 hW h1 h2 h3 h4 h5 h6 hN h7 h8 h11 h9 h10 h12
  | succ w =>
    have := weakDropDec_summary o prog gp fp vp ns pt sT sR sI hb hp kn an 0 w dn .Heap kw aw kg ag pre k x0 x1 acc cf
      callers nb ub c out hk hx0 hx1 hW h1 h2 h3 h4 h5 h6 (by rw [hN]; simp [Int.add_assoc]) h7 h8 h9 h10 h11 h12
      (by omega) (by omega)
    simpa using this

/-- A `Weak` dropped: the weak count `w + 1` is `w`, and the node is deallocated if that is `0` (its value is dead then). -/
theorem weakDropOwnedG_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WeakDropOwned.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : WeakDropOwned.Body prog ns pt sT sR sI) (hp : WeakDropOwned.Ptrs fp ns) (hS : RcSizes sT sR sI)
    (kn : Nat) (an : Int) (s w : Nat) (dn : List (AbstractByte BasicProvenance))
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ kn →
      pre[kn]? = some ⟨((u64Bytes s).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩ →
      dn.length + 16 = sI → BoxAddr an sI → (w = 0 → s = 0) → s < 18446744073709551616 → w + 1 < 18446744073709551616 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ ((u64Bytes w).toList ++ dn)).toArray, an, 8, .Heap, decide (w ≠ 0), ()⟩)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (WeakDropOwned.ptr_drop_in_place ns pt sT sR sI) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk hx0 hx1 hX hdl hax hxn hN hdn han hs0 hs hw
  have hsz : 24 ≤ sI := by have := hS.hR; have := hS.hI; omega
  obtain ⟨hLR, hLI, hLI8, hLI62⟩ := hS
  rw [← List.append_assoc] at hN ⊢
  cases w with
  | zero =>
    obtain rfl := hs0 rfl
    exact weakDropOwnedLast_summary o prog gp fp vp ns pt sT sR sI hb hp kn an dn kx ax kd dl dr pre k x0 x1 acc cf
      callers nb ub c out hk hx0 hx1 hX hdl hax hxn hN hdn hLI hLI8 hLI62 hsz han
  | succ w =>
    obtain ⟨a1, a2, a3⟩ := hx0
    obtain ⟨b1, b2, b3⟩ := hx1
    have := weakDropOwnedDec_summary o prog gp fp vp ns pt sT sR sI hb hp kn an s w dn .Heap kx ax kd dl dr pre k x0 x1
      acc cf callers nb ub c out hk a2 (by omega) b1 b2 b3 hX hdl hax hxn (by rw [hN]; simp [Int.add_assoc]) hdn hLI hsz
      hLI8 hLI62 han hs (by omega)
    simpa using this

end MiniRust.Library
