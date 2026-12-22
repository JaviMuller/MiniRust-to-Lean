import MiniRustLean.Library.BundlesRcDrop
import MiniRustLean.Library.RcWeakDropCount
import MiniRustLean.Library.RcDropChain
import MiniRustLean.Library.DropBox
import MiniRustLean.Library.BundlesRcWeak

/-!
# The drop glue of `Rc<RefCell<T>>`, for every node type `T`

One statement per function of the glue (`Library/BundlesRcDrop.lean`), as a `DropsTo`: the drop glue on a pointer into
any allocation turns one memory into another.

* `dropOptRc_none`, `dropOptRc_some`: `Option<Rc<_>>`, from the drop of the `Rc`;
* `dropRc_shared`: an `Rc` that is not the last one: the strong count goes down;
* `dropRc_last`: the last `Rc`: from the drop of the value, then the implicit `Weak`;
* `dropOptWeak_none`, `dropOptWeak_some`: `Option<Weak<_>>`;
* `rcGlue`, with `valueGlue1`, `2`, `3` for a value with that many links: these functions of a program make a `RcGlue`,
  from which the drop of any structure follows (`Library/RcDrop.lean`, `Library/RcDropChain.lean`);
* `rcMemDrop_summary`: `mem::drop` of an `Rc`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- **`drop_in_place::<Option<Rc<RefCell<T>>>>`** of `None` does nothing. -/
theorem dropOptRc_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropOptRc.Names) (hb : DropOptRc.Body prog ns) (hp : DropOptRc.Ptrs fp ns)
    (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind)
    (dl dr : List (AbstractByte BasicProvenance)) (pre : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, al, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre pre := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, rfl, DropOptRc.ptr_drop_in_place ns, _, _, _, rfl,
    by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hX := getElem?_append_of_some (l₂ := L) hX
  generalize pre ++ L = pre at *
  subst hk
  simp only [optPtrBytes, List.replicate_succ, List.replicate_zero] at hX
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp)

/-- **`drop_in_place::<Option<Rc<RefCell<T>>>>`** of `Some(x)` is the drop of `x`, at the same address. -/
theorem dropOptRc_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropOptRc.Names) (hb : DropOptRc.Body prog ns) (hp : DropOptRc.Ptrs fp ns)
    (kx kn : Nat) (ax an : Int) (al : Align) (kd : AllocationKind)
    (dl dr : List (AbstractByte BasicProvenance)) (pre post : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, al, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (sz : Nat) (h0 : 0 < sz)
    (han : BoxAddr an sz)
    (hd : DropsTo o prog gp fp vp ns.ptr_drop_in_place_38 kx (ax + dl.length) pre post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre post := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, hd.length_eq, DropOptRc.ptr_drop_in_place ns, _, _, _, rfl,
    by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hd := hd.append L
  replace hX := getElem?_append_of_some (l₂ := L) hX
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try solve_by_elim)

/-- **`drop_in_place::<Rc<RefCell<T>>>`, another `Rc` still holds the node**: the node `kn` with strong count
`s + 1`, `s ≥ 1`, has the count `s`, and nothing else changes. The `Rc` is at offset `dl.length` of allocation
`kx`, also after that (`kx` may be `kn`: a node that links to itself). -/
theorem dropRc_shared (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropRc.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : DropRc.Body prog ns pt sT sR sI) (hp : DropRc.Ptrs fp ns) (hS : RcSizes sT sR sI)
    (kx kn : Nat) (ax an : Int) (kd kd' kdn : AllocationKind)
    (dl dr dl' dr' dn : List (AbstractByte BasicProvenance)) (s : Nat) (pre : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length))
    (hN : pre[kn]? = some ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
    (hdn : dn.length + 8 = sI) (han : BoxAddr an sI) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616)
    (hX1 : (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kx]? =
      some ⟨(dl' ++ ptrBytes kn an ++ dr').toArray, ax, 8, kd', true, ()⟩)
    (hll : dl'.length = dl.length) (hlr : dr'.length = dr.length) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre
      (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩) := by
  obtain ⟨hLR, hLI, hLI8, hLI62⟩ := hS
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, by simp,
    DropRc.ptr_drop_in_place ns pt sT sR sI, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hX1 := getElem?_append_of_some (l₂ := L) hX1
  replace hN := getElem?_append_of_some (l₂ := L) hN
  rw [← List.set_append_left _ _ hkn] at hX1 ⊢
  generalize pre ++ L = pre at *
  subst hk
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN2 : (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kn]? =
      some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ := by
    simp [hkn]
  have hl1 : ((u64Bytes (s + 1)).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have hl2 : ((u64Bytes s).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have hdl' : dl'.length % 8 = 0 := by rw [hll]; exact hdl
  have hax' : BoxAddr ax (dl'.length + 8 + dr'.length) := by rw [hll, hlr]; exact hax
  revert hX1 hN2
  minirust_facts
  intro hX1 hN2
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI h_RcInner p_RcInner kn an
      ((u64Bytes (s + 1)).toList ++ dn) kdn kx ax kd dl dr) entering 2
  minirust_call_at [RcDecStrong.RcInner_dec_strong] (rcDecStrong_summary o prog gp fp vp ns.RcDecStrong pt sT sR sI
      h_RcDecStrong p_RcDecStrong kn an s dn kdn) entering 2
  simp only [← hll] at ⊢
  have hX2 := List.getElem_of_getElem?_some hX1
  have hN3 := List.getElem_of_getElem?_some hN2
  simp only [ptrBytes] at hX2
  simp only [u64Bytes] at hN3
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI h_RcInner p_RcInner kn an
      ((u64Bytes s).toList ++ dn) kdn kx ax kd' dl' dr') entering 2
  minirust_call_at [RcStrong.RcInner_strong] (rcStrong_summary o prog gp fp vp ns.RcStrong pt sT sR sI h_RcStrong
      p_RcStrong kn an s dn kdn) entering 2
  simp only [u64Bytes] at ⊢
  minirust_run 24
  minirust_exit

/-- **`drop_in_place::<Rc<RefCell<T>>>`, the last `Rc` of the node `kn`**: the strong count goes to `0`, the value is
dropped (`hd`, from the memory with that count), then the implicit `Weak`: the weak count `w' + 1` after the value's
drop is `w'`, and the node is deallocated if that is `0` (else others hold a `Weak` to the dead value). The `Rc` is at
offset `dl.length` of allocation `kx`, whatever happens to `kx` while the value is dropped. -/
theorem dropRc_last (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropRc.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : DropRc.Body prog ns pt sT sR sI) (hp : DropRc.Ptrs fp ns) (hS : RcSizes sT sR sI)
    (kx kn : Nat) (ax an : Int) (kd : AllocationKind)
    (dl dr dn dn' : List (AbstractByte BasicProvenance)) (w w' : Nat) (pre m1 : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (hxn : kx ≠ kn)
    (hN : pre[kn]? = some ⟨((u64Bytes 1).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩)
    (hdn : dn.length + 16 = sI) (han : BoxAddr an sI)
    (hd : DropsTo o prog gp fp vp ns.ptr_drop_in_place_91 kn (an + 24)
      (pre.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩) m1)
    (hN1 : m1[kn]? = some ⟨((u64Bytes 0).toList ++ ((u64Bytes (w' + 1)).toList ++ dn')).toArray, an, 8, .Heap, true, ()⟩)
    (hdn' : dn'.length + 16 = sI) (hw' : w' + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre
      (m1.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes w').toList ++ dn')).toArray, an, 8, .Heap, decide (w' ≠ 0), ()⟩) := by
  have hsz : 24 ≤ sI := by have := hS.hR; have := hS.hI; omega
  obtain ⟨hLR, hLI, hLI8, hLI62⟩ := hS
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, by simp [hd.length_eq],
    DropRc.ptr_drop_in_place ns pt sT sR sI, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hkn1 : kn < m1.length := (List.getElem?_eq_some_iff.mp hN1).1
  replace hd := hd.append L
  rw [← List.set_append_left _ _ hkn] at hd
  rw [← List.set_append_left _ _ hkn1]
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hN := getElem?_append_of_some (l₂ := L) hN
  replace hN1 := getElem?_append_of_some (l₂ := L) hN1
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  subst hk
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  rw [show an + 24 = an + 16 + 8 by omega] at hd
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  simp only [FnIn, FnAt, Map.get?] at *
  have hdn1 : ((u64Bytes (w + 1)).toList ++ dn).length + 8 = sI := by simp [u64Bytes_size]; omega
  have hl1 : ((u64Bytes 1).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).length = sI := by simp [u64Bytes_size]; omega
  have hl2 : ((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).length = sI := by
    simp [u64Bytes_size]; omega
  replace hN : pre[kn]? = some ⟨((u64Bytes ((0 : Nat) + 1 : Int)).toList ++
      ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩ := hN
  have hX2 : (pre.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray,
      an, 8, .Heap, true, ()⟩)[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hxn)]; exact hX
  revert hN1 hX2
  minirust_facts
  intro hN1 hX2
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI h_RcInner p_RcInner kn an
      ((u64Bytes ((0 : Nat) + 1 : Int)).toList ++ ((u64Bytes (w + 1)).toList ++ dn)) .Heap kx ax kd dl dr) entering 2
  minirust_call_at [RcDecStrong.RcInner_dec_strong] (rcDecStrong_summary o prog gp fp vp ns.RcDecStrong pt sT sR sI
      h_RcDecStrong p_RcDecStrong kn an 0 ((u64Bytes (w + 1)).toList ++ dn) .Heap) entering 2
  minirust_steps_to [RcInner.Rc_inner]
  have hlm : (pre.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray,
      an, 8, .Heap, true, ()⟩).length = pre.length := by simp
  have hNm : (pre.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray,
      an, 8, .Heap, true, ()⟩)[kn]? = some ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray,
      an, 8, .Heap, true, ()⟩ := by simp [hkn]
  generalize pre.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray,
      an, 8, .Heap, true, ()⟩ = m0 at hX2 hc1 hlm hNm hlen1 ⊢
  simp only [← hlm] at ⊢
  clear hlm
  have hNm' : m0[kn]? = some ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray,
      an, 8, .Heap, true, ()⟩ := hNm
  have hX3 := List.getElem_of_getElem?_some hX2
  have hN3 := List.getElem_of_getElem?_some hNm
  have hkx0 := List.lt_length_of_getElem?_some hX2
  have hkn0 := List.lt_length_of_getElem?_some hNm
  simp only [ptrBytes] at hX3
  simp only [u64Bytes] at hN3
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI h_RcInner p_RcInner kn an
      ((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)) .Heap kx ax kd dl dr) entering 2
  minirust_call_at [RcStrong.RcInner_strong] (rcStrong_summary o prog gp fp vp ns.RcStrong pt sT sR sI h_RcStrong
      p_RcStrong kn an 0 ((u64Bytes (w + 1)).toList ++ dn) .Heap) entering 2
  simp only [u64Bytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_steps_to [WeakDrop.ptr_drop_in_place]
  minirust_call' (weakDropG_summary o prog gp fp vp ns.WeakDrop pt sT sR sI h_WeakDrop p_WeakDrop kn an w' dn' _ _ _ _)
    entering 2
  simp only [soloMachine] at ⊢
  minirust_run 24
  minirust_exit

/-- **`drop_in_place::<Option<Weak<RefCell<T>>>>`** of `None` does nothing. -/
theorem dropOptWeak_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakDrop.Body prog ns pt sT sR sI) (hp : OptWeakDrop.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (pre : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre pre := by
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, rfl, OptWeakDrop.ptr_drop_in_place ns pt sT sR sI, _, _, _, rfl,
    by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  exact optWeakDropNone_summary o prog gp fp vp ns pt sT sR sI hb' hp' kx ax kd dl dr (pre ++ L) k x0 x1 acc cf callers
    nb ub c out hk hx0 hx1 (getElem?_append_of_some hX) hdl hax

/-- **`drop_in_place::<Option<Weak<RefCell<T>>>>`** of `Some(x)`: the node's weak count `w + 1` is `w`, and the node is
deallocated if that is `0`, which only happens when its value is dead (strong count `0`). -/
theorem dropOptWeak_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakDrop.Body prog ns pt sT sR sI) (hp : OptWeakDrop.Ptrs fp ns) (hS : RcSizes sT sR sI)
    (kx kn : Nat) (ax an : Int) (kd : AllocationKind) (dl dr dn : List (AbstractByte BasicProvenance)) (s w : Nat)
    (pre : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (hxn : kx ≠ kn)
    (hN : pre[kn]? = some ⟨((u64Bytes s).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩)
    (hdn : dn.length + 16 = sI) (han : BoxAddr an sI) (hs0 : w = 0 → s = 0) (hs : s < 18446744073709551616)
    (hw : w + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre
      (pre.set kn ⟨((u64Bytes s).toList ++ ((u64Bytes w).toList ++ dn)).toArray, an, 8, .Heap, decide (w ≠ 0), ()⟩) := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, by simp, OptWeakDrop.ptr_drop_in_place ns pt sT sR sI, _, _, _, rfl,
    by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  rw [← List.set_append_left _ _ hkn]
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hN := getElem?_append_of_some (l₂ := L) hN
  generalize pre ++ L = pre at *
  subst hk
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  revert hN
  minirust_facts
  intro hN
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [WeakDropOwned.ptr_drop_in_place]
  minirust_call' (weakDropOwnedG_summary o prog gp fp vp ns.WeakDropOwned pt sT sR sI h_WeakDropOwned p_WeakDropOwned hS
    kn an s w dn kx ax kd dl dr) entering 2
  simp only [soloMachine] at ⊢
  minirust_run 24
  minirust_exit

/-! ## The glue of the node types -/

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
  {nr : DropRc.Names} {no : DropOptRc.Names} {nw : OptWeakDrop.Names} {pt ptw : List (Nat × Ty)} {sT sR sI sT' sR' : Nat}

/-- **The glue of a node type**, from the program's functions: `Rc<RefCell<T>>`'s, `Option<Rc<RefCell<T>>>`'s, and
`hV`, the drop of the value (`valueGlue1`, `2`, `3`). Nodes without a `Weak` link give no `OptWeakDrop` (`hW`). -/
theorem rcGlue {fo : List (Nat × Bool)} {nW : FnName}
    (hbR : DropRc.Body prog nr pt sT sR sI) (hpR : DropRc.Ptrs fp nr)
    (hbO : DropOptRc.Body prog no) (hpO : DropOptRc.Ptrs fp no) (hno : no.ptr_drop_in_place_38 = nr.ptr_drop_in_place)
    (hS : RcSizes sT sR sI) (hfo : ∀ f ∈ fo, f.1 % 8 = 0 ∧ f.1 + 8 ≤ sT)
    (hV : ∀ kn an pre post, BoxAddr an sI → DropsFields o prog gp fp vp sI kn an
      (fo.map fun f => (24 + f.1, if f.2 then nW else no.ptr_drop_in_place)) pre post →
      DropsTo o prog gp fp vp nr.ptr_drop_in_place_91 kn (an + 24) pre post)
    (hW : true ∈ fo.map (·.2) → ∃ nw ptw sT' sR', nw.ptr_drop_in_place = nW ∧ OptWeakDrop.Body prog nw ptw sT' sR' sI ∧
      OptWeakDrop.Ptrs fp nw ∧ RcSizes sT' sR' sI) :
    RcGlue o prog gp fp vp fo sI nr.ptr_drop_in_place no.ptr_drop_in_place nW where
  offs f hf := by have := hfo f hf; have := hS.hR; have := hS.hI; omega
  sz := by have := hS.hR; have := hS.hI; omega
  shared kx kn ax an kd kd' kdn dl dr dl' dr' dn s pre hX hdl hax hN hdn han hs hs' hX1 hll hlr :=
    dropRc_shared o prog gp fp vp nr pt sT sR sI hbR hpR hS kx kn ax an kd kd' kdn dl dr dl' dr' dn s pre hX hdl hax hN hdn
      han hs hs' hX1 hll hlr
  last kx kn ax an kd dl dr dn dn' w w' pre m1 hX hdl hax hxn hN hdn han hF hN1 hdn' hw' :=
    dropRc_last o prog gp fp vp nr pt sT sR sI hbR hpR hS kx kn ax an kd dl dr dn dn' w w' pre m1 hX hdl hax hxn hN hdn
      han (hV kn an _ _ han hF) hN1 hdn' hw'
  optNone kx ax kd dl dr pre hX hdl hax := dropOptRc_none o prog gp fp vp no hbO hpO kx ax 8 kd dl dr pre hX hdl hax
  optSome kx kn ax an kd dl dr pre post hX hdl hax han hd :=
    dropOptRc_some o prog gp fp vp no hbO hpO kx kn ax an 8 kd dl dr pre post hX hdl hax sI
      (by have := hS.hR; have := hS.hI; omega) han (by rw [hno]; exact hd)
  weakNone h kx ax kd dl dr pre hX hdl hax := by
    obtain ⟨nw, ptw, sT', sR', rfl, hb, hp, hS'⟩ := hW h
    exact dropOptWeak_none o prog gp fp vp nw ptw sT' sR' sI hb hp kx ax kd dl dr pre hX hdl hax
  weakSome h kx kn ax an kd dl dr dn s w pre hX hdl hax hxn hN hdn han hs0 hs hw := by
    obtain ⟨nw, ptw, sT', sR', rfl, hb, hp, hS'⟩ := hW h
    exact dropOptWeak_some o prog gp fp vp nw ptw sT' sR' sI hb hp hS' kx kn ax an kd dl dr dn s w pre hX hdl hax hxn hN
      hdn han hs0 hs hw

/-- The drop of a node's value with one link (or any one field that needs a drop). -/
theorem valueGlue1 {ns : DropFields1.Names} {pv : List (Nat × Ty)} {f1 : Int} {o1 : Nat} {n1 : FnName}
    (hb : DropFields1.Body prog ns pv sT f1) (hp : DropFields1.Ptrs fp ns) (h1 : FieldOff pv f1 o1)
    (hS : RcSizes sT sR sI) (ho1 : o1 ≤ sT) (e1 : ns.ptr_drop_in_place_16 = n1) (kn : Nat) (an : Int)
    (pre post : List Allocation) (han : BoxAddr an sI)
    (h : DropsFields o prog gp fp vp sI kn an [(24 + o1, n1)] pre post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kn (an + 24) pre post := by
  obtain ⟨hL, _, hd, rfl⟩ := h
  obtain ⟨hLR, hLI, hLI8, hLI62⟩ := hS
  exact dropFields1 o prog gp fp vp ns pv sT f1 o1 hb hp h1 (by omega) (by omega) ho1 kn an sI 24 han rfl (by omega)
    pre _ hL (by rw [e1, Int.add_assoc]; exact_mod_cast hd)

/-- The same with two. -/
theorem valueGlue2 {ns : DropFields2.Names} {pv : List (Nat × Ty)} {f1 f2 : Int} {o1 o2 : Nat} {n1 n2 : FnName}
    (hb : DropFields2.Body prog ns pv sT f1 f2) (hp : DropFields2.Ptrs fp ns) (h1 : FieldOff pv f1 o1) (h2 : FieldOff pv f2 o2)
    (hS : RcSizes sT sR sI) (ho1 : o1 ≤ sT) (ho2 : o2 ≤ sT) (e1 : ns.ptr_drop_in_place_16 = n1) (e2 : ns.ptr_drop_in_place_78 = n2)
    (kn : Nat) (an : Int) (pre post : List Allocation) (han : BoxAddr an sI)
    (h : DropsFields o prog gp fp vp sI kn an [(24 + o1, n1), (24 + o2, n2)] pre post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kn (an + 24) pre post := by
  obtain ⟨hL, _, hd, hL2, _, hd2, rfl⟩ := h
  obtain ⟨hLR, hLI, hLI8, hLI62⟩ := hS
  exact dropFields2 o prog gp fp vp ns pv sT f1 f2 o1 o2 hb hp h1 h2 (by omega) (by omega) ho1 ho2 kn an sI 24 han rfl
    (by omega) pre _ _ hL hL2 (by rw [e1, Int.add_assoc]; exact_mod_cast hd) (by rw [e2, Int.add_assoc]; exact_mod_cast hd2)

/-- The same with three. -/
theorem valueGlue3 {ns : DropFields3.Names} {pv : List (Nat × Ty)} {f1 f2 f3 : Int} {o1 o2 o3 : Nat} {n1 n2 n3 : FnName}
    (hb : DropFields3.Body prog ns pv sT f1 f3 f2) (hp : DropFields3.Ptrs fp ns) (h1 : FieldOff pv f1 o1) (h2 : FieldOff pv f2 o2)
    (h3 : FieldOff pv f3 o3) (hS : RcSizes sT sR sI) (ho1 : o1 ≤ sT) (ho2 : o2 ≤ sT) (ho3 : o3 ≤ sT)
    (e1 : ns.ptr_drop_in_place_16 = n1) (e2 : ns.ptr_drop_in_place_15 = n2) (e3 : ns.ptr_drop_in_place_78 = n3)
    (kn : Nat) (an : Int) (pre post : List Allocation) (han : BoxAddr an sI)
    (h : DropsFields o prog gp fp vp sI kn an [(24 + o1, n1), (24 + o2, n2), (24 + o3, n3)] pre post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kn (an + 24) pre post := by
  obtain ⟨hL, _, hd, hL2, _, hd2, hL3, _, hd3, rfl⟩ := h
  obtain ⟨hLR, hLI, hLI8, hLI62⟩ := hS
  exact dropFields3 o prog gp fp vp ns pv sT f1 f2 f3 o1 o2 o3 hb hp h1 h2 h3 (by omega) (by omega) ho1 ho2 ho3 kn an sI 24
    han rfl (by omega) pre _ _ _ hL hL2 hL3 (by rw [e1, Int.add_assoc]; exact_mod_cast hd)
    (by rw [e2, Int.add_assoc]; exact_mod_cast hd2) (by rw [e3, Int.add_assoc]; exact_mod_cast hd3)
end

/-! ## `mem::drop` -/

/-- **`mem::drop::<Rc<RefCell<T>>>(rc)`** is the drop of the handle, in the callee's argument (allocation `pre.length + 1`):
from the memory `pre` to `post`, as `Library/RcDropChain.lean`'s theorems give it (with `recount_append` for the callee's
two locals). -/
theorem rcMemDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RcMemDrop.Names) (hb : RcMemDrop.Body prog ns) (hp : RcMemDrop.Ptrs fp ns) (kn : Nat) (an : Int) (sI : Nat) (hI : 0 < sI) :
    ∀ (pre post : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      BoxAddr an sI → post[r]? = pre[r]? →
      DropsTo o prog gp fp vp ns.ptr_drop_in_place (k + 1) x1
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
        (post ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩]) →
      Reaches o (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RcMemDrop.mem_drop ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre m k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 han hpr hd
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hR1 := hpr.trans hR
  have hlen1 : m.length = pre.length := by simpa using hd.length_eq
  obtain ⟨⟨p1, hp1⟩, -, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  simp only [FnIn, FnAt, Map.get?] at *
  replace hc1 := hc1 []
  simp only [List.append_nil] at hc1
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_of_getElem?_eq hR1]
  refine ⟨_, _, _, ?_, rfl⟩
  simp
  try solve_by_elim

end MiniRust.Library
