import Problems.SV0034.Problem
import Problems.SV0034.rust.Impl
import MiniRustLean.Frontend.Elab
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Library.BundlesRc
import MiniRustLean.Library.BundlesRcDrop
import MiniRustLean.Library.BundlesRcWeak
import MiniRustLean.Library.DropRc
import MiniRustLean.Library.RcClone
import MiniRustLean.Library.RcDropChain
import MiniRustLean.Library.RcMemDrop
import MiniRustLean.Library.RcOption
import MiniRustLean.Library.RcRef
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Proof.DropGlue
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Proof.LayoutRc
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import VGRustAdapterEntry.RcUse

/-! SV-0034's `Impl.Correct` for `rust/pop_queue.rs` (plan A8, a test of the proof tools, as `vg-tests/CL0159/Proof.lean`, which says how to
check it): the first element of a queue `Queue { front, back }` of `Option<Rc<RefCell<QueueCell>>>` links is taken out.

* The bytes of a cell and what a drop of a handle does to it; `free_queue_cell`: a summary for any program and caller.
* `pop_one`, `pop_more`: `pop_queue` on a queue of one cell and of more, over the library's summaries (`Lib`) of the functions of `Option`,
  `Rc` and `RefCell` that it calls. `ptr_eq` compares addresses: that the first and the last cell of a longer queue lie apart is a hypothesis.
* The queue as the entry lemma places it (`cfg`), the two cases over a whole queue, and the entry function on the adapter's arguments.
* The specification half, the translation's functions matched with the library's bundles, and `correct`. -/

namespace MiniRust.VGTest.SV0034
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Pop from "program.json" fn 3 leaving 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
minirust_generic_library Free from "program.json" fn 13 leaving 25

/-- The bytes of a link, kept folded while the code around it runs. -/
def lnk (p : Option (Nat × Int)) : Bytes := optPtrBytes p

@[minirust_simps, minirust_length] theorem lnk_length (p : Option (Nat × Int)) : (lnk p).length = 8 := by simp [lnk, optPtrBytes_length]

/-- The bytes of a cell: the counts, the borrow flag, `next`, `first`, padding. -/
abbrev cellB (s w : Nat) (f v : Int) (nx : Option (Nat × Int)) (pd : Bytes) : Bytes :=
  (u64Bytes s).toList ++ ((u64Bytes w).toList ++ (i64Bytes f ++ (lnk nx ++ ((i32Bytes v).toList ++ pd))))

/-- A cell's allocation. -/
abbrev cell (s w : Nat) (f v : Int) (nx : Option (Nat × Int)) (pd : Bytes) (a : Int) (live : Bool := true) : Allocation :=
  ⟨(cellB s w f v nx pd).toArray, a, 8, .Heap, live, ()⟩

/-- An allocation that starts with a strong count. -/
abbrev counted (s : Nat) (dn : Bytes) (a : Int) : Allocation := ⟨((u64Bytes s).toList ++ dn).toArray, a, 8, .Heap, true, ()⟩

/-- `QueueCell`'s link, `next`. -/
abbrev links : List (Nat × Bool) := [(0, false)]

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {nR nO nW : FnName}

/-- **A handle dropped, its node keeps others.** -/
theorem drop_shared (G : RcGlue o prog gp fp vp links 40 nR nO nW) {kz kn : Nat} {az an : Int} {kd : AllocationKind} {dl dr dn : Bytes} {s : Nat}
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) (hne : kn ≠ kz) (hN : m[kn]? = some (counted (s + 1) dn an)) (hdn : dn.length = 32)
    (bN : BoxAddr an 40) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp nR kz (az + dl.length) m (m.set kn (counted s dn an)) :=
  G.shared kz kn az an kd kd .Heap dl dr dl dr dn s m hZ hdl bz hN (by omega) bN hs hs' (by rw [List.getElem?_set_ne hne]; exact hZ) rfl rfl

theorem cell_at24 (s w : Nat) (f v : Int) (nx : Option (Nat × Int)) (pd : Bytes) (a : Int) (l : Bool) :
    cell s w f v nx pd a l = ⟨(((u64Bytes s).toList ++ ((u64Bytes w).toList ++ i64Bytes f)) ++ optPtrBytes nx ++ ((i32Bytes v).toList ++ pd)).toArray, a, 8, .Heap, l, ()⟩ := by
  simp only [cell, cellB, List.append_assoc]; rfl

theorem i32Bytes_toList_length (v : Int) : (i32Bytes v).toList.length = 4 := rfl

theorem cellB_length {s w : Nat} {f v : Int} {nx : Option (Nat × Int)} {pd : Bytes} (hpd : pd.length = 4) : (cellB s w f v nx pd).length = 40 := by
  simp [u64Bytes_size, i64Bytes_length, lnk_length, i32Bytes, hpd]

/-- **The last handle of a cell without a successor dropped**: the cell is deallocated. -/
theorem drop_end (G : RcGlue o prog gp fp vp links 40 nR nO nW) {kz kh : Nat} {az ah : Int} {kd : AllocationKind} {dl dr pd : Bytes} {v : Int}
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ ptrBytes kh ah ++ dr).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) (hne : kz ≠ kh) (hH : m[kh]? = some (cell 1 1 0 v none pd ah)) (hpd : pd.length = 4)
    (bH : BoxAddr ah 40) :
    DropsTo o prog gp fp vp nR kz (az + dl.length) m (m.set kh (cell 0 0 0 v none pd ah false)) := by
  have hl := List.lt_length_of_getElem?_some hH
  have hd : ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0)).length = 24 := by simp [u64Bytes_size, i64Bytes_length]
  have h2 := G.optNone kh ah .Heap ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0)) ((i32Bytes v).toList ++ pd)
    (m.set kh (cell 0 1 0 v none pd ah)) ((List.getElem?_set_self hl).trans (congrArg some (cell_at24 ..))) (by rw [hd])
    (by rw [hd]; simpa [i32Bytes, hpd] using bH)
  have := G.last kz kh az ah kd dl dr (i64Bytes 0 ++ (lnk none ++ ((i32Bytes v).toList ++ pd))) (i64Bytes 0 ++ (lnk none ++ ((i32Bytes v).toList ++ pd))) 0 0
    m (m.set kh (cell 0 1 0 v none pd ah)) hZ hdl bz hne hH (by simp [i64Bytes_length, lnk_length, i32Bytes, hpd]) bH
    ⟨⟨_, _, _, cellB_length hpd, List.getElem?_set_self hl⟩, _, by rw [hd] at h2; exact h2, rfl⟩
    (List.getElem?_set_self hl) (by simp [i64Bytes_length, lnk_length, i32Bytes, hpd]) (by omega)
  rw [List.set_set] at this
  exact this

/-- **The last handle of a cell dropped, its successor keeps others**: the cell is deallocated. -/
theorem drop_next (G : RcGlue o prog gp fp vp links 40 nR nO nW) {kz kh kn : Nat} {az ah an : Int} {kd : AllocationKind} {dl dr pd dn : Bytes} {v : Int} {s : Nat}
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ ptrBytes kh ah ++ dr).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) (hne : kz ≠ kh) (hhn : kh ≠ kn) (hH : m[kh]? = some (cell 1 1 0 v (some (kn, an)) pd ah)) (hpd : pd.length = 4)
    (bH : BoxAddr ah 40) (hN : m[kn]? = some (counted (s + 1) dn an)) (hdn : dn.length = 32)
    (bN : BoxAddr an 40) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp nR kz (az + dl.length) m ((m.set kh (cell 0 0 0 v (some (kn, an)) pd ah false)).set kn (counted s dn an)) := by
  have hl := List.lt_length_of_getElem?_some hH
  have hd : ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0)).length = 24 := by simp [u64Bytes_size, i64Bytes_length]
  have hH1 : (m.set kh (cell 0 1 0 v (some (kn, an)) pd ah))[kh]? = some ⟨(((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0)) ++ ptrBytes kn an ++ ((i32Bytes v).toList ++ pd)).toArray, ah, 8, .Heap, true, ()⟩ :=
    (List.getElem?_set_self hl).trans (congrArg some (cell_at24 ..))
  have b1 : BoxAddr ah (((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0)).length + 8 + ((i32Bytes v).toList ++ pd).length) := by
    rw [hd]; simpa [i32Bytes, hpd] using bH
  have h2 := G.optSome kh kn ah an .Heap _ _ _ _ hH1 (by rw [hd]) b1 bN
    (drop_shared G hH1 (by rw [hd]) b1 (Ne.symm hhn) ((List.getElem?_set_ne hhn).trans hN) hdn bN hs hs')
  have := G.last kz kh az ah kd dl dr (i64Bytes 0 ++ (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd))) (i64Bytes 0 ++ (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd))) 0 0
    m ((m.set kh (cell 0 1 0 v (some (kn, an)) pd ah)).set kn (counted s dn an)) hZ hdl bz hne hH (by simp [i64Bytes_length, lnk_length, i32Bytes, hpd]) bH
    ⟨⟨_, _, _, cellB_length hpd, List.getElem?_set_self hl⟩, _, by rw [hd] at h2; exact h2, rfl⟩
    ((List.getElem?_set_ne (Ne.symm hhn)).trans (List.getElem?_set_self hl)) (by simp [i64Bytes_length, lnk_length, i32Bytes, hpd]) (by omega)
  rw [List.set_comm _ _ (Ne.symm hhn), List.set_set] at this
  exact this

/-- A handle `(kh, ah)` in a local beyond `pre`, dropped, turns the memory `pre` into `post`. -/
def Drops (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (nR : FnName) (kh : Nat) (ah : Int) (pre post : List Allocation) : Prop :=
  ∀ (L : List Allocation) (kz : Nat) (az : Int), (pre ++ L)[kz]? = some ⟨(ptrBytes kh ah).toArray, az, 8, .Stack, true, ()⟩ → LocalAddr az 8 8 →
    DropsTo o prog gp fp vp nR kz az (pre ++ L) (post ++ L)

theorem Drops.append {kh : Nat} {ah : Int} {pre post : List Allocation} (h : Drops o prog gp fp vp nR kh ah pre post) (L : List Allocation) :
    Drops o prog gp fp vp nR kh ah (pre ++ L) (post ++ L) := fun L' kz az hZ ha => by
  rw [List.append_assoc] at hZ ⊢
  rw [List.append_assoc]
  exact h _ kz az hZ ha

theorem box_of_local {az : Int} (h : LocalAddr az 8 8) : BoxAddr az (([] : Bytes).length + 8 + ([] : Bytes).length) := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1, h2, by simp only [List.length_nil]; omega⟩

theorem drops_shared (G : RcGlue o prog gp fp vp links 40 nR nO nW) {kn : Nat} {an : Int} {dn : Bytes} {s : Nat}
    {m : List Allocation} (hN : m[kn]? = some (counted (s + 1) dn an)) (hdn : dn.length = 32)
    (bN : BoxAddr an 40) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) : Drops o prog gp fp vp nR kn an m (m.set kn (counted s dn an)) := fun L kz az hZ ha => by
  have hN' := getElem?_append_of_some (l₂ := L) hN
  have := drop_shared G (dl := []) (dr := []) (by simpa using hZ) rfl (box_of_local ha) (fun h => by rw [← h, hN'] at hZ; simp at hZ) hN' hdn bN hs hs'
  rw [List.set_append_left _ _ (List.lt_length_of_getElem?_some hN)] at this
  simpa using this

theorem drops_next (G : RcGlue o prog gp fp vp links 40 nR nO nW) {kh kn : Nat} {ah an : Int} {pd dn : Bytes} {v : Int} {s : Nat}
    {m : List Allocation} (hhn : kh ≠ kn) (hH : m[kh]? = some (cell 1 1 0 v (some (kn, an)) pd ah)) (hpd : pd.length = 4)
    (bH : BoxAddr ah 40) (hN : m[kn]? = some (counted (s + 1) dn an)) (hdn : dn.length = 32)
    (bN : BoxAddr an 40) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    Drops o prog gp fp vp nR kh ah m ((m.set kh (cell 0 0 0 v (some (kn, an)) pd ah false)).set kn (counted s dn an)) := fun L kz az hZ ha => by
  have hH' := getElem?_append_of_some (l₂ := L) hH
  have := drop_next G (dl := []) (dr := []) (by simpa using hZ) rfl (box_of_local ha) (fun h => by rw [h, hH'] at hZ; simp at hZ) hhn hH' hpd bH
    (getElem?_append_of_some hN) hdn bN hs hs'
  rw [List.set_append_left _ _ (List.lt_length_of_getElem?_some hH), List.set_append_left _ _ (by simpa using List.lt_length_of_getElem?_some hN)] at this
  simpa using this
end

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **Summary of `free_queue_cell(p)`**: the handle `p` is dropped. -/
theorem free_summary (ns : Free.Names) (hb : Free.Body prog ns) (hp : Free.Ptrs fp ns) (nM : RcMemDrop.Names) (bM : RcMemDrop.Body prog nM)
    (pM : RcMemDrop.Ptrs fp nM) (eM : nM.mem_drop = ns.mem_drop) {kh : Nat} {ah : Int} (bH : BoxAddr ah 40) {pre post : List Allocation}
    (hD : Drops o prog gp fp vp nM.ptr_drop_in_place kh ah pre post) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → post[r]? = pre[r]? → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      Reaches o (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Free.translation_free_queue_cell ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hpr hr h0 h1
  subst hk
  have hlen : post.length = pre.length := by
    have := (hD [⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩] pre.length x1 (by simp) h1).length_eq
    simpa using this
  have sM := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (hk : (pre ++ L).length = k) h1 h2 h3 h4 (h5 : pre.length ≤ r) =>
    rcMemDrop_summary o prog gp fp vp nM bM pM kh ah 40 (by omega) (pre ++ L) (post ++ L) k r raddr x0 x1 acc cf callers nb ub c out hk h1 h2 h3 h4 bH (by rw [List.getElem?_append_right h5, List.getElem?_append_right (by omega), hlen])
      ((hD.append L) [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩]
        (k + 1) x1 (by subst hk; rw [List.getElem?_append_right (by omega)]; simp) h4)
  have fM := bM.mem_drop; have qM := pM.mem_drop
  rw [eM] at fM qM
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [soloMachine, callFrame1] at ⊢
  minirust_walk_at [RcMemDrop.mem_drop] sM entering 2
  simp only [← hlen] at ⊢
  replace hR := hpr.trans hR
  rw [← hlen] at hrl
  minirust_run 40
  minirust_return_unit
end


/-- What `pop_queue` calls: the library's functions, at the type `QueueCell` (fields `pt`). -/
structure Lib (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (ns : Pop.Names) (pt : List (Nat × Ty))
    (nC : OptRcClone.Names) (nU : OptRcUnwrap.Names) (nA : OptRcAsRef.Names) (nV : OptRcUnwrapRef.Names) (nE : RcPtrEq.Names)
    (nD : RcDeref.Names) (nB : RefCellBorrow.Names) (nF : RefDeref.Names) (nR : RefDrop.Names) (nL : Free.Names) (nM : RcMemDrop.Names) : Prop where
  bC : OptRcClone.Body prog nC pt 16 24 40
  pC : OptRcClone.Ptrs fp nC
  eC : nC.Option_clone = ns.Option_clone
  bU : OptRcUnwrap.Body prog nU
  pU : OptRcUnwrap.Ptrs fp nU
  eU : nU.Option_unwrap = ns.Option_unwrap
  bA : OptRcAsRef.Body prog nA
  pA : OptRcAsRef.Ptrs fp nA
  eA : nA.Option_as_ref = ns.Option_as_ref
  bV : OptRcUnwrapRef.Body prog nV
  pV : OptRcUnwrapRef.Ptrs fp nV
  eV : nV.Option_unwrap = ns.Option_unwrap_7
  bE : RcPtrEq.Body prog nE
  pE : RcPtrEq.Ptrs fp nE
  eE : nE.Rc_ptr_eq = ns.Rc_ptr_eq
  bD : RcDeref.Body prog nD pt 16 24 40
  pD : RcDeref.Ptrs fp nD
  eD : nD.Rc_deref = ns.Rc_deref
  bB : RefCellBorrow.Body prog nB pt 16 24
  pB : RefCellBorrow.Ptrs fp nB
  eB : nB.RefCell_borrow = ns.RefCell_borrow
  bF : RefDeref.Body prog nF pt 16
  pF : RefDeref.Ptrs fp nF
  eF : nF.Ref_deref = ns.Ref_deref
  bR : RefDrop.Body prog nR
  pR : RefDrop.Ptrs fp nR
  eR : nR.ptr_drop_in_place = ns.ptr_drop_in_place
  bL : Free.Body prog nL
  pL : Free.Ptrs fp nL
  eL : nL.translation_free_queue_cell = ns.translation_free_queue_cell
  bM : RcMemDrop.Body prog nM
  pM : RcMemDrop.Ptrs fp nM
  eM : nM.mem_drop = nL.mem_drop

/-- **`pop_queue(q)`**, `q` the queue in the allocation `kx`, turns the memory `pre` into `post` and returns `v`. -/
def PopsTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Pop.Names)
    (kx : Nat) (ax : Int) (v : Int) (pre post : List Allocation) : Prop :=
  post.length = pre.length ∧ ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      (pre ++ L).length = k → RetSlot (pre ++ L) r raddr 4 4 → pre.length ≤ r →
      LocalAddr raddr 4 4 → LocalAddr x0 4 4 → LocalAddr x1 8 8 →
      Reaches o (CallExit prog gp fp vp (post ++ L) r raddr 4 (i32Bytes v) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨Array.replicate 4 .Uninit, x0, 4, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Pop.translation_pop_queue ns) 36 k x0 x1 nb ub r raddr :: cf :: callers) out c)

/-- The queue's allocation. -/
abbrev queue (f b : Option (Nat × Int)) (a : Int) : Allocation := ⟨(optPtrBytes f ++ optPtrBytes b).toArray, a, 8, .Stack, true, ()⟩

/-- What a call of the drop glue `f` (start block `st`) on the pointer `(kz, az)` does, in summary form. -/
abbrev GlueRun (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (st : Nat)
    (kz : Nat) (az : Int) (pre post : List Allocation) : Prop :=
  ∀ (k : Nat) (x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (bb : BbName) (ub : Option BbName) (c : Nat) (out : String), pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
    Reaches o (CallExitZ prog gp fp vp post cf callers bb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kz az).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 f st k x0 x1 bb ub :: cf :: callers) out c)

theorem _root_.MiniRust.DropsTo.run {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {n : FnName} {kz : Nat} {az : Int}
    {pre post : List Allocation} (h : DropsTo o prog gp fp vp n kz az pre post) {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat}
    (hf : FnIn prog n (glueFn ls bl st)) : GlueRun o prog gp fp vp (glueFn ls bl st) st kz az pre post := by
  obtain ⟨-, -, f, ls', bl', st', rfl, hf', H⟩ := h
  have e := Option.some.inj (hf.symm.trans hf')
  obtain rfl : st = st' := by have := congrArg Function.start e; simpa [glueFn] using this
  rw [← e] at H
  intro k x0 x1 acc cf callers bb ub c out hk h0 h1
  simpa using H [] k x0 x1 acc cf callers bb ub c out (by simpa using hk) h0 h1

-- An allocation below the locals, as a summary's side condition states it.
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine getElem?_append_of_some ?_
      repeat (apply getElem?_set_of_ne_some (by omega))
      first
        | assumption
        | (rw [List.getElem?_set_self (by first | omega | (simp only [List.length_set]; omega))]
           (try rfl)
           done)))

theorem i32Bytes_size (v : Int) : (i32Bytes v).size = 4 := rfl
attribute [minirust_simps, minirust_length] i32Bytes_toList_length i32Bytes_size

-- The size of a cell given by its fields.
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (simp only [i32Bytes_size]; omega))

/-- Lengths and offsets in the instances of the library's summaries. -/
macro "node_simp" "at" h:Lean.Parser.Tactic.locationHyp : tactic => `(tactic| simp only [List.length_append, Array.length_toList, u64Bytes_size,
  i64Bytes_length, lnk_length, List.length_nil, Nat.reduceAdd, Nat.reduceMod, Nat.cast_ofNat, Int.natCast_zero, Int.add_zero, Nat.zero_add, Nat.add_zero, List.append_assoc,
  List.nil_append, List.append_nil, Int.add_assoc, Int.reduceAdd, Option.map_some, optPtrBytes_some, ptrBytes_length, i32Bytes_toList_length] at $h)

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) {nO nW : FnName}

/-- `free_queue_cell(p)`, the cell keeps other handles. -/
theorem free_shared (ns : Free.Names) (hb : Free.Body prog ns) (hp : Free.Ptrs fp ns) (nM : RcMemDrop.Names) (bM : RcMemDrop.Body prog nM)
    (pM : RcMemDrop.Ptrs fp nM) (eM : nM.mem_drop = ns.mem_drop) (G : RcGlue o prog gp fp vp links 40 nM.ptr_drop_in_place nO nW)
    {kn : Nat} {an : Int} (dn : Bytes) (s : Nat) (hdn : dn.length = 32) (bN : BoxAddr an 40) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → r ≠ kn → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kn]? = some (counted (s + 1) dn an) →
      Reaches o (CallExit prog gp fp vp (pre.set kn (counted s dn an)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Free.translation_free_queue_cell ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) :=
  fun _ k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr1 hr h0 h1 hN =>
    free_summary o prog gp fp vp ns hb hp nM bM pM eM bN (drops_shared G hN hdn bN hs hs') k r raddr x0 x1 acc cf callers nb ub c out hk hslot
      (List.getElem?_set_ne (Ne.symm hr1)) hr h0 h1

/-- `free_queue_cell(p)`, the last handle of the cell, whose successor keeps others. -/
theorem free_next (ns : Free.Names) (hb : Free.Body prog ns) (hp : Free.Ptrs fp ns) (nM : RcMemDrop.Names) (bM : RcMemDrop.Body prog nM)
    (pM : RcMemDrop.Ptrs fp nM) (eM : nM.mem_drop = ns.mem_drop) (G : RcGlue o prog gp fp vp links 40 nM.ptr_drop_in_place nO nW)
    {kh kn : Nat} {ah an : Int} (v : Int) (pd dn : Bytes) (s : Nat) (hhn : kh ≠ kn) (hpd : pd.length = 4) (bH : BoxAddr ah 40)
    (hdn : dn.length = 32) (bN : BoxAddr an 40) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → r ≠ kh → r ≠ kn → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kh]? = some (cell 1 1 0 v (some (kn, an)) pd ah) → pre[kn]? = some (counted (s + 1) dn an) →
      Reaches o (CallExit prog gp fp vp ((pre.set kh (cell 0 0 0 v (some (kn, an)) pd ah false)).set kn (counted s dn an)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Free.translation_free_queue_cell ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) :=
  fun _ k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr1 hr2 hr h0 h1 hH hN =>
    free_summary o prog gp fp vp ns hb hp nM bM pM eM bH (drops_next G hhn hH hpd bH hN hdn bN hs hs') k r raddr x0 x1 acc cf callers nb ub c out hk hslot
      ((List.getElem?_set_ne (Ne.symm hr2)).trans (List.getElem?_set_ne (Ne.symm hr1))) hr h0 h1
end
/-- The offset of `first` in a cell, as the execution computes it. -/
@[minirust_simps] theorem toNat_first (a : Int) : Int.toNat (a + 24 + 8 - a) = 32 := by omega

theorem four {l : Bytes} (h : l.length = 4) : ∃ d0 d1 d2 d3, l = [d0, d1, d2, d3] := by
  match l, h with
  | [_, _, _, _], _ => exact ⟨_, _, _, _, rfl⟩

open Lean Meta Elab Tactic in
/-- `fold_bytes b n h`: every array literal of `n` bytes in the goal that is `b.toArray` by unfolding and by `h : pd = […]` is written so. -/
elab "fold_bytes " b:term:max n:num h:ident : tactic => withMainContext do
  let ty ← mkAppM ``List #[← mkAppM ``AbstractByte #[mkApp (mkConst ``BasicProvenance) (mkConst ``Unit)]]
  let b ← instantiateMVars (← Term.elabTermEnsuringType b ty)
  let some (_, l, r) := (← instantiateMVars (← inferType (← getLocalDeclFromUserName h.getId).toExpr)).eq? | throwError "not an equation"
  let ba ← mkAppM ``List.toArray #[b.replace fun e => if e == l then some r else none]
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← Meta.transform t (pre := fun e => do
    if e.isAppOfArity ``List.toArray 2 then
      if let some (_, es) := e.appArg!.listLit? then
        if es.length == n.getNat then
          if ← isDefEq e ba then return .done ba
    return .continue)
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- The next step reads a cell's bytes `b`: they are literal for it (`hp`: the padding). -/
macro "read_cell " b:term " with " hp:ident : tactic => `(tactic| (
  obtain ⟨_, _, _, _, hpl⟩ := four $hp
  have hlit := Eq.refl (List.toArray $b)
  conv at hlit =>
    rhs
    simp only [hpl, u64Bytes, i64Bytes, i64LE, i32Bytes, lnk, optPtrBytes_none, optPtrBytes_some, ptrBytes, List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
  rw [hlit]
  minirust_step
  clear hlit
  fold_bytes $b 40 hpl
  rw [← hpl]
  clear hpl))



/-- Eight bytes, each written. -/
theorem set_eight {α : Type _} {l : List α} (h : l.length = 8) (b0 b1 b2 b3 b4 b5 b6 b7 : α) :
    (((((((l.set 0 b0).set 1 b1).set 2 b2).set 3 b3).set 4 b4).set 5 b5).set 6 b6).set 7 b7 = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

/-- The writes of `pop_queue` on a queue of one cell, the last one of each allocation. -/
theorem sets_one {m : List Allocation} {kx kh : Nat} (h : kx ≠ kh) (C1 Q1 C2 Q2 : Allocation) :
    (((m.set kh C1).set kx Q1).set kh C2).set kx Q2 = (m.set kh C2).set kx Q2 := by
  rw [List.set_comm Q1 C2 h, List.set_set, List.set_set]

/-- The writes of `pop_queue` on a longer queue: the second cell ends as it was. -/
theorem sets_more {m : List Allocation} {kx kh kn : Nat} (hxh : kx ≠ kh) (hxn : kx ≠ kn) (hhn : kh ≠ kn) (C1 N1 C2 Q C3 N : Allocation) (hN : m[kn]? = some N) :
    (((((m.set kh C1).set kn N1).set kh C2).set kx Q).set kh C3).set kn N = (m.set kh C3).set kx Q := by
  apply List.ext_getElem?
  intro i
  have hln := List.lt_length_of_getElem?_some hN
  simp only [List.getElem?_set, List.length_set]
  grind



/-- **A queue of one cell.** -/
theorem pop_one {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Pop.Names} {pt : List (Nat × Ty)}
    {nC nU nA nV nE nD nB nF nR nL nM} (lib : Lib prog fp ns pt nC nU nA nV nE nD nB nF nR nL nM)
    (hb : Pop.Body prog ns) (hp : Pop.Ptrs fp ns) {nW : FnName} (G : RcGlue o prog gp fp vp links 40 nM.ptr_drop_in_place ns.ptr_drop_in_place_14 nW)
    {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat} (f14 : FnIn prog ns.ptr_drop_in_place_14 (glueFn ls bl st))
    (q14 : ∃ p, FnAt fp ns.ptr_drop_in_place_14 p)
    {kx kh : Nat} {ax ah v : Int} {pd : Bytes} {pre : List Allocation} (hv : -2147483648 ≤ v ∧ v < 2147483648) (hpd : pd.length = 4)
    (hX : pre[kx]? = some (queue (some (kh, ah)) (some (kh, ah)) ax)) (bX : LocalAddr ax 8 16)
    (hH : pre[kh]? = some (cell 2 1 0 v none pd ah)) (bH : BoxAddr ah 40) :
    PopsTo o prog gp fp vp ns kx ax v pre ((pre.set kh (cell 0 0 0 v none pd ah false)).set kx (queue none none ax)) := by
  have hxh : kx ≠ kh := fun h => by rw [h, hH] at hX; simp at hX
  refine ⟨by simp, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hslot hpr hr h0 h1
  have hlx := List.lt_length_of_getElem?_some hX
  have hlh := List.lt_length_of_getElem?_some hH
  have hrx : r ≠ kx := by omega
  have hrh : r ≠ kh := by omega
  rw [← List.set_append_left _ _ (by simpa using hlx), ← List.set_append_left _ _ hlh]
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hH := getElem?_append_of_some (l₂ := L) hH
  clear hpr hlx hlh
  generalize pre ++ L = m at *
  subst hk
  have hlx := List.lt_length_of_getElem?_some hX
  have hlh := List.lt_length_of_getElem?_some hH
  have hdn : (((u64Bytes 1).toList ++ (i64Bytes 0 ++ (lnk none ++ ((i32Bytes v).toList ++ pd)))) : Bytes).length = 32 := by
    simp [u64Bytes_size, i64Bytes_length, lnk_length, i32Bytes, hpd]
  -- the drops
  have bX1 : BoxAddr ax (([] : Bytes).length + 8 + (ptrBytes kh ah).length) := by obtain ⟨h1, h2, h3⟩ := bX; exact ⟨h1, h2, by simp only [List.length_nil, ptrBytes_length]; omega⟩
  have bX2 : BoxAddr ax ((optPtrBytes none).length + 8 + ([] : Bytes).length) := by obtain ⟨h1, h2, h3⟩ := bX; exact ⟨h1, h2, by simp only [List.length_nil, optPtrBytes_length]; omega⟩
  have dF := fun (M : List Allocation) (h1 : M[kx]? = some (queue (some (kh, ah)) (some (kh, ah)) ax)) (h2 : M[kh]? = some (cell 2 1 0 v none pd ah)) =>
    (G.optSome kx kh ax ah .Stack [] (ptrBytes kh ah) M _ h1 rfl bX1 bH (drop_shared G (dl := []) h1 rfl bX1 (Ne.symm hxh) h2 hdn bH (by omega) (by omega))).run f14
  have dB := fun (M : List Allocation) (h1 : M[kx]? = some (queue none (some (kh, ah)) ax)) (h2 : M[kh]? = some (cell 1 1 0 v none pd ah)) =>
    (G.optSome kx kh ax ah .Stack (optPtrBytes none) [] M _ (by rw [List.append_nil]; exact h1) rfl bX2 bH (drop_end G (by rw [List.append_nil]; exact h1) rfl bX2 hxh h2 hpd bH)).run f14
  obtain ⟨bC, pC, eC, bU, pU, eU, bA, pA, eA, bV, pV, eV, bE, pE, eE, bD, pD, eD, bB, pB, eB, bF, pF, eF, bR, pR, eR, bL, pL, eL, bM, pM, eM⟩ := lib
  have fC := bC.Option_clone; have qC := pC.Option_clone
  have fU := bU.Option_unwrap; have qU := pU.Option_unwrap
  have fA := bA.Option_as_ref; have qA := pA.Option_as_ref
  have fV := bV.Option_unwrap; have qV := pV.Option_unwrap
  have fE := bE.Rc_ptr_eq; have qE := pE.Rc_ptr_eq
  have fD := bD.Rc_deref; have qD := pD.Rc_deref
  have fB := bB.RefCell_borrow; have qB := pB.RefCell_borrow
  have fF := bF.Ref_deref; have qF := pF.Ref_deref
  have fR := bR.ptr_drop_in_place; have qR := pR.ptr_drop_in_place
  have fL := bL.translation_free_queue_cell; have qL := pL.translation_free_queue_cell
  rw [eC] at fC qC; rw [eU] at fU qU; rw [eA] at fA qA; rw [eV] at fV qV; rw [eE] at fE qE; rw [eD] at fD qD; rw [eB] at fB qB
  rw [eF] at fF qF; rw [eR] at fR qR; rw [eL] at fL qL
  have sL := free_shared (kn := kh) (an := ah) o prog gp fp vp nL bL pL nM bM pM eM G ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (lnk none ++ ((i32Bytes v).toList ++ pd)))) 2 hdn bH (by omega) (by omega)
  revert hb hp
  intro hb hp
  minirust_open hb hp
  obtain ⟨w0, w1, w2, w3, hrl, hR, -⟩ := hslot.elim4
  have hp0 : RcPtr (some (kh, ah)) := by
    rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := bH; omega
  have sC := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcCloneSome_summary o prog gp fp vp nC pt 16 24 40 bC pC kh ah 2 ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (lnk none ++ ((i32Bytes v).toList ++ pd))))
    pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Stack [] (ptrBytes kh ah)
  have sU := optRcUnwrap_summary o prog gp fp vp nU bU pU kh ah
  have sA := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kh, ah)) pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Stack (ptrBytes kh ah) []
  have sV := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcUnwrapRef_summary o prog gp fp vp nV bV pV kx (ax + 8) pre k r raddr x0 x1 acc cf callers bb ub c out (ptrBytes kh ah ++ ptrBytes kh ah) ax 8 .Stack
  have sE := fun pre k r raddr x0 x1 x2 acc cf callers bb ub c out k1 ax1 => rcPtrEq_summary o prog gp fp vp nE bE pE kh kh ah ah pre k r raddr x0 x1 x2 acc cf callers bb ub c out k1 kx ax1 ax .Stack .Stack [] [] (ptrBytes kh ah) []
  have sD := fun pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcDeref_summary o prog gp fp vp nD pt 16 24 40 bD pD kh ah (cellB 3 1 0 v none pd) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
  have sB := refCellBorrow_summary o prog gp fp vp nB pt 16 24 bB pB kh ah 0 ((u64Bytes 3).toList ++ (u64Bytes 1).toList) (lnk none ++ ((i32Bytes v).toList ++ pd)) .Heap
  have sF := refDeref_summary o prog gp fp vp nF pt 16 bF pF kh ah 1 ((u64Bytes 3).toList ++ (u64Bytes 1).toList) (lnk none ++ ((i32Bytes v).toList ++ pd)) .Heap
  have sR := refDropZ_summary o prog gp fp vp nR bR pR kh ah 0 ((u64Bytes 3).toList ++ (u64Bytes 1).toList) (lnk none ++ ((i32Bytes v).toList ++ pd)) .Heap
  node_simp at sC sU sA sV sE sD sB sF sR dF dB
  simp only [ite_true] at sE
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_walk_at [OptRcClone.Option_clone] sC entering 2
  minirust_walk_at [OptRcUnwrap.Option_unwrap] sU entering 2
  minirust_walk_at [OptRcAsRef.Option_as_ref] sA entering 2
  minirust_walk_at [OptRcUnwrapRef.Option_unwrap] sV entering 2
  minirust_walk_at [RcPtrEq.Rc_ptr_eq] sE entering 3
  minirust_walk_at [RcDeref.Rc_deref] sD entering 2
  minirust_walk_at [RefCellBorrow.RefCell_borrow] sB entering 2
  minirust_walk_at [RefDeref.Ref_deref] sF entering 2
  minirust_walk_to_block 9 3
  read_cell ((u64Bytes 3).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 1 ++ (lnk none ++ ((i32Bytes v).toList ++ pd))))) with hpd
  minirust_walk_at [RefDrop.ptr_drop_in_place] sR entering 2
  minirust_walk_at [Free.translation_free_queue_cell] sL entering 2
  minirust_walk_at [MiniRust.glueFn] dF entering 2
  minirust_walk_at [MiniRust.glueFn] dB entering 2
  minirust_run 60
  simp only [set_eight (optPtrBytes_length _)] at ⊢
  rw [sets_one hxh]
  minirust_return_any


/-- **A queue of more than one cell**, the second one `(kn, an)`, the last one `(kb, ab)`. -/
theorem pop_more {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Pop.Names} {pt : List (Nat × Ty)}
    {nC nU nA nV nE nD nB nF nR nL nM} (lib : Lib prog fp ns pt nC nU nA nV nE nD nB nF nR nL nM)
    (hb : Pop.Body prog ns) (hp : Pop.Ptrs fp ns) {nW : FnName} (G : RcGlue o prog gp fp vp links 40 nM.ptr_drop_in_place ns.ptr_drop_in_place_14 nW)
    {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat} (f14 : FnIn prog ns.ptr_drop_in_place_14 (glueFn ls bl st))
    (q14 : ∃ p, FnAt fp ns.ptr_drop_in_place_14 p)
    {kx kh kn kb : Nat} {ax ah an ab v : Int} {pd dn : Bytes} {t : Nat} {pre : List Allocation} (hv : -2147483648 ≤ v ∧ v < 2147483648) (hpd : pd.length = 4)
    (hX : pre[kx]? = some (queue (some (kh, ah)) (some (kb, ab)) ax)) (bX : LocalAddr ax 8 16)
    (hH : pre[kh]? = some (cell 1 1 0 v (some (kn, an)) pd ah)) (bH : BoxAddr ah 40)
    (hN : pre[kn]? = some (counted t dn an)) (bN : BoxAddr an 40) (hdn : dn.length = 32) (hs : 1 ≤ t) (hs' : t + 1 < 18446744073709551616)
    (hhn : kh ≠ kn) (bb' : BoxAddr ab 40) (hab : ah ≠ ab) :
    PopsTo o prog gp fp vp ns kx ax v pre ((pre.set kh (cell 0 0 0 v (some (kn, an)) pd ah false)).set kx (queue (some (kn, an)) (some (kb, ab)) ax)) := by
  have hxn : kx ≠ kn := fun h => by rw [h, hN] at hX; simp at hX
  have hxh : kx ≠ kh := fun h => by rw [h, hH] at hX; simp at hX
  refine ⟨by simp, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hslot hpr hr h0 h1
  have hlx := List.lt_length_of_getElem?_some hX
  have hlh := List.lt_length_of_getElem?_some hH
  have hln := List.lt_length_of_getElem?_some hN
  have hrx : r ≠ kx := by omega
  have hrn : r ≠ kn := by omega
  have hrh : r ≠ kh := by omega
  rw [← List.set_append_left _ _ (by simpa using hlx), ← List.set_append_left _ _ hlh]
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hH := getElem?_append_of_some (l₂ := L) hH
  replace hN := getElem?_append_of_some (l₂ := L) hN
  clear hpr hlx hlh hln
  generalize pre ++ L = m at *
  subst hk
  have hlx := List.lt_length_of_getElem?_some hX
  have hlh := List.lt_length_of_getElem?_some hH
  have hln := List.lt_length_of_getElem?_some hN
  have hd1 : (((u64Bytes 1).toList ++ (i64Bytes 1 ++ (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd)))) : Bytes).length = 32 := by
    simp [u64Bytes_size, i64Bytes_length, lnk_length, i32Bytes, hpd]
  have bX1 : BoxAddr ax (([] : Bytes).length + 8 + (ptrBytes kb ab).length) := by obtain ⟨h1, h2, h3⟩ := bX; exact ⟨h1, h2, by simp only [List.length_nil, ptrBytes_length]; omega⟩
  have dF := fun (M : List Allocation) (h1 : M[kx]? = some (queue (some (kh, ah)) (some (kb, ab)) ax)) (h2 : M[kh]? = some (cell 2 1 1 v (some (kn, an)) pd ah)) =>
    (G.optSome kx kh ax ah .Stack [] (ptrBytes kb ab) M _ h1 rfl bX1 bH (drop_shared G (dl := []) h1 rfl bX1 (Ne.symm hxh) h2 hd1 bH (by omega) (by omega))).run f14
  obtain ⟨bC, pC, eC, bU, pU, eU, bA, pA, eA, bV, pV, eV, bE, pE, eE, bD, pD, eD, bB, pB, eB, bF, pF, eF, bR, pR, eR, bL, pL, eL, bM, pM, eM⟩ := lib
  have fC := bC.Option_clone; have qC := pC.Option_clone
  have fU := bU.Option_unwrap; have qU := pU.Option_unwrap
  have fA := bA.Option_as_ref; have qA := pA.Option_as_ref
  have fV := bV.Option_unwrap; have qV := pV.Option_unwrap
  have fE := bE.Rc_ptr_eq; have qE := pE.Rc_ptr_eq
  have fD := bD.Rc_deref; have qD := pD.Rc_deref
  have fB := bB.RefCell_borrow; have qB := pB.RefCell_borrow
  have fF := bF.Ref_deref; have qF := pF.Ref_deref
  have fR := bR.ptr_drop_in_place; have qR := pR.ptr_drop_in_place
  have fL := bL.translation_free_queue_cell; have qL := pL.translation_free_queue_cell
  rw [eC] at fC qC; rw [eU] at fU qU; rw [eA] at fA qA; rw [eV] at fV qV; rw [eE] at fE qE; rw [eD] at fD qD; rw [eB] at fB qB
  rw [eF] at fF qF; rw [eR] at fR qR; rw [eL] at fL qL
  have sL := free_next o prog gp fp vp nL bL pL nM bM pM eM G v pd dn t hhn hpd bH hdn bN hs hs'
  revert hb hp
  intro hb hp
  minirust_open hb hp
  obtain ⟨w0, w1, w2, w3, hrl, hR, -⟩ := hslot.elim4
  have hp0 : RcPtr (some (kb, ab)) := by
    rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := bb'; omega
  have sC := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcCloneSome_summary o prog gp fp vp nC pt 16 24 40 bC pC kh ah 1 ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd))))
    pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Stack [] (ptrBytes kb ab)
  have sU := optRcUnwrap_summary o prog gp fp vp nU bU pU kh ah
  have sA := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kb, ab)) pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Stack (ptrBytes kh ah) []
  have sV := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcUnwrapRef_summary o prog gp fp vp nV bV pV kx (ax + 8) pre k r raddr x0 x1 acc cf callers bb ub c out (ptrBytes kh ah ++ ptrBytes kb ab) ax 8 .Stack
  have sE := fun pre k r raddr x0 x1 x2 acc cf callers bb ub c out k1 ax1 => rcPtrEq_summary o prog gp fp vp nE bE pE kh kb ah ab pre k r raddr x0 x1 x2 acc cf callers bb ub c out k1 kx ax1 ax .Stack .Stack [] [] (ptrBytes kh ah) []
  have sD := fun pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcDeref_summary o prog gp fp vp nD pt 16 24 40 bD pD kh ah (cellB 2 1 0 v (some (kn, an)) pd) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
  have sB := refCellBorrow_summary o prog gp fp vp nB pt 16 24 bB pB kh ah 0 ((u64Bytes 2).toList ++ (u64Bytes 1).toList) (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd)) .Heap
  have sF := refDeref_summary o prog gp fp vp nF pt 16 bF pF kh ah 1 ((u64Bytes 2).toList ++ (u64Bytes 1).toList) (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd)) .Heap
  have sR := refDropZ_summary o prog gp fp vp nR bR pR kh ah 0 ((u64Bytes 2).toList ++ (u64Bytes 1).toList) (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd)) .Heap
  have sN := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcCloneSome_summary o prog gp fp vp nC pt 16 24 40 bC pC kn an t dn
    pre k r raddr x0 x1 acc cf callers bb ub c out kh ah .Heap ((u64Bytes 2).toList ++ ((u64Bytes 1).toList ++ i64Bytes 1)) ((i32Bytes v).toList ++ pd)
  have sR2 := refDropZ_summary o prog gp fp vp nR bR pR kh ah 0 ((u64Bytes 1).toList ++ (u64Bytes 1).toList) (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd)) .Heap
  node_simp at sC sU sA sV sE sD sB sF sR sN sR2 dF
  simp only [hab, ite_false] at sE
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_walk_at [OptRcClone.Option_clone] sC entering 2
  minirust_walk_at [OptRcUnwrap.Option_unwrap] sU entering 2
  minirust_walk_at [OptRcAsRef.Option_as_ref] sA entering 2
  minirust_walk_at [OptRcUnwrapRef.Option_unwrap] sV entering 2
  minirust_walk_at [RcPtrEq.Rc_ptr_eq] sE entering 3
  minirust_walk_at [RcDeref.Rc_deref] sD entering 2
  minirust_walk_at [RefCellBorrow.RefCell_borrow] sB entering 2
  minirust_walk_at [RefDeref.Ref_deref] sF entering 2
  minirust_walk_to_block 19 3
  read_cell ((u64Bytes 2).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 1 ++ (lnk (some (kn, an)) ++ ((i32Bytes v).toList ++ pd))))) with hpd
  minirust_walk_at [RefDrop.ptr_drop_in_place] sR entering 2
  minirust_walk_at [RcDeref.Rc_deref] sD entering 2
  minirust_walk_at [RefCellBorrow.RefCell_borrow] sB entering 2
  minirust_walk_at [RefDeref.Ref_deref] sF entering 2
  minirust_walk_at [OptRcClone.Option_clone] sN entering 2
  minirust_walk_at [MiniRust.glueFn] dF entering 2
  minirust_walk_at [RefDrop.ptr_drop_in_place] sR2 entering 2
  minirust_walk_at [Free.translation_free_queue_cell] sL entering 2
  minirust_run 60
  simp only [set_eight (optPtrBytes_length _)] at ⊢
  rw [sets_more hxh hxn hhn _ _ _ _ _ _ hN]
  minirust_return_any


/-! ## The queue as the entry lemma gives it -/

/-- `QueueCell`'s layout in the predicates of `Proof/LayoutRc.lean`. -/
abbrev cfg : RcCfg := ⟨40, 32, 4, 24, none⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 4⟩

theorem encodeInt_i32 {x : Int} (h : I32 x) : encodeInt (P := BasicProvenance) ⟨.Signed, 4⟩ x = .ok (i32Bytes x).toList := by
  have hb : Int.inBounds x Signedness.Signed 4 = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]; simp only [I32] at h
    simp only [show (4 : Nat) ≠ 0 by decide, ite_false, Size.bits, Nat.reduceMul, Int.reducePow,
      Int.reduceDiv, Int.reduceNeg, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have h4 : (x % 4294967296).toNat / 16777216 % 256 = (x % 4294967296).toNat / 16777216 := by omega
  simp only [encodeInt, Endianness.encode, T, x86_64, hb, Bool.not_true, Bool.false_eq_true,
    ite_false, unwrapOr, Size.bits, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    Nat.shiftRight_eq_div_pow]
  simp only [i32Bytes, List.map_cons, List.map_nil, UInt8.ofNat_mod256]
  simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one, pure_bind]
  rfl

theorem encodeInt_i32_inv {x : Int} {bs : Bytes} (h : encodeInt (P := BasicProvenance) ⟨.Signed, 4⟩ x = .ok bs) : I32 x := by
  have key : Int.inBounds x Signedness.Signed 4 = true → I32 x := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [show (4 : Nat) ≠ 0 by decide, ite_false, Size.bits, Nat.reduceMul, Int.reducePow,
      Int.reduceDiv, Int.reduceNeg, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    have := of_decide_eq_true h1; have := of_decide_eq_true h2
    simp only [I32]; omega
  cases hb : Int.inBounds x Signedness.Signed 4
  · simp [encodeInt, Endianness.encode, hb, unwrapOr, specPanic] at h
  · exact key hb

/-- A cell of the chain, its bytes field by field. -/
theorem cell_of_node {A : List Allocation} {k : Nat} {a : Int} {s : RcState} {x : Int} {nx pv : Option (Nat × Int)} {ids : List Nat}
    (h : RcNode cfg intR A k a s x nx pv ids) :
    ids = [] ∧ I32 x ∧ ∃ pd : Bytes, pd.length = 4 ∧ A[k]? = some (cell s.strong s.weak s.flag x nx pd a) ∧ BoxAddr a 40 := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, ⟨rfl, h6⟩, h7, -⟩ := h
  have hx := encodeInt_i32_inv h6
  have h6 := Except.ok.inj (h6.symm.trans (encodeInt_i32 hx))
  have hl : (d.drop 36).length = 4 := by rw [List.length_drop, h2]; rfl
  have e : ∀ n, d.drop n = at8 d n ++ d.drop (n + 8) := fun n => by rw [at8, ← List.drop_drop, List.take_append_drop]
  have e4 : d.drop 32 = (d.drop 32).take 4 ++ d.drop 36 := by
    have := (List.take_append_drop 4 (d.drop 32)).symm
    rwa [List.drop_drop] at this
  have e0 : d = d.drop 0 := rfl
  rw [e, e, e, e, e4] at e0
  generalize d.drop 36 = pd at e0 hl
  refine ⟨rfl, hx, pd, hl, ?_, h1⟩
  rw [h0, e0, h3, h4, h5, show (d.drop 32).take 4 = (i32Bytes x).toList from h6, show at8 d 24 = optPtrBytes nx from h7]
  rfl

/-- The same, only its strong count known. -/
theorem counted_of_node {A : List Allocation} {k : Nat} {a : Int} {s : RcState} {x : Int} {nx pv : Option (Nat × Int)} {ids : List Nat}
    (h : RcNode cfg intR A k a s x nx pv ids) : ∃ dn : Bytes, dn.length = 32 ∧ A[k]? = some (counted s.strong dn a) ∧ BoxAddr a 40 := by
  obtain ⟨-, -, pd, h1, h2, h3⟩ := cell_of_node h
  exact ⟨_, by simp [u64Bytes_size, i64Bytes_length, lnk_length, i32Bytes, h1], h2, h3⟩

/-- The footprint of a chain of cells, and its cells. -/
theorem seg_cells {A : List Allocation} {st : Nat → RcState} : ∀ {pv : Option (Nat × Int)} {ns : List (Nat × Int)} {xs : List Int} {q : Option (Nat × Int)} {ids : List Nat},
    Seg cfg intR A st pv ns xs q ids → ids = ns.map (·.1) ∧ ∀ n ∈ ns, ∃ (s : Nat) (dn : Bytes), dn.length = 32 ∧ A[n.1]? = some (counted s dn n.2) ∧ BoxAddr n.2 40
  | _, [], [], _, _, h => ⟨h, by simp⟩
  | _, [], _ :: _, _, _, h => h.elim
  | _, _ :: _, [], _, _, h => h.elim
  | _, (k, a) :: ns, x :: xs, q, _, ⟨i₀, i₁, rfl, h1, h2⟩ => by
    obtain ⟨rfl, -⟩ := cell_of_node h1
    obtain ⟨rfl, h3⟩ := seg_cells h2
    refine ⟨by simp, fun n hn => ?_⟩
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨_, counted_of_node h1⟩
    · exact h3 n hn

/-- What the proof of `pop_queue` needs of the program: the library's functions it calls and the glue of its cells. -/
structure Env (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Pop.Names) : Prop where
  lib : ∃ pt nC nU nA nV nE nD nB nF nR nL nM nW, Lib prog fp ns pt nC nU nA nV nE nD nB nF nR nL nM ∧
    RcGlue o prog gp fp vp links 40 nM.ptr_drop_in_place ns.ptr_drop_in_place_14 nW
  body : Pop.Body prog ns
  ptrs : Pop.Ptrs fp ns
  f14 : ∃ ls bl st, FnIn prog ns.ptr_drop_in_place_14 (glueFn ls bl st)
  q14 : ∃ p, FnAt fp ns.ptr_drop_in_place_14 p

/-- `Queue`'s layout: the pointers to the first and the last cell. -/
abbrev QueueAt (A : List Allocation) (ns : List (Nat × Int)) (xs : List Int) (ids : List Nat) (bs : Bytes) : Prop :=
  RcHeaderL cfg intR 16 0 (some 8) none [] A ns xs ids bs

theorem queue_bytes {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ids : List Nat} {bs : Bytes} (h : QueueAt A ns xs ids bs) :
    bs = optPtrBytes ns.head? ++ optPtrBytes ns.getLast? := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [← h2, ← h3 8 rfl, at8, at8, List.drop_zero]
  rw [List.take_of_length_le (l := bs.drop 8) (by rw [List.length_drop, h1])]
  exact (List.take_append_drop 8 bs).symm

theorem queueAt_iff {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ids : List Nat} :
    QueueAt A ns xs ids (optPtrBytes ns.head? ++ optPtrBytes ns.getLast?) ↔
      RcChainAt cfg intR A false ns xs (ns.head?.toList.map (·.1) ++ ns.getLast?.toList.map (·.1)) ids := by
  have e : ns.head?.toList.map (·.1) ++ (if (some 8 : Option Nat).isSome then ns.getLast?.toList.map (·.1) else []) ++ nodesAt ns [] =
      ns.head?.toList.map (·.1) ++ ns.getLast?.toList.map (·.1) := by simp [nodesAt]
  constructor
  · rintro ⟨-, -, -, -, h⟩
    rwa [e] at h
  · intro h
    refine ⟨by simp [optPtrBytes_length], ?_, fun o ho => ?_, nofun, by rw [e]; exact h⟩
    · rw [at8, List.drop_zero, List.take_left' (optPtrBytes_length _)]
    · cases ho
      rw [at8, List.drop_left' (optPtrBytes_length _), List.take_of_length_le (by rw [optPtrBytes_length])]

/-- **`pop_queue(q)` on a whole queue** that is not empty. `hA`: its cells have different addresses. -/
theorem pop_queue {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Pop.Names}
    (E : Env o prog gp fp vp ns) {A : List Allocation} {nds : List (Nat × Int)} {x : Int} {xs : List Int} {ids : List Nat} {kx : Nat} {ax : Int} {bs : Bytes}
    (h : QueueAt A nds (x :: xs) ids bs) (hX : A[kx]? = some ⟨bs.toArray, ax, 8, .Stack, true, ()⟩) (bX : LocalAddr ax 8 16)
    (hA : ∀ n ∈ nds, ∀ m ∈ nds, n.2 = m.2 → n.1 = m.1) :
    ∃ post ids' bs', PopsTo o prog gp fp vp ns kx ax x A post ∧ (∀ i, i ≠ kx → i ∉ ids → post[i]? = A[i]?) ∧ ids'.Sublist ids ∧
      post[kx]? = some ⟨bs'.toArray, ax, 8, .Stack, true, ()⟩ ∧ QueueAt post nds.tail xs ids' bs' := by
  obtain ⟨⟨pt, nC, nU, nA, nV, nE, nD, nB, nF, nR, nL, nM, nW, lib, G⟩, hb, hp, ⟨ls, bl, st, f14⟩, q14⟩ := E
  obtain rfl := queue_bytes h
  obtain ⟨s, hnd, hs, hc⟩ := queueAt_iff.mp h
  have hlx := List.lt_length_of_getElem?_some hX
  match nds, hs with
  | [], hs => exact hs.elim
  | (k, a) :: nds', ⟨i₀, i₁, hi, hn, ht⟩ =>
    obtain ⟨rfl, hx, pd, hpd, hK, bK⟩ := cell_of_node hn
    obtain rfl : ids = k :: i₁ := by simpa using hi
    have hlk := List.lt_length_of_getElem?_some hK
    have hk := hc (k, a) List.mem_cons_self
    have hxk : k ≠ kx := fun h => by rw [h, hX] at hK; simp at hK
    match nds', xs, ht with
    | [], [], ht =>
      obtain rfl : i₁ = [] := ht
      have e : s k = ⟨2, 1, 0⟩ := by simpa [linkTargets, prevTargets] using hk
      rw [e] at hK
      refine ⟨_, [], optPtrBytes none ++ optPtrBytes none, pop_one lib hb hp G f14 q14 (by simp only [I32] at hx; omega) hpd hX bX hK bK, fun i h1 h2 => ?_, by simp,
        List.getElem?_set_self (by simpa using hlx), queueAt_iff.mpr ⟨s, by simp, rfl, by simp [Counted]⟩⟩
      rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (fun h => h2 (by simp [h]))]
    | [], _ :: _, ht => exact ht.elim
    | _ :: _, [], ht => exact ht.elim
    | (k2, a2) :: nds', y :: ys, ht =>
      have ht' := ht
      obtain ⟨i₂, i₃, rfl, hn2, -⟩ := ht'
      obtain ⟨dn, hdn, hK2, bK2⟩ := counted_of_node hn2
      have hnd' := hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd'
      obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hnd'
      have hk2 := hc (k2, a2) (by simp)
      obtain ⟨b, hb'⟩ : ∃ b, ((k2, a2) :: nds').getLast? = some b := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have hbm : b ∈ (k2, a2) :: nds' := List.mem_of_getLast? hb'
      have hkb : k ≠ b.1 := fun h => by
        have : k ∈ ((k2, a2) :: nds').map (·.1) := h ▸ List.mem_map_of_mem hbm
        simp only [List.map_cons, List.mem_cons] at this; exact this.elim n1 n2
      have hlast : ((k, a) :: (k2, a2) :: nds').getLast? = some b := by rw [List.getLast?_cons_cons]; exact hb'
      have bB : BoxAddr b.2 40 := by
        obtain ⟨_, _, -, -, h5⟩ := (seg_cells ht).2 b hbm
        exact h5
      rw [hlast] at hX hc hk hk2
      simp only [List.head?_cons] at hX hc hk hk2
      have e : s k = ⟨1, 1, 0⟩ := by
        have := List.count_eq_zero.mpr n2
        rw [hk]; simp [linkTargets, prevTargets, List.count_cons, this, Ne.symm n1, Ne.symm hkb]
      have e2 : (s k2).strong = 1 + [b.1].count k2 := by
        have := List.count_eq_zero.mpr n3
        rw [hk2]; simp [linkTargets, List.count_cons, this, n1]; try omega
      have hc2 : [b.1].count k2 ≤ 1 := List.count_le_length
      rw [e] at hK
      have key := pop_more (o := o) (gp := gp) (vp := vp) (kb := b.1) (ab := b.2) lib hb hp G f14 q14 (by simp only [I32] at hx; omega) hpd hX bX hK bK hK2 bK2 hdn (by omega) (by omega) n1 bB
        (fun h => hkb (hA (k, a) (by simp) b (List.mem_cons_of_mem _ hbm) h))
      have hids : k ∉ k2 :: (i₂ ++ i₃) := by
        rw [(seg_cells ht).1]; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨n1, n2⟩
      have hq : QueueAt ((A.set k (cell 0 0 0 x (some (k2, a2)) pd a false)).set kx (queue (some (k2, a2)) (some b) ax)) ((k2, a2) :: nds') (y :: ys)
          (k2 :: (i₂ ++ i₃)) (optPtrBytes ((k2, a2) :: nds').head? ++ optPtrBytes ((k2, a2) :: nds').getLast?) := by
        refine queueAt_iff.mpr ⟨s, hnd.of_cons, ?_, fun n hn => ?_⟩
        · refine Seg.local_ (Rep.pure_good _) (fun i hi => ?_) (Seg.congr_prev rfl ht)
          have h1 : kx ≠ i := fun h => by
            subst h
            rw [(seg_cells ht).1] at hi
            obtain ⟨n, hn, e⟩ := List.mem_map.mp hi
            obtain ⟨_, _, -, h3, -⟩ := (seg_cells ht).2 n hn
            rw [e, hX] at h3; simp at h3
          rw [List.getElem?_set_ne h1, List.getElem?_set_ne (fun h => hids (by rw [h]; exact hi))]
        · have hnk : k ≠ n.1 := fun h => by
            have : k ∈ ((k2, a2) :: nds').map (·.1) := h ▸ List.mem_map_of_mem hn
            simp only [List.map_cons, List.mem_cons] at this; exact this.elim n1 n2
          rw [hb', hc n (List.mem_cons_of_mem _ hn)]
          simp [linkTargets, prevTargets, List.count_cons, hnk]
          try omega
      rw [hb'] at hq
      refine ⟨_, _, _, key, fun i h1 h2 => ?_, List.sublist_cons_self _ _, List.getElem?_set_self (by simpa using hlx), hq⟩
      rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (fun h => h2 (by rw [← h]; exact List.mem_cons_self))]
end MiniRust.VGTest.SV0034

namespace MiniRust.VGTest.SV0034.Enc
open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
open Problems.SV0034 Problems.SV0034.rust
set_option maxRecDepth 100000
minirust_types tt from "types.json"

abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::QueueCell>>>"
/-- `QueueCell { next, first: i32 }`, as rustc lays it out. -/
abbrev K : NodeCfg := ⟨16, 8, .Int ⟨.Signed, 4⟩, [], [(0, false)], rcLty⟩
theorem hK : RcNodeTy K 0 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::QueueCell" K "first" "next" none := rc_chain_ty
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev D : String := "translation::Queue"
/-- `Queue { front, back }`. -/
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "front" (some "back") none fs := hdr_ty
abbrev dTy : MTy := holdTy 16 fs (hdrCont none 0)

abbrev listR : Rep (List Int) := Rep.rcHeader (K.rc 0 none) intR 16 0 (some 8) none
abbrev listV (xs : List Int) : VG.Val := .seq (xs.map .int)
abbrev listPl (xs : List Int) : Pl := chainPl K false (payIts K (EE.of .int intR intPl xs)) fun N =>
  .tuple (fs.map fun x => (hdrCont none (EE.of VG.Val.int intR intPl xs).length x.2).pv N)
abbrev listCh (xs : List Int) (N : Nat) : List (List Nat) := [List.range' N (EE.of VG.Val.int intR intPl xs).length]

theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) : EncsC tt 0 none Problems.SV0034.rust.queue D dTy (fun A => listR A xs) (listV xs) (listPl xs) (listCh xs) :=
  encsC_header_of (n := 0) (sz := 16) (ho := 0) (lto := some 8) (lo := none) (obj := false) hK node hdr (by decide) rfl rfl (by decide) (by simp) (by decide) fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) : DecsN tt 2 none Problems.SV0034.rust.queue D dTy (fun A => listR A xs) (listV xs) :=
  decsN_header_of (n := 1) (sz := 16) (ho := 0) (lto := some 8) (lo := none) (obj := false) hK rfl node hdr (by decide) rfl (by decide +kernel) fun i _ => (decs_int .i32 i (by decide +kernel)).toN

theorem sizeAlign_d : sizeAlign dTy = .ok (dTy.sizeN, 8) := rfl

/-- `Queue`, as `&mut q` points to it. -/
abbrev ptQ : PointeeInfo := { layout := .Sized 16 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
abbrev tyQ : MiniRust.Ty := .Ptr (.Ref .Mutable ptQ)
abbrev lts : List (LocalName × MiniRust.Ty) := [(⟨1⟩, tyQ)]
theorem safeQ : SafePtr (.Ref .Mutable ptQ) 16 8 := MiniRust.Entry.safePtr_ref rfl rfl

/-- The argument, `&mut q`. -/
def args (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) : List SliceSpec :=
  [.obj (rcRefArg tt 2 Problems.SV0034.rust.queue D dTy (listV xs) (listPl xs) (counted_ref safeQ sizeAlign_d (by decide) (encs xs h).good) (listCh xs))]

/-- The translation `prog` as the Rust adapter runs it. -/
def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- What a call of the entry function leaves: it returns `x`, and the argument's cell holds the queue `ys`. -/
def Post (x : Int) (ys : List Int) (ps : List (ThinPointer BasicProvenance)) (v : MiniRust.Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  v = .Int x ∧ ∃ (A : List Allocation) (a : Int) (k : Nat) (bs : Bytes) (ids : List Nat),
    (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
    ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ listR A ys ids bs ∧ ∀ a ∈ junk, a.live = false

theorem setup {prog : MiniRust.Program} {fe : MiniRust.Function} (hF : EntryFacts prog tt.entry fe (.Int ⟨.Signed, 4⟩) lts) (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) :
    SharedSetup (impl prog) xs (args xs h) fe (.Int ⟨.Signed, 4⟩) lts { ty := .Int ⟨.Signed, 4⟩ } := by
  refine EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (rcArg_localOk (sizeAlign_thin safeQ)) .nil, ?_, ?_, rfl, rfl, rfl⟩
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact rcRefArg_matches (mu := true) rfl rfl rfl rfl rfl rfl rfl (m := 0) (by decide) (by decide) (encs xs h)
    | k + 1 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact rcArg_fits
  · exact (Nat.zero_le _ : 0 ≤ _)

/-- **`Impl.Total` from a summary of `pop_queue`.** -/
theorem total {prog : MiniRust.Program} {fe : MiniRust.Function} (hF : EntryFacts prog tt.entry fe (.Int ⟨.Signed, 4⟩) lts)
    (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) (ok : VG.Val → List VG.Val → Prop) {x : Int} {ys : List Int}
    (hsum : EntrySummaryH prog fe (.Int ⟨.Signed, 4⟩) lts (sliceImage (args xs h)) (Post x ys)) (hok : ok (.int x) [listV ys]) :
    (impl prog).Total xs ok := by
  refine total_of_summary_int_slices (impl prog) xs ok (setup hF xs h) (by show ("i32" : String).startsWith "&" = false; decide +kernel) .i32 rfl (by decide) (hsum.mono ?_)
  rintro ps v cells n junk ⟨rfl, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj⟩
  refine ⟨x, fun _ => listV ys, rfl, Abstract.toVal_hasTy (α := Int) x, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, hok⟩
  · exact rcRefArg_final (n := 2) (al := 8) (decs ys) sizeAlign_d
      (Left.of_rep hA hp hc ha hnd hids (.of_good (MiniRust.Rep.rcHeader_good (MiniRust.Rep.pure_good _) _ _ _ _) ys) hrep)
  · intro q hq
    cases hq
    exact Abstract.toVal_hasTy (α := List Int) ys
  · intro j a h
    exact .inl (hj a (List.mem_of_getElem? h))

theorem encode_ref {m : Mutability} {pt : PointeeInfo} {n : Nat} {al : Align} (hlay : pt.layout = .Sized n al) {k : Nat} {a : Int} (h0 : 0 ≤ a)
    (h1 : a < 18446744073709551616) :
    (Ty.Ptr (.Ref m pt)).encode (P := BasicProvenance) (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩) = .ok (ptrBytes k a) := by
  have e : (PtrType.Ref m pt).meta_kind = .None := by obtain ⟨_, _, _, _, _⟩ := pt; cases hlay; rfl
  simp [Ty.encode, encodePtr, PtrType.as_wide_pair, e, encode_ptr_bytes h0 h1]

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : MiniRust.Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

/-- Two placed cells of `m` bytes that start at the same address are one. -/
theorem same_of_placed {ss : List CellSpec} {n : Nat} {addrs : List Int} {A : List Allocation} (h : CellsPlaced ss n addrs A) (hl : A.length = n + addrs.length)
    {m : Nat} (hm : 0 < m) {i j : Nat} {di dj : Bytes} {a : Int} {al : Align} {ki kj : AllocationKind} (hi : n ≤ i) (hj : n ≤ j) (li : di.length = m) (lj : dj.length = m)
    (hAi : A[i]? = some ⟨di.toArray, a, al, ki, true, ()⟩) (hAj : A[j]? = some ⟨dj.toArray, a, al, kj, true, ()⟩) : i = j := by
  have key : ∀ (i : Nat) (d : Bytes) (kd : AllocationKind), n ≤ i → d.length = m → A[i]? = some ⟨d.toArray, a, al, kd, true, ()⟩ →
      ∃ s, ss[i - n]? = some s ∧ addrs[i - n]? = some a ∧ cellSize s.cell.1 = m := by
    intro i d kd hn hd hA
    have hi' := (List.getElem?_eq_some_iff.mp hA).1
    have hlt : i - n < addrs.length := by omega
    have hls : i - n < ss.length := by rw [← h.addrsOk.len]; exact hlt
    have g1 := List.getElem?_eq_getElem hlt
    have g2 := List.getElem?_eq_getElem hls
    have g := h.cells _ _ _ g2 g1
    rw [show n + (i - n) = i by omega, hA] at g
    simp only [Option.some.injEq, Allocation.mk.injEq] at g
    obtain ⟨e1, e2, -⟩ := g
    refine ⟨_, g2, by rw [g1, e2], ?_⟩
    obtain ⟨bs, w1, w2⟩ := CellSpec.encodeOk n h.addrsOk _ (h.ok _ (List.getElem_mem hls)) (h.kids _ (List.getElem_mem hls))
    have hd' := congrArg Array.size e1
    simp only [encBytes, w1, List.size_toArray] at hd'
    exact w2.symm.trans (hd'.symm.trans hd)
  obtain ⟨s, hs, ha, z1⟩ := key i di ki hi li hAi
  obtain ⟨t, ht, hb, w1⟩ := key j dj kj hj lj hAj
  rcases Nat.lt_trichotomy (i - n) (j - n) with hlt | he | hgt
  · have := (h.addrsOk.apart _ _ _ _ _ _ hlt hs ht ha hb).1
    rw [z1, w1] at this; omega
  · omega
  · have := (h.addrsOk.apart _ _ _ _ _ _ hgt ht hs hb ha).1
    rw [z1, w1] at this; omega

/-- **The entry function on the argument's image**, for a queue `x :: xs`: it returns `x`, the argument's cell then holds `xs`. -/
theorem pop_entry {prog : MiniRust.Program} {ns : Pop.Names} (hE : ∀ o gp fp vp, (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → Env o prog gp fp vp ns)
    (hF : EntryFacts prog tt.entry (Pop.translation_pop_queue ns) (.Int ⟨.Signed, 4⟩) lts) (x : Int) (xs : List Int) (h : ∀ i ∈ x :: xs, IntTy.i32.Fits i) :
    EntrySummaryH prog (Pop.translation_pop_queue ns) (.Int ⟨.Signed, 4⟩) lts (sliceImage (args (x :: xs) h)) (Post x xs) := by
  have hS := setup hF (x :: xs) h
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 lxs nb ub A hfn _ hcells hA hAl hret h0 hxs
  have E := hE o gp fp vp hfn
  obtain ⟨x1, rfl, f1⟩ : ∃ x1, lxs = [x1] ∧ Init.AddrFit 8 8 x1 := by
    rcases hxs with _ | ⟨h1, h⟩
    cases h
    exact ⟨_, rfl, h1⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) prog gp fp vp cf (Pop.translation_pop_queue ns) pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (args (x :: xs) h)).cells.length := hcells.length_eq.symm
  obtain ⟨ax, bs, ids, g1, g2, g3, g4, -, g6, ⟨nds, hq⟩, g8⟩ := rcRef_placedIn (R := fun _ _ _ A => listR A (x :: xs)) (encs (x :: xs) h).good.placed sizeAlign_d hP (j := 0) rfl
  rw [show specN (args (x :: xs) h) 0 = 0 from rfl, Nat.add_zero] at g1 g6 g8
  rw [show argIdx (args (x :: xs) h) 0 = 0 from rfl] at g1
  have hkl := (List.getElem?_eq_some_iff.mp g6).1
  have h0l : 0 < addrs.length := by omega
  have hargs : (sliceImage (args (x :: xs) h)).args (cellPtrs pre.length addrs) = [.Ptr ⟨⟨ax, some (⟨pre.length⟩, ())⟩, none⟩] := by
    have hl : ((sliceImage (args (x :: xs) h)).args (cellPtrs pre.length addrs)).length = 1 := rfl
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hl
    rw [hv] at g1 ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq] at g1
    rw [g1]
  have hps : addrs[0]? = some ax := by
    have := hargs
    change [(PV.ptr 0 0).toValue (cellPtrs pre.length addrs) _ _] = _ at this
    simp only [PV.toValue, thinAt_zero, cellPtrs_getD pre.length addrs 0 _ (List.getElem?_eq_getElem h0l), List.cons.injEq, and_true, Value.Ptr.injEq, Pointer.mk.injEq, ThinPointer.mk.injEq] at this
    rw [List.getElem?_eq_getElem h0l, this.1]
  rw [hargs]
  have hq' : QueueAt A nds (x :: xs) ids bs := hq
  obtain ⟨s, hnd, hs, hc⟩ := hq'.2.2.2.2
  obtain ⟨hids, hcl⟩ := seg_cells hs
  have hge : ∀ n ∈ nds, pre.length + 1 ≤ n.1 ∧ n.1 < A.length := fun n hn => by
    have h1 : n.1 ∈ ids := by rw [hids]; exact List.mem_map_of_mem hn
    obtain ⟨_, _, -, h2, -⟩ := hcl n hn
    exact ⟨(g8.2 _ h1).1, (List.getElem?_eq_some_iff.mp h2).1⟩
  have hdis : ∀ n ∈ nds, ∀ m ∈ nds, n.2 = m.2 → n.1 = m.1 := fun n hn m hm e => by
    obtain ⟨_, dn, l1, h1, -⟩ := hcl n hn
    obtain ⟨_, dm, l2, h2, -⟩ := hcl m hm
    have b1 := hge n hn; have b2 := hge m hm
    rw [← e] at h2
    exact same_of_placed hP (by omega) (m := 40) (by omega) (by omega) (by omega) (by simp [u64Bytes_size, l1]) (by simp [u64Bytes_size, l2]) h1 h2
  obtain ⟨post, ids', bs', ⟨hpl, hrun⟩, hpo, hsub, hX', hq2⟩ := pop_queue E hq' g6 ⟨g3, g2, by rw [show ((16 : Nat) : Int) = (dTy.sizeN : Int) from rfl]; exact g4⟩ hdis
  have c1 : cellSize (.Int ⟨.Signed, 4⟩) = 4 := rfl
  have c2 : cellAlign (.Int ⟨.Signed, 4⟩) = 4 := rfl
  rw [c1, c2] at hret h0
  have r0 : LocalAddr raddr 4 4 := by simpa [LocalAddr] using AddrFit.bounds hret
  have r1 : LocalAddr x0 4 4 := by simpa [LocalAddr] using AddrFit.bounds h0
  have hrun := hrun [⟨Array.replicate 4 .Uninit, raddr, 4, .Stack, true, ()⟩] (A.length + 1) A.length raddr x0 x1 acc cf callers nb ub c out (by simp)
    (by simp [RetSlot]) (Nat.le_refl _) r0 r1 (by simpa [LocalAddr] using AddrFit.bounds f1)
  have hm : argLocals lts [x1] [.Ptr ⟨⟨ax, some (⟨pre.length⟩, ())⟩, none⟩] = [⟨(ptrBytes pre.length ax).toArray, x1, 8, .Stack, true, ()⟩] := by
    have e1 : tyQ.encode (P := BasicProvenance) (.Ptr ⟨⟨ax, some (⟨pre.length⟩, ())⟩, none⟩) = .ok (ptrBytes pre.length ax) := encode_ref rfl (Int.le_of_lt g2) (by omega)
    simp only [argLocals, encBytes, e1]; rfl
  rw [hm]
  refine Reaches.mono hrun ?_ (fun _ _ h => h)
  rintro m ⟨junk, acc', c', hj, rfl⟩
  have hxi : pre.length ∉ ids := fun h => by have := (g8.2 _ h).1; omega
  have hIn : (After.mk (cellPtrs pre.length addrs) (post.drop pre.length) (A.length + 1) junk).In (post ++ [⟨(i32Bytes x), raddr, 4, .Stack, true, ()⟩] ++ junk) := by
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.append_assoc]; exact getElem?_append_of_some hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  refine ⟨.Int x, (i32Bytes x).toList, post, junk, acc', out, c', hpl, fun i hi => hpo i (by omega) fun h => ?_, ⟨rfl, _, ax, pre.length, bs', ids', hIn, ?_, g3, ?_, ?_, ?_, ?_, fun a ha => (hj a ha).1⟩, ?_, ?_⟩
  · have := (g8.2 _ h).1; omega
  · rw [cellPtrs_getElem? _ _ _ _ hps]; rfl
  · rw [List.getElem?_drop, Nat.add_zero]; exact hX'
  · exact hsub.nodup g8.1
  · intro i hi
    have hi' := hsub.subset hi
    have h1 := (g8.2 _ hi').1
    have h2 : i < A.length := by
      rw [hids] at hi'; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi'; exact (hge n hn).2
    exact .inl ⟨i - pre.length, addrs[i - pre.length]'(by omega), by simp only [List.length_drop]; omega, by
      simp only; rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]⟩
  · refine (Rep.rcHeader_good (Rep.pure_good _) _ _ _ _).local_ post _ _ _ _ (fun i hi => ?_) ⟨_, hq2⟩
    have hi' := hsub.subset hi
    rw [hids] at hi'; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi'
    have := (hge n hn).2
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
  · have hx := h x List.mem_cons_self
    have hx : I32 x := by simpa only [IntTy.Fits, IntTy.range] using hx
    simp only [MiniRust.Ty.encode]
    exact encodeInt_i32 hx
  · have e : ∀ v : Allocation, (post ++ [(⟨Array.replicate 4 .Uninit, raddr, 4, .Stack, true, ()⟩ : Allocation)]).set A.length v = post ++ [v] := fun v => by
      rw [← hpl, List.set_append_right _ _ (Nat.le_refl _)]; simp
    rw [e, List.append_assoc]; rfl


/-! ## The specification half -/

theorem admits_param {P : VG.Problem} (i : VG.Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : VG.Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (true, b))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { shapes := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_left _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

/-- `Impl.Admits` gives the values their Rust range. -/
theorem fits_queue (prog : MiniRust.Program) {xs : List Int} (hx : (impl prog).Admits xs) : ∀ i ∈ xs, IntTy.i32.Fits i := by
  have : Layout.admits { shapes := false } none Problems.SV0034.rust.queue (listV xs) = true :=
    admits_param (impl prog) xs hx (k := 0) (b := false) rfl rfl rfl rfl
  clear hx
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [Problems.SV0034.rust.queue, Layout.chainOf, listV, List.map_cons, Layout.admits, Layout.admitsAll, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this ih
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact this.1
    · exact ih this.2 i hi

/-- The specification half, for any program with the bodies and the entry facts. -/
theorem correct_of (prog : MiniRust.Program) (ns : Pop.Names) (hE : ∀ o gp fp vp, (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → Env o prog gp fp vp ns)
    (hF : EntryFacts prog tt.entry (Pop.translation_pop_queue ns) (.Int ⟨.Signed, 4⟩) lts) : (impl prog).Correct := by
  intro xs hpre hadm
  match xs, hpre with
  | x :: xs, _ =>
    have h := fits_queue prog hadm
    refine total hF (x :: xs) h _ (pop_entry hE hF x xs h) ⟨x, xs, rfl, problem.args.ofVals_toVals xs, ?_, rfl, rfl⟩
    intro k p hk hm _ _
    match k with
    | 0 => cases hk; cases hm
    | k + 1 => simp [problem] at hk
end MiniRust.VGTest.SV0034.Enc

namespace MiniRust.VGTest.SV0034
open MiniRust MiniRust.Library MiniRust.Entry
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## The translation -/

minirust_program program from "program.json"
minirust_generic_library_in program from "program.json" fn 3 is Pop
minirust_generic_library_in program from "program.json" fn 13 is Free
minirust_generic_library_in program from "program.json" fn 4 is OptRcClone
minirust_generic_library_in program from "program.json" fn 5 is OptRcUnwrap
minirust_generic_library_in program from "program.json" fn 6 is OptRcAsRef
minirust_generic_library_in program from "program.json" fn 7 is OptRcUnwrapRef
minirust_generic_library_in program from "program.json" fn 8 is RcPtrEq
minirust_generic_library_in program from "program.json" fn 9 is RcDeref
minirust_generic_library_in program from "program.json" fn 10 is RefCellBorrow
minirust_generic_library_in program from "program.json" fn 11 is RefDeref
minirust_generic_library_in program from "program.json" fn 12 is RefDrop
minirust_generic_library_in program from "program.json" fn 14 is DropOptRc
minirust_generic_library_in program from "program.json" fn 15 is DropRc
minirust_generic_library_in program from "program.json" fn 25 is RcMemDrop
minirust_generic_library_in program from "program.json" fn 77 is DropFields1

/-- **What the proof needs holds in the translation**: the library's bundles, matched by the kernel above. -/
theorem env (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) : Env o program gp fp vp program.Pop_names := by
  have bO := program.DropOptRc_body
  have pO := DropOptRc.ptrs_of_fns bO hfn
  have hS : RcSizes 16 24 40 := by constructor <;> decide
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, program.Pop_names.ptr_drop_in_place_14,
      { bC := program.OptRcClone_body, pC := OptRcClone.ptrs_of_fns program.OptRcClone_body hfn, eC := rfl
        bU := program.OptRcUnwrap_body, pU := OptRcUnwrap.ptrs_of_fns program.OptRcUnwrap_body hfn, eU := rfl
        bA := program.OptRcAsRef_body, pA := OptRcAsRef.ptrs_of_fns program.OptRcAsRef_body hfn, eA := rfl
        bV := program.OptRcUnwrapRef_body, pV := OptRcUnwrapRef.ptrs_of_fns program.OptRcUnwrapRef_body hfn, eV := rfl
        bE := program.RcPtrEq_body, pE := RcPtrEq.ptrs_of_fns program.RcPtrEq_body hfn, eE := rfl
        bD := program.RcDeref_body, pD := RcDeref.ptrs_of_fns program.RcDeref_body hfn, eD := rfl
        bB := program.RefCellBorrow_body, pB := RefCellBorrow.ptrs_of_fns program.RefCellBorrow_body hfn, eB := rfl
        bF := program.RefDeref_body, pF := RefDeref.ptrs_of_fns program.RefDeref_body hfn, eF := rfl
        bR := program.RefDrop_body, pR := RefDrop.ptrs_of_fns program.RefDrop_body hfn, eR := rfl
        bL := program.Free_body, pL := Free.ptrs_of_fns program.Free_body hfn, eL := rfl
        bM := program.RcMemDrop_body, pM := RcMemDrop.ptrs_of_fns program.RcMemDrop_body hfn, eM := rfl }, ?_⟩,
    program.Pop_body, Pop.ptrs_of_fns program.Pop_body hfn, ⟨_, _, _, bO.ptr_drop_in_place⟩, pO.ptr_drop_in_place⟩
  refine rcGlue (fo := links) (nr := program.DropRc_names) program.DropRc_body (DropRc.ptrs_of_fns program.DropRc_body hfn) bO pO rfl hS (by decide) ?_ (fun h => absurd h (by decide))
  intro kn an pre post han h
  exact valueGlue1 (ns := program.DropFields1_names) program.DropFields1_body (DropFields1.ptrs_of_fns program.DropFields1_body hfn) ⟨by decide, by decide, ⟨_, rfl⟩⟩ hS (by decide) rfl kn an pre post han h

/-- The program's facts the entry lemma needs (computations). -/
theorem facts : EntryFacts program Enc.tt.entry (Pop.translation_pop_queue program.Pop_names) (.Int ⟨.Signed, 4⟩) Enc.lts := by
  refine ⟨by rfl, by decide, by decide, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [check_abi_compatibility]

/-- **SV-0034**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : (Enc.impl program).Correct := Enc.correct_of program _ env facts

end MiniRust.VGTest.SV0034
#print axioms MiniRust.VGTest.SV0034.correct
