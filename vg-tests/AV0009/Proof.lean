import Problems.AV0009.Problem
import Problems.AV0009.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Library.OptionDeref
import MiniRustLean.Library.RcWeakCounts
import MiniRustLean.Proof.LayoutBoxTree
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Recursive
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Frontend.Elab

/-! AV-0009's `Impl.Correct` for `rust/search.rs` (plan A8, a test of the proof tools, as
`vg-tests/CL0159/Proof.lean`, which says how to check it): `search` on a binary search tree of any
shape, borrowed as `Option<&Node>`. `search_summary` is by induction on the tree in memory
(`TreeAt`), with the library's summary of `Option::<Box<Node>>::as_deref` at the two calls;
`tree_placed` gives the tree on the entry machine, and `search_iff` is the specification half. -/

namespace MiniRust.VGTest.AV0009
open MiniRust MiniRust.Entry MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Search from "program.json" fn 3 uses OptBoxAsDeref

/-- `search`'s algorithm on the abstract tree. -/
def search : BinTree → Int → Bool
  | .empty, _ => false
  | .node v l r, x => if x = v then true else if x < v then search l x else search r x

/-- The byte of a `bool`. -/
def boolByte (b : Bool) : AbstractByte BasicProvenance := .Init (if b then 1 else 0) none

/-- A tree's pointer is null or points to a node. -/
theorem boxTarget_of_treeAt {A : List Allocation} : ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
    TreeAt A p t ids → BoxTarget 24 A p
  | none, _, _, _ => trivial
  | some (k, a), .node v l r, _, ⟨pl, pr, _, _, _, hn, ha, _, _, _⟩ => ⟨ha, _, _, treeBytes_length v pl pr, hn⟩
  | some _, .empty, _, h => h.elim

macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| exact BoxTarget.append _ (by assumption))

/-- The recursive call on one child: `as_deref` of the child's field (summary `s`), the call of `search`
(induction hypothesis `ih`) on the pointer `p` it returns (`hB`: null or to a node), and the return of its result `e`. -/
macro "search_child " d:ident ", " f:ident ", " s:term ", " hT:ident ", " hB:ident ", " ih:term ", " p:ident ", " e:term : tactic => `(tactic| (
  minirust_call_at [$d] $s entering 2
  rcases $p:ident with _ | ⟨kc, ac⟩
  · clear $hB
    simp only [optPtrBytes, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_steps_to_rec [$f]
    minirust_call' ($ih _ _ _ (TreeAt.append _ $hT)) entering 3
    simp only [soloMachine] at ⊢
    rcases $e:term with _ | _ <;> (
      simp only [boolByte, ite_true, ite_false, Bool.false_eq_true] at ⊢
      minirust_run 24 then minirust_return_any)
  · obtain ⟨hb, d, kd, hd, hk⟩ := $hB
    minirust_facts
    simp only [optPtrBytes, ptrBytes] at ⊢
    minirust_steps_to_rec [$f]
    minirust_call' ($ih _ _ _ (TreeAt.append _ $hT)) entering 3
    simp only [soloMachine] at ⊢
    rcases $e:term with _ | _ <;> (
      simp only [boolByte, ite_true, ite_false, Bool.false_eq_true] at ⊢
      minirust_run 24 then minirust_return_any)))

/-- **Summary of `search`**: called with a pointer `pt` to any tree `t` in memory and any `i64` value
`x`, it returns `search t x`; the caller's allocations are unchanged but for the return place. -/
theorem search_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Search.Names) (hb : Search.Body prog ns) (hp : Search.Ptrs fp ns) (x : Int) (hx : I64 x) :
    ∀ (t : BinTree) (pt : Option (Nat × Int)) (ids : List Nat) (pre : List Allocation), TreeAt pre pt t ids →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[boolByte (search t x)] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(optPtrBytes pt).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes x).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (Search.translation_search ns) 15 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  intro t
  induction t with
  | empty =>
    intro pt ids pre hT k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    rcases pt with _ | ⟨kt, at_⟩
    · minirust_facts
      simp only [soloMachine, callFrame2, optPtrBytes, i64Bytes, i64LE, search, boolByte,
        List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
      minirust_run 24 then minirust_return_any
    · exact hT.elim
  | node v l r' ihl ihr =>
    intro pt ids pre hT k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    rcases pt with _ | ⟨kt, at_⟩
    · exact hT.elim
    obtain ⟨pl, pr, il, ir, hids, hN, hbox, hv, hTl, hTr⟩ := hT
    obtain ⟨hv0, hv1⟩ := I64.bounds hv
    have hrk : kt ≠ r := by rintro rfl; rw [hN] at hR; simp at hR
    have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optBoxAsDeref_summary o prog gp fp vp ns.OptBoxAsDeref _ _ h_OptBoxAsDeref p_OptBoxAsDeref rfl (by decide) pl
        pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v) (optPtrBytes pr)
    have sR := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optBoxAsDeref_summary o prog gp fp vp ns.OptBoxAsDeref _ _ h_OptBoxAsDeref p_OptBoxAsDeref rfl (by decide) pr
        pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pl) []
    have tL := boxTarget_of_treeAt hTl
    have tR := boxTarget_of_treeAt hTr
    simp only [treeBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.append_nil, List.length_append, optPtrBytes_length,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat, List.cons_append, List.nil_append] at hN sL sR
    minirust_facts
    simp only [soloMachine, callFrame2, optPtrBytes_some, ptrBytes, i64Bytes, i64LE,
      List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    by_cases hxv : x = v
    · have : search (.node v l r') x = true := by simp [search, hxv]
      rw [this]
      simp only [boolByte, ite_true]
      minirust_run 24 then minirust_return_any
    by_cases hlt : x < v
    · have : search (.node v l r') x = search l x := by simp [search, hxv, hlt]
      rw [this]
      search_child OptBoxAsDeref.Option_as_deref, Search.translation_search, sL, hTl, tL, ihl, pl, search l x
    · have : search (.node v l r') x = search r' x := by simp [search, hxv, hlt]
      rw [this]
      search_child OptBoxAsDeref.Option_as_deref, Search.translation_search, sR, hTr, tR, ihr, pr, search r' x


/-! ## The entry function on the adapter's image -/

end MiniRust.VGTest.AV0009

namespace MiniRust.VGTest.AV0009
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.AV0009 Problems.AV0009.rust

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 4 is OptBoxAsDeref
minirust_generic_library_in program from "program.json" fn 3 is Search

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩

/-- `Option<Box<Node>>`, the type of a child. -/
abbrev optTy : String := "std::option::Option<std::boxed::Box<translation::Node>>"
/-- `Node`'s layout: `val` at 0, `left` and `right` at 8 and 16. -/
abbrev spec : NodeSpec := [(0, some ⟨.Signed, 8⟩), (8, none), (16, none)]
abbrev fields : List (String × VG.Rust.Layout) := [("val", .int .i64), ("left", .self), ("right", .self)]

def table : OptBoxTable types optTy spec 24 :=
  { bt := _, node := _, nn := _, names := ["val", "left", "right"], tys := ["i64", optTy, optTy],
    ti := _, bi := _, ni := _,
    hti := rfl, htd := rfl, htv := rfl, hbi := rfl, hbp := rfl, hni := rfl, hnt := rfl, hnv := rfl,
    hl1 := rfl, hl2 := rfl, hamp := by decide +kernel, htys := by decide +kernel, hchild := rfl }

theorem tableFields : OptBoxFields table fields :=
  { nodup := by decide, nonempty := by decide, cover := by decide, arg0 := rfl,
    kinds := ⟨[none, some 0, some 1], by decide +kernel, by decide⟩ }

/-- The specification's tree as the tree in memory. -/
def toBin : BinarySearchTree → BinTree
  | .Empty => .empty
  | .Node v l r => .node v (toBin l) (toBin r)

/-- A node's integers: its value. -/
abbrev pv (v : Int) : List Int := [v]

/-- The tree argument, passed as `Option<&Node>`. -/
abbrev tArg (t : BinarySearchTree) : ArgSpec := treeArg fields table.names spec 24 (omap pv (toBin t).toOTree) true

/-- Every value of the tree is an `i64`. -/
def I64s : BinarySearchTree → Prop
  | .Empty => True
  | .Node v l r => MiniRust.I64 v ∧ I64s l ∧ I64s r

theorem val_eq : ∀ t : BinarySearchTree,
    VG.Abstract.toVal t = treeVal fields table.names (slots spec) id (omap pv (toBin t).toOTree)
  | .Empty => rfl
  | .Node v l r => by
    have hl := val_eq l
    have hr := val_eq r
    show VG.Val.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r] = _
    rw [hl, hr]; rfl

theorem fits_tree : ∀ t : BinarySearchTree, I64s t → TreeFits spec (omap pv (toBin t).toOTree)
  | .Empty, _ => trivial
  | .Node v l r, ⟨hv, hl, hr⟩ =>
    ⟨⟨by decide, (I64_iff_can_represent v).mp hv, trivial⟩, fits_tree l hl, fits_tree r hr, trivial⟩

/-- `Impl.Admits` for one parameter: its integers are in range. -/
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

theorem admits_int {o : Option Layout} {w : IntTy} {v : Int} (h : Layout.admits { shapes := false } o (.int w) (.int v) = true) : w.Fits v := by
  simp only [Layout.admits] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem i64_of_fits {v : Int} (h : IntTy.i64.Fits v) : MiniRust.I64 v := by
  simp only [IntTy.Fits, IntTy.range] at h; rw [I64_iff]; omega

theorem i64s_self : ∀ t : BinarySearchTree,
    Layout.admits { shapes := false } (some tree) .self (VG.Abstract.toVal t) = true → I64s t
  | .Empty, _ => trivial
  | .Node v l r, h => by
    have h : Layout.admits { shapes := false } (some tree) .self (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) = true := h
    have e : Layout.admits { shapes := false } (some tree) .self (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) =
      Layout.admitsList { shapes := false } (some tree) [.int .i64, .self, .self] [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r] := by
      simp only [tree, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]
    rw [e] at h
    simp only [Layout.admitsList, Bool.and_true, Bool.and_eq_true] at h
    refine ⟨?_, i64s_self l h.2.1, i64s_self r h.2.2⟩
    exact i64_of_fits (admits_int h.1)

theorem i64s_of_admits (t : BinarySearchTree)
    (h : Layout.admits { shapes := false } none tree (VG.Abstract.toVal t) = true) : I64s t := by
  cases t with
  | Empty => trivial
  | Node v l r =>
    have h : Layout.admits { shapes := false } none tree (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) = true := h
    have e : Layout.admits { shapes := false } none tree (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) =
      Layout.admitsList { shapes := false } (some tree) [.int .i64, .self, .self] [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r] := by
      simp only [tree, Layout.admits, List.map_cons, List.map_nil]
    rw [e] at h
    simp only [Layout.admitsList, Bool.and_true, Bool.and_eq_true] at h
    refine ⟨?_, i64s_self l h.2.1, i64s_self r h.2.2⟩
    exact i64_of_fits (admits_int h.1)

/-- The `Admits` of the binding: every integer is an `i64`. -/
theorem admits_i64 {t : BinarySearchTree} {x : Int} (hx : impl.Admits (t, x)) : I64s t ∧ MiniRust.I64 x := by
  have h1 := fits_of_admits impl (t, x) hx (k := 1) rfl rfl rfl rfl
  simp only [IntTy.Fits, IntTy.range] at h1
  exact ⟨i64s_of_admits t (admits_param impl (t, x) hx (k := 0) rfl rfl rfl rfl), by rw [I64_iff]; omega⟩

/-- `Node`, as a `&Node` points to it. -/
abbrev ptN : PointeeInfo := { layout := .Sized 24 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
abbrev tyT : Ty := optPtrTy (.Ref .Immutable ptN)
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, tyT), (⟨2⟩, .Int ⟨.Signed, 8⟩)]

theorem facts : EntryFacts program impl.prog.types.entry (Search.translation_search program.Search_names) .Bool lts := by
  refine ⟨by rfl, by decide, by decide, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide +kernel

/-- The arguments as the adapter places them. -/
abbrev es (t : BinarySearchTree) (x : Int) : List SliceSpec := [.obj (tArg t), .scalar (.int x)]

theorem setup (t : BinarySearchTree) (x : Int) (ht : I64s t) (hx : MiniRust.I64 x) :
    EntrySetup impl (t, x) (es t x) (Search.translation_search program.Search_names) .Bool lts { ty := .Bool } where
  facts := facts
  args_len := rfl
  tys_len := rfl
  es_len := rfl
  args_match := by
    intro k p v e s hp hv he hs
    match k with
    | 0 =>
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      show ArgSpec.Matches _ _ _ (VG.Abstract.toVal t) _
      rw [val_eq t]
      exact refTreeArg_matches (argTy := "std::option::Option<&translation::Node>") (rt := "&translation::Node") tableFields rfl rfl rfl rfl rfl rfl rfl rfl (fits_tree t ht)
    | 1 =>
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [impl, binding] at hp
  locals := .cons (refTreeArg_localOk (safePtr_ref rfl rfl) (by decide) (by decide))
    (.cons (Or.inl ⟨_, x, rfl, rfl, IntTy.fits_mr .i64 x (by simp only [IntTy.Fits, IntTy.range]; rw [I64_iff] at hx; omega)⟩) .nil)
  fits := by
    simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨treeArg_fits (fits_tree t ht) (by unfold NodeLayoutOk; decide), trivial⟩
  size := by show (0 + (0 + 0) : Nat) ≤ 2 ^ 63 - 1; decide
  delivery := rfl
  ret_info := rfl
  ret_ty := rfl

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : Function)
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

/-- The address of a cell of the image fits. -/
theorem kidOf_range {ss : List CellSpec} {addrs : List Int} (h : AddrsOk ss addrs) {n : Nat} {k : Option Nat} :
    ∀ i a, Entry.kidOf n addrs k = some (i, a) → 0 < a ∧ a < 18446744073709551616 := by
  intro i a h1
  simp only [Entry.kidOf, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
  obtain ⟨c, -, a', ha, -, rfl⟩ := h1
  have hc := (List.getElem?_eq_some_iff.mp ha).1
  rw [h.len] at hc
  obtain ⟨-, h2, h3⟩ := AddrFit.bounds (h.fit c _ a' (List.getElem?_eq_getElem hc) ha)
  exact ⟨h2, by omega⟩

theorem crange_of_treeAt {A : List Allocation} : ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat}, TreeAt A p t ids → CRange p
  | none, _, _, _ => trivial
  | some (k, a), .node v l r, _, ⟨_, _, _, _, _, _, ⟨_, h1, h2⟩, _, _, _⟩ => ⟨by omega, by omega⟩
  | some _, .empty, _, h => h.elim

/-- **The entry function's summary on the arguments' image.** -/
theorem search_entry (t : BinarySearchTree) (x : Int) (ht : I64s t) (hx : MiniRust.I64 x) :
    EntrySummaryH program (Search.translation_search program.Search_names) .Bool lts (sliceImage (es t x))
      fun _ v _ _ junk => v = .Bool (search (toBin t) x) ∧ ∀ a ∈ junk, a.live = false := by
  have hS := (setup t x ht hx).shared
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 xs nb ub A hfn _ hcells hA hAl hret h0 hxs
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xs = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxs with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf (Search.translation_search program.Search_names) pre addrs hcells
  rw [← hA] at hP
  obtain ⟨N, harg, hrep⟩ := tree_placed pv (fun _ => Rep.field 0 8 (Rep.int ⟨.Signed, 8⟩)) hP (j := 0) (u := (toBin t).toOTree) rfl
    (fun _ A y d h => ⟨h.1, rfl, by simpa using h.2.2.1⟩)
  obtain ⟨p, hp, hT⟩ := treeAt_of_otree (hrep none)
  have hargs : (sliceImage (es t x)).args (cellPtrs pre.length addrs) =
      [optBoxVal (childPtr (Entry.kidOf pre.length addrs (rootAt N (toBin t).toOTree))), .Int x] := by
    obtain ⟨v0, hv⟩ : ∃ v0, (sliceImage (es t x)).args (cellPtrs pre.length addrs) = [v0, .Int x] := ⟨_, rfl⟩
    rw [hv] at harg ⊢
    rw [Option.some.inj harg]
  rw [hargs]
  have hqr := kidOf_range (n := pre.length) (k := rootAt N (toBin t).toOTree) hP.addrsOk
  generalize Entry.kidOf pre.length addrs (rootAt N (toBin t).toOTree) = q at *
  obtain rfl : p = q := optPtrBytes_inj hp.symm (crange_of_treeAt hT) (by
    rcases q with _ | ⟨k, a⟩
    · trivial
    · have := hqr k a rfl; exact ⟨by omega, this.2⟩)
  have e1 : (tyT).encode (P := BasicProvenance) (optBoxVal (childPtr p)) = .ok (optPtrBytes p) := by
    rcases p with _ | ⟨k, a⟩
    · exact optPtr_encode_none _
    · obtain ⟨a0, a1⟩ := hqr k a rfl
      exact optPtr_encode_some rfl (by omega) a1
  have hB := program.Search_body
  have hsum := search_summary o program gp fp vp program.Search_names hB (Search.ptrs_of_fns hB hfn) x hx (toBin t) p _
    (A ++ [⟨Array.replicate 1 .Uninit, raddr, 1, .Stack, true, ()⟩]) (hT.append _) (A.length + 1) A.length raddr x0 x1 x2 acc cf callers nb ub c out
    (by simp) (by simp [RetSlot]) (AddrFit.of_cell (ty := .Bool) hret rfl rfl) (AddrFit.of_cell (ty := .Bool) h0 rfl rfl)
    (AddrFit.bounds f1) (AddrFit.bounds f2)
  have hm : argLocals lts [x1, x2] [optBoxVal (childPtr p), .Int x] =
      [⟨(optPtrBytes p).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes x).toArray, x2, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, e1, Ty.encode, encodeInt_i64 hx]; rfl
  rw [hm]
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨junk, acc', c', hj, rfl⟩
  refine ⟨.Bool (search (toBin t) x), [boolByte (search (toBin t) x)], A, junk, acc', out, c', rfl, fun _ _ => rfl,
    ⟨rfl, fun a ha => (hj a ha).1⟩, by cases search (toBin t) x <;> (simp [Ty.encode, boolByte]; rfl), ?_⟩
  have : (A ++ [(⟨Array.replicate 1 .Uninit, raddr, 1, .Stack, true, ()⟩ : Allocation)]).set A.length
      ⟨#[boolByte (search (toBin t) x)], raddr, 1, .Stack, true, ()⟩ = A ++ [⟨#[boolByte (search (toBin t) x)], raddr, 1, .Stack, true, ()⟩] := by
    rw [List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [this, List.append_assoc]; rfl

/-! ## The specification -/

/-- On a binary search tree, the algorithm decides membership. -/
theorem search_iff (x : Int) : ∀ t, is_bst t → (search (toBin t) x = true ↔ x ∈ view t)
  | .Empty, _ => by simp [search, toBin, view]
  | .Node v l r, ⟨hl, hbl, hr, hbr⟩ => by
    have il := search_iff x l hbl
    have ir := search_iff x r hbr
    simp only [toBin, search, view, Set.mem_union, Set.mem_singleton_iff]
    by_cases hxv : x = v
    · simp [hxv]
    · by_cases hlt : x < v
      · simp only [hxv, hlt, ite_false, ite_true, il, or_false]
        exact ⟨Or.inl, fun h => h.elim id fun h => absurd (hr x h) (by omega)⟩
      · simp only [hxv, hlt, ite_false, ir, or_false]
        exact ⟨Or.inr, fun h => h.elim (fun h => absurd (hl x h) hlt) id⟩

/-- **AV-0009**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨t, x⟩ hpre hadm
  obtain ⟨ht, hx⟩ := admits_i64 hadm
  refine total_of_summary_bool_slices impl (t, x) _ (setup t x ht hx).shared (by decide +kernel) rfl ((search_entry t x ht hx).mono ?_)
  rintro ps v cells n junk ⟨rfl, hj⟩
  refine ⟨_, fun _ => .unit, rfl, rfl, ArgsOk.of_dead (fids := fun _ => []) (by simp only [MutOk]; exact ⟨fun h => absurd h Bool.false_ne_true, trivial⟩) hj [], ?_⟩
  refine ⟨search (toBin t) x, (t, x), rfl, ?_, ?_, ?_⟩
  · show problem.args.ofVals [treeVal fields table.names (slots spec) id (omap pv (toBin t).toOTree), .int x] = _
    rw [← val_eq t]
    exact problem.args.ofVals_toVals (t, x)
  · intro k p hk _ hobs _
    match k with
    | 0 => exact absurd hobs (by decide)
    | 1 => exact absurd hobs (by decide)
    | k + 2 => simp [problem] at hk
  · exact propext (search_iff x t hpre)

end MiniRust.VGTest.AV0009
#print axioms MiniRust.VGTest.AV0009.correct
