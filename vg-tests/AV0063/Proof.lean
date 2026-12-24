import AV0063.PathEnds
import AV0063.PathChild
import AV0063.PathLL
import AV0063.PathLR
import AV0063.PathRR
import AV0063.PathRL

/-! AV-0063's `Impl.Correct` for `rust/splay.rs` (plan A8, a test of the proof tools, as
`vg-tests/CL0159/Proof.lean`): `splay` on a binary search tree of any shape, moved in and
returned as `Option<Box<Node>>`. The rotations relink two nodes (`rotate_right_summary`, `rotate_left_summary`).

The proof is in several modules, so that no check needs more than about 16 GB: `Defs`, `Rotations`, the cases of `splay`'s summary
(`PathEnds`, `PathChild`, `PathLL`, `PathLR`, `PathRR`, `PathRL`, independent of each other), and this file, which puts the cases
together and has the entry function and the specification. `check.sh` beside this file checks them in order. -/

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library Problems.AV0063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **Summary of `splay(t, x)`**: the tree's nodes hold `splay x t` afterwards, and its root is returned. -/
theorem splay_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x) :
    ∀ (n : Nat) (t : BinTree), nodes t ≤ n → SplayAt o prog gp fp vp ns x t := by
  intro n
  induction n with
  | zero =>
    intro t hn
    cases t with
    | empty => exact splay_empty o prog gp fp vp ns hb hp x hx
    | node => simp [nodes] at hn
  | succ n ih =>
    intro t hn
    rcases t with _ | ⟨v, l, r'⟩
    · exact splay_empty o prog gp fp vp ns hb hp x hx
    · rcases Int.lt_trichotomy x v with hlt | rfl | hlt
      · rcases l with _ | ⟨w, a, b⟩
        · exact splay_l_empty o prog gp fp vp ns hb hp x hx hlt
        · rcases Int.lt_trichotomy x w with hxw | hxw | hxw
          · rcases a with _ | ⟨u, a1, a2⟩
            · exact splay_lle o prog gp fp vp ns hb hp x hx (a := .empty) (u := 0) (a1 := .empty) (a2 := .empty) hlt hxw (splay_empty o prog gp fp vp ns hb hp x hx)
            · exact splay_lln o prog gp fp vp ns hb hp x hx (a := .empty) hlt hxw (ih _ (by simp only [nodes] at hn ⊢; omega))
          · exact splay_l_eq o prog gp fp vp ns hb hp x hx (u := 0) (a1 := .empty) (a2 := .empty) hlt hxw
          · rcases b with _ | ⟨u, a1, a2⟩
            · exact splay_lre o prog gp fp vp ns hb hp x hx (b := .empty) (u := 0) (a1 := .empty) (a2 := .empty) hlt hxw (splay_empty o prog gp fp vp ns hb hp x hx)
            · exact splay_lrn o prog gp fp vp ns hb hp x hx (b := .empty) hlt hxw (ih _ (by simp only [nodes] at hn ⊢; omega))
      · exact splay_found o prog gp fp vp ns hb hp x hx
      · rcases r' with _ | ⟨w, b, a⟩
        · exact splay_r_empty o prog gp fp vp ns hb hp x hx hlt
        · rcases Int.lt_trichotomy x w with hxw | hxw | hxw
          · rcases b with _ | ⟨u, a1, a2⟩
            · exact splay_rle o prog gp fp vp ns hb hp x hx (b := .empty) (u := 0) (a1 := .empty) (a2 := .empty) hlt hxw (splay_empty o prog gp fp vp ns hb hp x hx)
            · exact splay_rln o prog gp fp vp ns hb hp x hx (b := .empty) hlt hxw (ih _ (by simp only [nodes] at hn ⊢; omega))
          · exact splay_r_eq o prog gp fp vp ns hb hp x hx (u := 0) (a1 := .empty) (a2 := .empty) hlt hxw
          · rcases a with _ | ⟨u, a1, a2⟩
            · exact splay_rre o prog gp fp vp ns hb hp x hx (a := .empty) (u := 0) (a1 := .empty) (a2 := .empty) hlt hxw (splay_empty o prog gp fp vp ns hb hp x hx)
            · exact splay_rrn o prog gp fp vp ns hb hp x hx (a := .empty) hlt hxw (ih _ (by simp only [nodes] at hn ⊢; omega))

end MiniRust.VGTest.AV0063

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.AV0063 Problems.AV0063.rust

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 5 is OptBoxIsNone
minirust_generic_library_in program from "program.json" fn 6 is OptBoxAsRef
minirust_generic_library_in program from "program.json" fn 7 is OptRefUnwrap
minirust_generic_library_in program from "program.json" fn 8 is OptBoxAsMut
minirust_generic_library_in program from "program.json" fn 9 is OptRefMutUnwrap
minirust_generic_library_in program from "program.json" fn 10 is OptBoxTake
minirust_generic_library_in program from "program.json" fn 12 is OptBoxIsSome
minirust_generic_library_in program from "program.json" fn 13 is OptBoxUnwrap
minirust_generic_library_in program from "program.json" fn 11 is RotR
minirust_generic_library_in program from "program.json" fn 14 is RotL
minirust_generic_library_in program from "program.json" fn 3 is Splay

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨Problems.AV0063.rust.binding, problem.sig⟩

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

/-- A node's integers: its value. -/
abbrev pv (v : Int) : List Int := [v]

/-- The tree argument, moved in. -/
abbrev tArg (t : SplayTree) : ArgSpec := treeArg fields table.names spec 24 (omap pv (toBin t).toOTree)

/-- Every value of the tree is an `i64`. -/
def I64s : SplayTree → Prop
  | .empty => True
  | .node v l r => MiniRust.I64 v ∧ I64s l ∧ I64s r

theorem val_eq : ∀ t : SplayTree,
    VG.Abstract.toVal t = treeVal fields table.names (slots spec) id (omap pv (toBin t).toOTree)
  | .empty => rfl
  | .node v l r => by
    have hl := val_eq l
    have hr := val_eq r
    show VG.Val.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r] = _
    rw [hl, hr]; rfl

theorem fits_tree : ∀ t : SplayTree, I64s t → TreeFits spec (omap pv (toBin t).toOTree)
  | .empty, _ => trivial
  | .node v l r, ⟨hv, hl, hr⟩ =>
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

theorem i64s_self : ∀ t : SplayTree,
    Layout.admits { shapes := false } (some tree) .self (VG.Abstract.toVal t) = true → I64s t
  | .empty, _ => trivial
  | .node v l r, h => by
    have h : Layout.admits { shapes := false } (some tree) .self (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) = true := h
    have e : Layout.admits { shapes := false } (some tree) .self (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) =
      Layout.admitsList { shapes := false } (some tree) [.int .i64, .self, .self] [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r] := by
      simp only [tree, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]
    rw [e] at h
    simp only [Layout.admitsList, Bool.and_true, Bool.and_eq_true] at h
    refine ⟨?_, i64s_self l h.2.1, i64s_self r h.2.2⟩
    exact i64_of_fits (admits_int h.1)

theorem i64s_of_admits (t : SplayTree)
    (h : Layout.admits { shapes := false } none tree (VG.Abstract.toVal t) = true) : I64s t := by
  cases t with
  | empty => trivial
  | node v l r =>
    have h : Layout.admits { shapes := false } none tree (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) = true := h
    have e : Layout.admits { shapes := false } none tree (.ctor 1 [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r]) =
      Layout.admitsList { shapes := false } (some tree) [.int .i64, .self, .self] [.int v, VG.Abstract.toVal l, VG.Abstract.toVal r] := by
      simp only [tree, Layout.admits, List.map_cons, List.map_nil]
    rw [e] at h
    simp only [Layout.admitsList, Bool.and_true, Bool.and_eq_true] at h
    refine ⟨?_, i64s_self l h.2.1, i64s_self r h.2.2⟩
    exact i64_of_fits (admits_int h.1)

/-- The `Admits` of the binding: every integer is an `i64`. -/
theorem admits_i64 {t : SplayTree} {x : Int} (hx : impl.Admits (t, x)) : I64s t ∧ MiniRust.I64 x := by
  have h1 := fits_of_admits impl (t, x) hx (k := 1) rfl rfl rfl rfl
  simp only [IntTy.Fits, IntTy.range] at h1
  exact ⟨i64s_of_admits t (admits_param impl (t, x) hx (k := 0) rfl rfl rfl rfl), by rw [I64_iff]; omega⟩

abbrev tyT : Ty := optBoxTy 24 8
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, tyT), (⟨2⟩, .Int ⟨.Signed, 8⟩)]

set_option maxRecDepth 100000 in
theorem facts : EntryFacts program impl.prog.types.entry (Splay.translation_splay program.Splay_names) tyT lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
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
abbrev es (t : SplayTree) (x : Int) : List SliceSpec := [.obj (tArg t), .scalar (.int x)]

theorem setup (t : SplayTree) (x : Int) (ht : I64s t) (hx : MiniRust.I64 x) :
    EntrySetup impl (t, x) (es t x) (Splay.translation_splay program.Splay_names) tyT lts table.ti where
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
      exact treeArg_matches tableFields rfl rfl (fits_tree t ht)
    | 1 =>
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [impl, binding] at hp
  locals := .cons (treeArg_localOk (by decide) (by decide))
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

theorem val_bin (b : BinTree) : VG.Abstract.toVal (ofBin b) = treeVal fields table.names (slots spec) id (omap pv b.toOTree) := by
  rw [val_eq, toBin_ofBin]

/-- A cell of the image is still found where the call left it. -/
theorem after_cell {pre P B : List Allocation} {addrs : List Int} {n : Nat} {junk : List Allocation}
    (hB : After.In ⟨cellPtrs pre.length addrs, P.drop pre.length, n, junk⟩ B) (hl : P.length = pre.length + addrs.length)
    {k : Nat} (h1 : pre.length ≤ k) (h2 : k < P.length) : B[k]? = P[k]? := by
  obtain ⟨al, hal⟩ : ∃ al, P[k]? = some al := ⟨_, List.getElem?_eq_getElem h2⟩
  have hc : (P.drop pre.length)[k - pre.length]? = some al := by
    rw [List.getElem?_drop, show pre.length + (k - pre.length) = k by omega, hal]
  obtain ⟨a, k', hp, hk⟩ := hB.1 _ _ hc
  have ha : k - pre.length < addrs.length := by omega
  have := cellPtrs_getElem? pre.length addrs (k - pre.length) _ (List.getElem?_eq_getElem ha)
  have hp : (cellPtrs pre.length addrs)[k - pre.length]? = _ := hp
  rw [this] at hp
  simp only [Option.some.injEq, ThinPointer.mk.injEq, Prod.mk.injEq, AllocId.mk.injEq, and_true] at hp
  rw [hal, ← hk, ← hp.2, show pre.length + (k - pre.length) = k by omega]

/-- **The entry function's summary on the arguments' image**: the result is the splayed tree, made of the argument's nodes. -/
theorem splay_entry (t : SplayTree) (x : Int) (ht : I64s t) (hx : MiniRust.I64 x) :
    EntrySummaryH program (Splay.translation_splay program.Splay_names) tyT lts (sliceImage (es t x))
      fun ps v cells n junk => ∃ (c : Option (Nat × Int)) (ids : List Nat), v = optBoxVal (childPtr c) ∧
        (∀ A, After.In ⟨ps, cells, n, junk⟩ A → TreeIn spec 24 A (omap pv (splay x (toBin t)).toOTree) c ids) ∧
        ∀ a ∈ junk, a.live = false := by
  have hS := (setup t x ht hx).shared
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 xs nb ub A hfn _ hcells hA hAl hret h0 hxs
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xs = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxs with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf (Splay.translation_splay program.Splay_names) pre addrs hcells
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
  have enc : ∀ p : Option (Nat × Int), CRange p → (tyT).encode (P := BasicProvenance) (optBoxVal (childPtr p)) = .ok (optPtrBytes p) := by
    rintro (_ | ⟨k, a⟩) h
    · exact optPtr_encode_none _
    · exact optPtr_encode_some rfl h.1 h.2
  have hids : ∀ i ∈ List.range' (pre.length + N) (osize (toBin t).toOTree), pre.length ≤ i := fun i hi => by
    have := (List.mem_range'_1.mp hi).1; omega
  have hB := program.Splay_body
  have hsum := splay_summary o program gp fp vp program.Splay_names hB (Splay.ptrs_of_fns hB hfn) x hx (nodes (toBin t)) (toBin t) (Nat.le_refl _) p _
    (A ++ [⟨Array.replicate 8 .Uninit, raddr, 8, .Stack, true, ()⟩]) (hT.append _) List.nodup_range' (A.length + 1) A.length raddr x0 x1 x2 acc cf callers nb ub c out
    (by simp) (by simp [RetSlot]) (AddrFit.of_cell (ty := tyT) hret rfl rfl) (AddrFit.of_cell (ty := tyT) h0 rfl rfl)
    (AddrFit.bounds f1) (AddrFit.bounds f2)
  have hm : argLocals lts [x1, x2] [optBoxVal (childPtr p), .Int x] =
      [⟨(optPtrBytes p).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes x).toArray, x2, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, enc p (crange_of_treeAt hT), Ty.encode, encodeInt_i64 hx]; rfl
  rw [hm]
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨B, q, hM, junk, acc', c', hj, rfl⟩
  obtain ⟨P, rfl, hP1, hP2, ids', hT', hperm⟩ := Moved.split hM (TreeAt.lt hT)
  have hlP : P.length = pre.length + addrs.length := by rw [hP1, hAl, hcells.length_eq]
  refine ⟨optBoxVal (childPtr q), optPtrBytes q, P, junk, acc', out, c', hP1, fun i hi => hP2 i fun h => absurd (hids i h) (by omega),
    ⟨q, ids', rfl, fun B hB => ?_, fun a ha => (hj a ha).1⟩, enc q (crange_of_treeAt hT'), ?_⟩
  · have hT2 : TreeAt B q (splay x (toBin t)) ids' :=
      TreeAt.frame (fun i hi => after_cell hB hlP (hids i (hperm.subset hi)) (TreeAt.lt hT' i hi)) hT'
    exact TreeIn.of_otree (spec := spec) pv (fun _ _ _ _ h => ⟨h.2.1, And.intro h.1 (And.intro (by decide) (And.intro h.2.2 trivial))⟩) (hT2.otree none) (crange_of_treeAt hT')
      (hperm.nodup_iff.mpr List.nodup_range')
  · have : (P ++ [(⟨Array.replicate 8 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).set A.length
        ⟨(optPtrBytes q).toArray, raddr, 8, .Stack, true, ()⟩ = P ++ [⟨(optPtrBytes q).toArray, raddr, 8, .Stack, true, ()⟩] := by
      rw [← hP1, List.set_append_right _ _ (Nat.le_refl _)]; simp
    rw [this, List.append_assoc]; rfl

/-- **AV-0063**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨t, x⟩ hpre hadm
  obtain ⟨ht, hx⟩ := admits_i64 hadm
  refine total_of_summary_optBox_slices impl (t, x) _ table (setup t x ht hx).shared "Node" rfl tableFields (by decide) (by decide)
    ((splay_entry t x ht hx).mono ?_)
  rintro ps v cells n junk ⟨c, ids, rfl, hT, hj⟩
  refine ⟨_, c, ids, fun _ => .unit, rfl, hT, ?_, ArgsOk.of_dead (fids := fun _ => []) (by simp only [MutOk]; exact ⟨fun h => absurd h Bool.false_ne_true, trivial⟩) hj ids, ?_⟩
  · rw [← val_bin]; exact VG.Abstract.toVal_hasTy (α := SplayTree) _
  · rw [← val_bin]
    refine ⟨ofBin (splay x (toBin t)), (t, x), VG.Abstract.ofVal_toVal _, ?_, ?_, ?_⟩
    · show problem.args.ofVals [treeVal fields table.names (slots spec) id (omap pv (toBin t).toOTree), .int x] = _
      rw [← val_eq t]
      exact problem.args.ofVals_toVals (t, x)
    · intro k p hk _ hobs _
      match k with
      | 0 => exact absurd hobs (by decide)
      | 1 => exact absurd hobs (by decide)
      | k + 2 => simp [problem] at hk
    · exact spec_ok t x hpre

end MiniRust.VGTest.AV0063
#print axioms MiniRust.VGTest.AV0063.correct
