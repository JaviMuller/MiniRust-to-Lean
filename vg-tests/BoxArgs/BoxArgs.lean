import Problems.HS0151.Problem
import Problems.HS0151.rust.Impl
import Problems.HS0082.Problem
import Problems.HS0082.rust.Impl
import Problems.SB0015.rust.Impl
import Problems.LS0016.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Frontend.TypesElab

/-! Tests of the arguments that are lists and trees of `Box`es behind a reference, on real problems:

- `optBox/refMut`, `&mut Option<Box<Node>>`: HS-0151 `qsort`;
- `node/refMut`, `&mut Node`: HS-0082 `insert_rec`, and LS-0016's `&mut Myint`, a node without
  children;
- `optBox/asDeref`, `Option<&Node>`: SB-0015 `add`.

For the first two, `Impl.Total` from a statement about the entry function in terms of `Rep.otree`
only, for every program whose entry function has the problem's signature (`EntryFacts`): the whole
interface (the placement, what the argument is on the entry machine, its final value, the result
lemma). For the others, the placement. `<ID>.json` is a copy of `Problems/<ID>/rust/types.json`.
Check it from the Rust adapter's folder:

    cd ~/GitHub/c6/verification-gym/adapters/rust/minirust && MEM=6G SECS=1200 \
      ~/GitHub/c6/MiniRust-to-Lean/scripts/capped.sh lake env lean ~/GitHub/c6/MiniRust-to-Lean/vg-tests/BoxArgs/BoxArgs.lean
-/

namespace BoxArgs
open MiniRust (OTree Rep BasicMemory optPtrBytes)
open MiniRust.Entry (NodeSpec slots childOffs intFields IntsAtOffs EntryFacts EntrySummaryH CRange)
open VG.Rust

minirust_types hs151 from "HS0151.json"
minirust_types hs82 from "HS0082.json"
minirust_types sb15 from "SB0015.json"
minirust_types ls16 from "LS0016.json"

abbrev optTy : String := "std::option::Option<std::boxed::Box<translation::Node>>"

/-! ## Lists of `i64`s: `struct Node { val: i64, next: Option<Box<Node>> }` -/

/-- The fields, at the type table's offsets. -/
abbrev spec : NodeSpec := [(0, some ⟨.Signed, 8⟩), (8, none)]

/-- The bindings' node fields (the same in the three problems). -/
abbrev fields : List (String × Layout) := Problems.HS0151.rust.fields

/-- The lists' node in a type table. -/
macro "list_table" : term => `(
  { bt := _, node := "translation::Node", nn := _, names := ["val", "next"], tys := ["i64", optTy],
    ti := _, bi := _, ni := _,
    hti := rfl, htd := rfl, htv := rfl, hbi := rfl, hbp := rfl, hni := rfl, hnt := rfl, hnv := rfl,
    hl1 := rfl, hl2 := rfl, hamp := by decide +kernel, htys := by decide +kernel, hchild := rfl })

def table151 : OptBoxTable hs151 optTy spec 16 := list_table
def table82 : OptBoxTable hs82 optTy spec 16 := list_table
def table15 : OptBoxTable sb15 optTy spec 16 := list_table

theorem fields151 : OptBoxFields table151 fields :=
  { nodup := by decide, nonempty := by decide, kinds := ⟨[none, some 0], by decide +kernel, by decide⟩,
    cover := by decide, arg0 := rfl }
theorem fields82 : OptBoxFields table82 fields :=
  { nodup := by decide, nonempty := by decide, kinds := ⟨[none, some 0], by decide +kernel, by decide⟩,
    cover := by decide, arg0 := rfl }
theorem fields15 : OptBoxFields table15 fields :=
  { nodup := by decide, nonempty := by decide, kinds := ⟨[none, some 0], by decide +kernel, by decide⟩,
    cover := by decide, arg0 := rfl }

/-- The type of the argument local is `optBoxTy`, in the order of `program.json`'s variants. -/
example : (hs151.get? optTy).map (·.ty) = some (MiniRust.Entry.optBoxTy 16 8) := rfl
example : (hs82.get? optTy).map (·.ty) = some (MiniRust.Entry.optBoxTy 16 8) := rfl

theorem layoutOk : MiniRust.Entry.NodeLayoutOk spec 16 := by unfold MiniRust.Entry.NodeLayoutOk; decide

/-- The payload of a node: its integer. -/
abbrev pv : Int → List Int := fun v => [v]

/-- A list of `i64`s as the list the specification is about, and as a tree of nodes with one child. -/
def obj : List Int → QShield.Obj
  | [] => .null
  | v :: vs => .node [v] [obj vs]

theorem obj_val : ∀ l : List Int, Problems.objToVal (obj l) =
    treeVal fields ["val", "next"] (slots spec) pv (OTree.ofList l)
  | [] => rfl
  | v :: vs => by
    simp only [obj, Problems.objToVal, Problems.objsToVal, OTree.ofList, obj_val vs]
    rfl

theorem list_fits : ∀ l : List Int, (∀ v ∈ l, IntTy.i64.Fits v) →
    TreeFits spec (omap pv (OTree.ofList l))
  | [], _ => trivial
  | v :: vs, h => by
    refine ⟨⟨by decide, IntTy.fits_mr .i64 v (h v List.mem_cons_self), trivial⟩, ?_, trivial⟩
    exact list_fits vs fun w hw => h w (List.mem_cons_of_mem _ hw)

/-- The payload of a node: its integer's bytes. -/
def payload : Option (Nat × Int) → Rep Int := fun _ _ v ids d => ids = [] ∧ IntsAtOffs d (intFields spec) [v]

/-- The list `l` at the pointer `c` in the allocations `A`, its nodes `ids`. -/
def ListRep (A : List MiniRust.Allocation) (l : List Int) (ids : List Nat) (c : Option (Nat × Int)) : Prop :=
  Rep.otree payload (fun _ _ => True) (childOffs spec) 0 16 A none (OTree.ofList l) ids (optPtrBytes c)

/-! ## `&mut Option<Box<Node>>`: HS-0151 -/

namespace HS0151
open Problems.HS0151 Problems.HS0151.rust

/-- The argument, `&mut xs`. -/
def arg (l : List Int) : List SliceSpec :=
  [.obj (boxTreeArg fields table151.names spec 16 (omap pv (OTree.ofList l)))]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, hs151⟩
  binding := ⟨binding, problem.sig⟩

/-- What the summary of `qsort` has to say after the call, about the list only: `l'` is in the cell
of `xs` (`ps[0]`, `cells[0]`), its nodes argument cells or allocations the call made, and every other
allocation the call made is dead. -/
def Post (R : List Int → Prop) (ps : List (MiniRust.TPtr BasicMemory)) (v : MiniRust.Val BasicMemory)
    (cells : List MiniRust.Allocation) (n : Nat) (junk : List MiniRust.Allocation) : Prop :=
  v = .Tuple [] ∧ ∃ (l' : List Int) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (c : Option (Nat × Int))
    (ids : List Nat), (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧
    cells[0]? = some ⟨(optPtrBytes c).toArray, a, 8, .Stack, true, ()⟩ ∧ CRange c ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ ListRep A l' ids c ∧
    (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ R l'

/-- **HS-0151's `Impl.Total` from a summary of its entry function over `Rep.otree`.** -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 8 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog hs151.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt))])
    (l : List Int) (hl : ∀ v ∈ l, IntTy.i64.Fits v) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt))] (sliceImage (arg l))
      (Post fun l' => ok .unit [Problems.objToVal (obj l')])) :
    (impl prog).Total (obj l) ok := by
  have hm := list_fits l hl
  refine total_of_summary_unit_slices (impl prog) (obj l) ok (es := arg l) (info := _)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (boxTreeArg_localOk hlay hinh) .nil, ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl
    (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      show ArgSpec.Matches _ _ _ (Problems.objToVal (obj l)) _
      rw [obj_val, ← treeVal_omap]
      exact boxTreeArg_matches fields151 rfl rfl rfl (by decide) (by decide) rfl rfl hm
    | k + 1 => simp [arg] at he
  · simp only [arg, List.mem_singleton, forall_eq]
    exact boxTreeArg_fits hm layoutOk
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, l', A, a, k, c, ids, hA, hp, ha, hc, hr, hnd, hids, hrep, hj, hok⟩
    have hfin := boxTree_final (fs := fields) (names := table151.names) pv payload
      (t := omap pv (OTree.ofList l)) (mu := true) hA hp ha hc hr hnd hids hrep (fun _ _ _ _ h => h)
    rw [show table151.names = ["val", "next"] from rfl, ← obj_val] at hfin
    refine ⟨rfl, fun _ => Problems.objToVal (obj l'), ⟨fun _ => ids, ⟨fun _ => ⟨hfin, ?_⟩, trivial⟩, ?_⟩, hok⟩
    · intro q hq
      cases hq
      exact VG.Abstract.toVal_hasTy (α := QShield.Obj) (obj l')
    · intro j a h
      simpa [specIds, arg, boxTreeArg] using hj j a h

/-- **What `qsort` gets**: a pointer to a cell that holds the pointer to the list `l`. -/
theorem entry (l : List Int) {n : Nat} {addrs : List Int} {A : List MiniRust.Allocation}
    (hP : CellsPlaced (specSS (arg l) 0) n addrs A) :
    ∃ (N : Nat) (a : Int) (c : Option (Nat × Int)) (ids : List Nat),
      ((sliceImage (arg l)).args (MiniRust.Entry.cellPtrs n addrs))[0]? = some (.Ptr ⟨⟨a, some (⟨n + N⟩, ())⟩, none⟩) ∧
      A[n + N]? = some ⟨(optPtrBytes c).toArray, a, 8, .Stack, true, ()⟩ ∧ ListRep A l ids c := by
  obtain ⟨N, a, h1, -, -, h2, h3⟩ := boxTree_placed pv payload hP (j := 0) (es := arg l) rfl
    (fun _ _ _ _ h => ⟨rfl, h⟩)
  exact ⟨N, a, _, _, h1, h2, h3 none⟩

end HS0151

/-! ## `&mut Node`: HS-0082 -/

namespace HS0082
open Problems.HS0082 Problems.HS0082.rust

/-- The arguments, `&mut x` with `x = v :: vs`, and `a`. -/
def arg (v : Int) (vs : List Int) (a : Int) : List SliceSpec :=
  [.obj (nodeArg fields table82.names spec 16 [v] [omap pv (OTree.ofList vs)]), .scalar (.int a)]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, hs82⟩
  binding := ⟨binding, problem.sig⟩

/-- What the summary of `insert_rec` says after the call: the cell of `x` holds the first node of
`w :: ws` (bytes `d`), the others argument cells or allocations the call made. -/
def Post (R : Int → List Int → Prop) (ps : List (MiniRust.TPtr BasicMemory)) (v : MiniRust.Val BasicMemory)
    (cells : List MiniRust.Allocation) (n : Nat) (junk : List MiniRust.Allocation) : Prop :=
  v = .Tuple [] ∧ ∃ (w : Int) (ws : List Int) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (d : MiniRust.Bytes)
    (ids : List Nat), (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧
    cells[0]? = some ⟨d.toArray, a, 8, .Stack, true, ()⟩ ∧ d.length = 16 ∧ IntsAtOffs d (intFields spec) [w] ∧
    ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧
    Rep.otrees payload (fun _ _ => True) (childOffs spec) 0 16 A none [OTree.ofList ws] (childOffs spec) ids d ∧
    (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ R w ws

/-- **HS-0082's `Impl.Total` from a summary of its entry function over `Rep.otree`.** -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln la : MiniRust.LocalName}
    {m : MiniRust.Mutability} {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 16 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog hs82.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (la, .Int ⟨.Signed, 8⟩)])
    (v : Int) (vs : List Int) (a : Int) (hl : ∀ x ∈ v :: vs, IntTy.i64.Fits x) (ha : IntTy.i64.Fits a)
    (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (la, .Int ⟨.Signed, 8⟩)]
      (sliceImage (arg v vs a)) (Post fun w ws => ok .unit [Problems.objToVal (obj (w :: ws)), .int a])) :
    (impl prog).Total (obj (v :: vs), a) ok := by
  have hm := list_fits (v :: vs) hl
  refine total_of_summary_unit_slices (impl prog) (obj (v :: vs), a) ok (es := arg v vs a) (info := _)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (nodeArg_localOk (by decide) hlay hinh) (.cons ?_ .nil), ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p x e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      show ArgSpec.Matches _ _ _ (Problems.objToVal (obj (v :: vs))) _
      rw [obj_val, ← treeVal_omap]
      exact nodeArg_matches fields82.toNodeFields rfl rfl (by decide +kernel) (fun _ => ⟨table82, rfl, rfl⟩)
        (by decide) (by decide) rfl rfl hm.1 hm.2
    | 1 =>
      cases hp; cases hv; cases he; cases ht
      exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [arg] at he
  · exact .inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i64 a ha⟩
  · simp only [arg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨nodeArg_fits hm.1 hm.2 layoutOk, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps r cells n junk ⟨rfl, w, ws, A, b, k, d, ids, hA, hp, hb, hc, hd, hints, hnd, hids, hrep, hj, hok⟩
    have hfin := node_final (fs := fields) (names := table82.names) pv payload (y := w) (xs := [v])
      (cs := [omap pv (OTree.ofList vs)]) (mu := true) hA hp hb hc hd hints hnd hids hrep (fun _ _ _ _ h => h)
    rw [show OTree.node w [OTree.ofList ws] = OTree.ofList (w :: ws) from rfl, show table82.names = ["val", "next"] from rfl,
      ← obj_val] at hfin
    refine ⟨rfl, fun _ => Problems.objToVal (obj (w :: ws)), ⟨fun _ => ids, ⟨fun _ => ⟨hfin, ?_⟩, trivial⟩, ?_⟩, hok⟩
    · intro q hq
      cases hq
      exact VG.Abstract.toVal_hasTy (α := QShield.Obj) (obj (w :: ws))
    · intro j a h
      simpa [specIds, arg, nodeArg] using hj j a h

/-- **What `insert_rec` gets**: a pointer to a cell that holds the first node of the list `v :: vs`. -/
theorem entry (v : Int) (vs : List Int) (a₀ : Int) {n : Nat} {addrs : List Int} {A : List MiniRust.Allocation}
    (hP : CellsPlaced (specSS (arg v vs a₀) 0) n addrs A) :
    ∃ (N : Nat) (a : Int) (d : MiniRust.Bytes) (ids : List Nat),
      ((sliceImage (arg v vs a₀)).args (MiniRust.Entry.cellPtrs n addrs))[0]? = some (.Ptr ⟨⟨a, some (⟨n + N⟩, ())⟩, none⟩) ∧
      A[n + N]? = some ⟨d.toArray, a, 8, .Stack, true, ()⟩ ∧ IntsAtOffs d (intFields spec) [v] ∧
      Rep.otrees payload (fun _ _ => True) (childOffs spec) 0 16 A none [OTree.ofList vs] (childOffs spec) ids d := by
  obtain ⟨N, a, d, h1, -, -, h2, -, h3, h4⟩ := node_placed pv payload (x := v) (us := [OTree.ofList vs]) hP (j := 0)
    (es := arg v vs a₀) rfl (fun _ _ _ _ h => ⟨rfl, h⟩)
  exact ⟨N, a, d, _, h1, h2, h3, h4 none⟩

end HS0082

/-! ## `&mut Myint`, a node without children: LS-0016 -/

namespace LS0016
open Problems.LS0016.rust

abbrev intSpec : NodeSpec := [(0, some ⟨.Signed, 8⟩)]
abbrev myintFields : List (String × Layout) := [("vals", .spread [("val", .int .i64)]), ("kids", .spread [])]

def node : NodeTable ls16 "" intSpec 8 :=
  { node := "translation::Myint", nn := _, names := ["val"], tys := ["i64"], ni := _, hni := rfl, hnt := rfl, hnv := rfl,
    hl1 := rfl, hl2 := rfl, htys := by decide +kernel, hchild := rfl }

theorem nodeFields : NodeFields node myintFields :=
  { nodup := by decide, nonempty := by decide, kinds := ⟨[none], by decide +kernel, by decide⟩, cover := by decide }

theorem fits (v : Int) (h : IntTy.i64.Fits v) : MiniRust.Entry.NodeFits intSpec [v] ([] : List (OTree (List Int))) :=
  ⟨by decide, IntTy.fits_mr .i64 v h, trivial⟩

theorem arg_matches (v : Int) (h : IntTy.i64.Fits v) :
    (nodeArg myintFields node.names intSpec 8 [v] []).Matches ls16 "&mut translation::Myint" ⟨myint, .refMut⟩
      (Problems.objToVal (.node [v] [])) :=
  nodeArg_matches nodeFields rfl rfl (by decide +kernel) (fun h => absurd rfl h) (by decide) (by decide) rfl rfl
    (fits v h) trivial

theorem arg_fits (v : Int) (h : IntTy.i64.Fits v) : (nodeArg myintFields node.names intSpec 8 [v] []).Fits :=
  nodeArg_fits (fits v h) trivial (by unfold MiniRust.Entry.NodeLayoutOk; decide)

end LS0016

/-! ## `Option<&Node>`: SB-0015 -/

namespace SB0015

abbrev argTy : String := "std::option::Option<&translation::Node>"

/-- The argument `x.as_deref()`. -/
abbrev arg (l : List Int) : ArgSpec := treeArg fields table15.names spec 16 (omap pv (OTree.ofList l)) true

theorem arg_matches (l : List Int) (h : ∀ v ∈ l, IntTy.i64.Fits v) :
    (arg l).Matches sb15 argTy ⟨.optBox "Node" fields, .asDeref⟩ (Problems.objToVal (obj l)) := by
  rw [obj_val, ← treeVal_omap]
  exact refTreeArg_matches fields15 (rt := "&translation::Node") rfl rfl rfl rfl rfl rfl rfl rfl (list_fits l h)

theorem arg_fits (l : List Int) (h : ∀ v ∈ l, IntTy.i64.Fits v) : (arg l).Fits := treeArg_fits (list_fits l h) layoutOk

/-- The type table's type of the argument takes it. -/
theorem arg_localOk (l : List Int) : ∃ ty, (sb15.get? argTy).map (·.ty) = some ty ∧ (arg l).LocalOk ty :=
  ⟨_, rfl, refTreeArg_localOk (MiniRust.Entry.safePtr_ref rfl rfl) (by decide) (by decide)⟩

end SB0015

end BoxArgs
#print axioms BoxArgs.HS0151.total
#print axioms BoxArgs.HS0151.entry
#print axioms BoxArgs.HS0082.total
#print axioms BoxArgs.HS0082.entry
#print axioms BoxArgs.LS0016.arg_matches
#print axioms BoxArgs.SB0015.arg_matches
