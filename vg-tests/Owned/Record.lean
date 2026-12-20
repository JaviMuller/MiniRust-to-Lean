import Problems.AV0067.Problem
import Problems.AV0067.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the owned layouts (plan C6): AV-0067, `delete(t: Option<Box<Node>>, key: &[i64]) -> Option<Box<Node>>`, the
class of the recursive structs with `Option<Box<Self>>` fields, as a by-value argument and as a result, and a slice.
`total` is the problem's `Impl.Total` from a summary of `delete` about the trees only, `entry` what the summary gets. -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry (sizeAlign SafePtr RepV StructV GoodV EntrySummaryH EntryFacts cellPtrs optPtrTy headL boxPtrTy)
namespace AV0067Test
open Problems.AV0067 Problems.AV0067.rust

minirust_types tt from "AV0067.json"
set_option maxRecDepth 100000

abbrev N : String := "translation::Node"
abbrev BN : String := "std::boxed::Box<translation::Node>"
abbrev ON : String := "std::option::Option<std::boxed::Box<translation::Node>>"
abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev ptr : MiniRust.PtrType := boxPtrTy 40 8
abbrev optTy : MiniRust.Ty := optPtrTy ptr

/-- `Node { val, is_end, left, mid, right }`. -/
abbrev nodeTy : MiniRust.Ty := .Tuple [(0, i64), (32, .Bool), (8, optTy), (16, optTy), (24, optTy)] (headL 40 8) none

example : (tt.get? N).map (·.ty) = some nodeTy := rfl
example : (tt.get? ON).map (·.ty) = some optTy := rfl

/-! ## The bytes and the placement of a tree -/

mutual
def nodeR : Node → RepV
  | .mk v e l m r => StructV 40 [⟨0, i64, fun A => Rep.int ⟨.Signed, 8⟩ A v⟩, ⟨32, .Bool, fun A => Rep.bool A e⟩, ⟨8, optTy, optR l⟩,
      ⟨16, optTy, optR m⟩, ⟨24, optTy, optR r⟩]
def optR : Option Node → RepV
  | none => noneBoxR
  | some n => fun A => Rep.box 40 8 MiniRust.Entry.evalR A (nodeR n)
end

mutual
def nodePl : Node → Pl
  | .mk v e l m r => Pl.tup [⟨i64, fun A => Rep.int ⟨.Signed, 8⟩ A v, Pl.leaf (.int v)⟩, ⟨.Bool, fun A => Rep.bool A e, Pl.leaf (.bool e)⟩,
      ⟨optTy, optR l, optPl l⟩, ⟨optTy, optR m, optPl m⟩, ⟨optTy, optR r, optPl r⟩]
def optPl : Option Node → Pl
  | none => (Pl.tup []).variant 0
  | some n => (Pl.tup [⟨.Ptr ptr, fun A => Rep.box 40 8 MiniRust.Entry.evalR A (nodeR n), Pl.boxed nodeTy (nodePl n)⟩]).variant 1
end

/-- The fields of a node. -/
abbrev fields (v : Int) (e : Bool) (l m r : Option Node) : List FE :=
  [⟨⟨"val", .int .i64, "val", "i64", 0, i64, fun A => Rep.int ⟨.Signed, 8⟩ A v, .int v⟩, Pl.leaf (.int v)⟩,
   ⟨⟨"is_end", .bool, "is_end", "bool", 32, .Bool, fun A => Rep.bool A e, .bool e⟩, Pl.leaf (.bool e)⟩,
   ⟨⟨"left", .option (.box .self), "left", ON, 8, optTy, optR l, Node.optToV l⟩, optPl l⟩,
   ⟨⟨"mid", .option (.box .self), "mid", ON, 16, optTy, optR m, Node.optToV m⟩, optPl m⟩,
   ⟨⟨"right", .option (.box .self), "right", ON, 24, optTy, optR r, Node.optToV r⟩, optPl r⟩]

mutual
/-- Every integer of a tree is an `i64`. -/
def NodeFits : Node → Prop
  | .mk v _ l m r => IntTy.i64.Fits v ∧ OptFits l ∧ OptFits m ∧ OptFits r
def OptFits : Option Node → Prop
  | none => True
  | some n => NodeFits n
end

theorem safe : SafePtr ptr nodeTy.sizeN 8 := MiniRust.Entry.safePtr_box 40 8

/-- `Option<Box<Node>>` from `Node`. -/
theorem encs_opt {x : Option Node} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ 62)
    (h : ∀ t, x = some t → Encs tt n o l N nodeTy (nodeR t) (Node.toV t) (nodePl t)) :
    Encs tt 0 o (.option (.box l)) ON optTy (optR x) (Node.optToV x) (optPl x) := by
  match x, h with
  | none, _ => exact encs_optionBox_none rfl rfl rfl
  | some t, h =>
    rw [optR, optPl, Node.optToV]
    exact encs_optionBox_some (n := n + 1) (pf := ⟨⟨"0", .box l, "0", BN, 0, .Ptr ptr, _, Node.toV t⟩, _⟩) safe (by omega) rfl rfl rfl rfl rfl rfl rfl
      (encs_box safe rfl (by decide +kernel) rfl rfl rfl rfl (h t rfl))

mutual
theorem encs_node : ∀ (n : Node) (o : Ctx), NodeFits n → Encs tt 0 o node N nodeTy (nodeR n) (Node.toV n) (nodePl n)
  | .mk v e l m r, o, h => by
    rw [NodeFits] at h
    rw [nodeR, nodePl, Node.toV]
    refine encs_record (n := 0) (gs := fields v e l m r) (head := headL 40 8) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact encs_int h.1
    · exact encs_bool
    · exact encs_kid l h.2.1
    · exact encs_kid m h.2.2.1
    · exact encs_kid r h.2.2.2
theorem encs_kid : ∀ x : Option Node, OptFits x → Encs tt 0 (some node) (.option (.box .self)) ON optTy (optR x) (Node.optToV x) (optPl x)
  | none, _ => encs_opt (n := 0) (by decide) (by simp)
  | some n, h => encs_opt (n := 1) (by decide) fun t ht => by
    cases ht; rw [OptFits] at h; exact encs_self rfl (encs_node n _ h)
end

/-- The argument's placement. -/
theorem encs (x : Option Node) (h : OptFits x) : Encs tt 0 none (.option (.box node)) ON optTy (optR x) (Node.optToV x) (optPl x) :=
  encs_opt (n := 0) (by decide) fun t ht => by subst ht; rw [OptFits] at h; exact encs_node t _ h

/-! ## Reading a tree back -/

theorem decs_opt {x : Option Node} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ depthC tt)
    (h : ∀ t, x = some t → Decs tt n o l N nodeTy (nodeR t) (Node.toV t)) :
    Decs tt 2 o (.option (.box l)) ON optTy (optR x) (Node.optToV x) := by
  match x, h with
  | none, _ => exact (decs_optionBox_none (by decide +kernel) rfl rfl rfl).mono (by decide)
  | some t, h =>
    rw [optR, Node.optToV]
    exact decs_optionBox_some (n := 1) (pf := ⟨"0", .box l, "0", BN, 0, .Ptr ptr, _, Node.toV t⟩) safe (by decide +kernel) rfl rfl rfl rfl rfl rfl
      (decs_box (ty := BN) safe rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hn (h t rfl))

mutual
theorem decs_node : ∀ (n : Node) (o : Ctx), Decs tt 3 o node N nodeTy (nodeR n) (Node.toV n)
  | .mk v e l m r, o => by
    rw [nodeR, Node.toV]
    refine decs_record (n := 2) (gs := (fields v e l m r).map FE.toFD) (head := headL 40 8) (by decide +kernel) rfl rfl (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact (decs_int .i64 v (ty := "i64") (by decide +kernel)).mono (by decide)
    · exact (decs_bool e (ty := "bool") (by decide +kernel)).mono (by decide)
    · exact decs_kid l
    · exact decs_kid m
    · exact decs_kid r
theorem decs_kid : ∀ x : Option Node, Decs tt 2 (some node) (.option (.box .self)) ON optTy (optR x) (Node.optToV x)
  | none => decs_opt (n := 0) (by decide) (by simp)
  | some n => decs_opt (n := 4) (by decide) fun t ht => by
    cases ht; exact decs_self (by decide +kernel) rfl (decs_node n _)
end

/-- The result's reading. -/
theorem decs (x : Option Node) : Decs tt 2 none (.option (.box node)) ON optTy (optR x) (Node.optToV x) :=
  decs_opt (n := 3) (by decide) fun t _ => decs_node t _

/-! ## The entry lemma -/

mutual
theorem nodeR_good : ∀ n : Node, GoodV (nodeR n)
  | .mk v e l m r => by
    rw [nodeR]
    refine .struct ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨intRep_good v, boolRep_good e, optR_good l, optR_good m, optR_good r⟩
theorem optR_good : ∀ x : Option Node, GoodV (optR x)
  | none => by rw [optR]; exact GoodV.noneBox
  | some n => by rw [optR]; exact (nodeR_good n).box
end

theorem encs_key {key : List Int} (hk : ∀ i ∈ key, IntTy.i64.Fits i) :
    ∀ i ∈ key, Encs tt 1 none (.int .i64) "i64" i64 (fun A => Rep.int ⟨.Signed, 8⟩ A i) (.int i) (Pl.leaf (.int i)) :=
  fun i hi => (encs_int (hk i hi)).mono (by decide)

/-- The arguments: the tree by value, the key as a slice. -/
def args (x : Option Node) (hx : OptFits x) (key : List Int) (hk : ∀ i ∈ key, IntTy.i64.Fits i) (hs : 8 * key.length ≤ 9223372036854775807)
    {mu : MiniRust.Mutability} {pt : MiniRust.PointeeInfo} (hl : pt.layout = .Slice 8 8) (hinh : pt.inhabited = true) : List SliceSpec :=
  [.obj (valueArg (Node.optToV x) (optPl x) (encs x hx).good),
   .obj (seqArg tt 1 (.int .i64) "i64" i64 false .int (Rep.int ⟨.Signed, 8⟩) (fun i => Pl.leaf (.int i)) key
      (seq_good (m := mu) hl hinh rfl (by decide) hs (encs_key hk)))]

theorem toVal_opt : ∀ x : Option Node, Abstract.toVal x = Node.optToV x
  | none => rfl
  | some _ => rfl

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- **AV-0067's `Impl.Total` from a summary of `delete`**: the result's bytes `bs` are the tree `x'`, its nodes argument
cells or allocations the call made, every other allocation the call made is dead. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {lx lk : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Slice 8 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe optTy [(lx, optTy), (lk, .Ptr (.Ref m pt))])
    (x : Option Node) (hx : OptFits x) (key : List Int) (hk : ∀ i ∈ key, IntTy.i64.Fits i) (hs : 8 * key.length ≤ 9223372036854775807)
    (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe optTy [(lx, optTy), (lk, .Ptr (.Ref m pt))] (sliceImage (args x hx key hk hs (mu := m) hlay hinh))
      fun ps v cells n junk => ∃ (x' : Option Node) (A : List MiniRust.Allocation) (bs : MiniRust.Bytes) (ids : List Nat),
        (After.mk ps cells n junk).In A ∧ optTy.encode v = .ok bs ∧ ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ optR x' A ids bs ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧
        ok (Abstract.toVal x') [Abstract.toVal x, .seq (key.map .int)]) :
    (impl prog).Total (x, key) ok := by
  refine total_of_summary_owned (impl prog) (x, key) ok (es := args x hx key hk hs (mu := m) hlay hinh) (info := _) (al := 8) (n := 2)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (al := 8) rfl) (.cons (seqArg_localOk hlay) .nil), ?_, ?_, rfl, rfl, rfl⟩)
    rfl (by show 2 ≤ 2 * depthC tt; decide) (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      show ArgSpec.Matches _ _ _ (Abstract.toVal x) _
      rw [toVal_opt]
      exact valueArg_matches (n := 0) rfl rfl (by decide) (encs x hx)
    | 1 =>
      cases hp; cases hv; cases he; cases ht
      exact seqArg_matches rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (encs_key hk)
    | k + 2 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ownedArg_fits, seqArg_fits⟩
  · show (0 + (8 * (key.map Val.int).length + 0) : Nat) ≤ 2 ^ 63 - 1
    rw [List.length_map]; omega
  · rintro ps v cells n junk ⟨x', A, bs, ids, hA, he, hnd, hids, hrep, hj, hok⟩
    refine ⟨Node.optToV x', optR x', fun _ => .unit, ids, decs x', hnd, result_of_rep hA he hids (optR_good x') hrep,
      toVal_opt x' ▸ Abstract.toVal_hasTy (α := Option Node) x', ⟨fun _ => [], ⟨fun h => ?_, fun h => ?_, trivial⟩, ?_⟩, by rw [toVal_opt, toVal_opt] at hok; exact hok⟩
    · cases h
    · cases h
    · intro j a h
      simpa [specIds, args, ownedArg, seqArg] using hj j a h

end AV0067Test
#print axioms AV0067Test.encs
#print axioms AV0067Test.decs
#print axioms AV0067Test.total
