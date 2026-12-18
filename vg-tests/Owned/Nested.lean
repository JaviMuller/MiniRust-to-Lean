import Problems.AV0070.Problem
import Problems.AV0070.rust.Impl
import Problems.LS0003.Problem
import Problems.LS0003.rust.Impl
import Problems.SV0005.Problem
import Problems.SV0005.rust.Impl
import Problems.SV0006.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the owned layouts (plan C6), arguments and results inside containers: AV-0070 (`&[Vec<usize>]`, a result
`Option<Vec<usize>>`), LS-0003 (`&mut [Node]` with `Option<usize>` fields), SV-0005 (`&mut Node` whose subtrees are the
wrapper struct `Tree { node: Option<Box<Node>> }`, with a field-less enum), SV-0006 (the node returned as `&mut Node`). -/

open VG VG.Rust
open MiniRust (Rep)
open MiniRust.Entry (SafePtr RepV StructV VariantV GoodV headL boxPtrTy optPtrTy encodeInt_u64 vecTy sizeAlign)
set_option maxRecDepth 100000

namespace AV0070Test
open Problems.AV0070 Problems.AV0070.rust
minirust_types tt from "AV0070.json"

abbrev u64 : MiniRust.Ty := .Int ⟨.Unsigned, 8⟩
abbrev V : String := "std::vec::Vec<usize>"
abbrev intR : Rep Int := Rep.int ⟨.Unsigned, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev vecR : Rep (List Int) := Rep.vec 8 8 intR
abbrev vecPl (xs : List Int) : Pl := Pl.vec u64 8 ((EE.of .int intR intPl xs).map (EE.it u64))
abbrev vecV (xs : List Int) : Val := .seq (xs.map .int)

def vt : VecTable tt V := vec_table
def ve : VecEnc vt := vec_enc

example : (tt.get? tt.ret).map (·.ty) = some optVecTy := rfl

theorem encs_row {xs : List Int} (h : ∀ i ∈ xs, IntTy.usize.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807) :
    Encs tt 0 none (.vec (.int .usize)) V vecTy (fun A => vecR A xs) (vecV xs) (vecPl xs) :=
  encs_vec_of (n := 0) ve (by decide) rfl rfl rfl (by decide) (by decide) hs fun i hi => encs_int (h i hi)

/-- The graph, a slice of `Vec`s: the argument matches the binding. -/
theorem arg_matches {g : List (List Int)} (h : ∀ xs ∈ g, (∀ i ∈ xs, IntTy.usize.Fits i) ∧ 8 * xs.length ≤ 9223372036854775807)
    (hs : 24 * g.length ≤ 9223372036854775807) {m : MiniRust.Mutability} {pt : MiniRust.PointeeInfo} (hl : pt.layout = .Slice 24 8)
    (hinh : pt.inhabited = true) :
    (seqArg tt 0 (.vec (.int .usize)) V vecTy false vecV vecR vecPl g
      (seq_good (m := m) hl hinh rfl (by decide) hs fun xs hx => encs_row (h xs hx).1 (h xs hx).2)).Matches tt "&[std::vec::Vec<usize>]"
        (binding.params[0]) (.seq (g.map vecV)) :=
  seqArg_matches rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) fun xs hx => encs_row (h xs hx).1 (h xs hx).2

/-- The result, `None`. -/
theorem decs_none' : Decs tt 1 none binding.ret tt.ret optVecTy noneVecR .none := decs_optionVec_none (by decide +kernel) rfl rfl rfl

/-- The result, `Some` of an order. -/
theorem decs_some' (xs : List Int) : Decs tt 2 none binding.ret tt.ret optVecTy (fun A => vecR A xs) (.some (vecV xs)) :=
  decs_optionVec_some (n := 1) (pf := ⟨"0", .vec (.int .usize), "0", V, 0, vecTy, _, vecV xs⟩) (by decide) (by decide +kernel) rfl rfl rfl rfl rfl rfl
    (decs_vec (n := 1) (r := intR) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide) fun i _ => decs_int .usize i (by decide +kernel))

end AV0070Test

namespace LS0003Test
open Problems.LS0003 Problems.LS0003.rust
minirust_types tt from "LS0003.json"

abbrev N : String := "translation::Node"
abbrev ON : String := "std::option::Option<usize>"
abbrev u64 : MiniRust.IntType := ⟨.Unsigned, 8⟩

/-- `Node { m: bool, l: Option<usize>, r: Option<usize> }`, as its three fields. -/
abbrev NodeV := Bool × Option Int × Option Int

abbrev fields (x : NodeV) : List FE :=
  [⟨⟨"m", .bool, "m", "bool", 32, .Bool, fun A => Rep.bool A x.1, .bool x.1⟩, Pl.leaf (.bool x.1)⟩,
   ⟨⟨"l", .option (.int .usize), "l", ON, 0, optWordTy u64, optWordR u64 x.2.1, optVal x.2.1⟩, optWordPl x.2.1⟩,
   ⟨⟨"r", .option (.int .usize), "r", ON, 16, optWordTy u64, optWordR u64 x.2.2, optVal x.2.2⟩, optWordPl x.2.2⟩]

abbrev nodeTy : MiniRust.Ty := .Tuple [(32, .Bool), (0, optWordTy u64), (16, optWordTy u64)] (headL 40 8) none
example : (tt.get? N).map (·.ty) = some nodeTy := rfl

abbrev nodeV (x : NodeV) : Val := .tuple [.bool x.1, optVal x.2.1, optVal x.2.2]
abbrev nodeR : Rep NodeV := fun A x => structR ((fields x).map FE.toFD) (headL 40 8) A
def Fits (x : NodeV) : Prop := (∀ i, x.2.1 = some i → IntTy.usize.Fits i) ∧ ∀ i, x.2.2 = some i → IntTy.usize.Fits i

theorem encs (x : NodeV) (h : Fits x) : Encs tt 0 none node N nodeTy (fun A => nodeR A x) (nodeV x) (Pl.fields (fields x)) := by
  refine encs_struct (n := 0) (gs := fields x) (head := headL 40 8) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) ?_
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨encs_bool, encs_optWord (w := .usize) (wt := "usize") _ h.1 rfl rfl rfl rfl rfl,
    encs_optWord (w := .usize) (wt := "usize") _ h.2 rfl rfl rfl rfl rfl⟩

theorem decs (x : NodeV) : Decs tt 3 none node N nodeTy (fun A => nodeR A x) (nodeV x) := by
  refine decs_struct (n := 2) (gs := (fields x).map FE.toFD) (head := headL 40 8) (by decide +kernel) rfl rfl (by shape [fields]) ?_
  simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨(decs_bool _ (ty := "bool") (by decide +kernel)).mono (by decide),
    decs_optWord (w := .usize) (wt := "usize") _ rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl,
    decs_optWord (w := .usize) (wt := "usize") _ rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl⟩

/-- The heap, `&mut [Node]`: the argument, and its final value `ys` from the cell's bytes `bs`. -/
theorem arg_matches {xs : List NodeV} (h : ∀ x ∈ xs, Fits x) (hs : 40 * xs.length ≤ 9223372036854775807) {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hl : pt.layout = .Slice 40 8) (hinh : pt.inhabited = true) :
    (seqArg tt 3 node N nodeTy true nodeV nodeR (fun x => Pl.fields (fields x)) xs
      (seq_good (m := m) hl hinh rfl (by decide) hs fun x hx => encs x (h x hx))).Matches tt "&mut [translation::Node]" (binding.params[0])
        (.seq (xs.map nodeV)) :=
  seqArg_matches rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) fun x hx => (encs x (h x hx)).mono (by decide)

theorem arg_final {xs ys : List NodeV} {ρ : MTy} {r : RepV} {h : (seqPl nodeTy nodeV nodeR (fun x => Pl.fields (fields x)) xs).Good ρ r} {a : After}
    {N' : Nat} {ids : List Nat} {bs : MiniRust.Bytes} (hlen : ys.length = xs.length) (hL : Left a N' 8 (fun A => Rep.seq 40 nodeR A ys) bs ids) :
    (seqArg tt 3 node N nodeTy true nodeV nodeR (fun x => Pl.fields (fields x)) xs h).Final a N' (.seq (ys.map nodeV)) ids :=
  seqArg_final hlen (fun y _ => decs y) rfl hL

end LS0003Test

namespace SV0005Test
open Problems.SV0005 Problems.SV0005.rust
minirust_types tt from "SV0005.json"

abbrev T : String := "translation::Tree<i64, i64>"
abbrev N : String := "translation::Node<i64, i64>"
abbrev ON : String := "std::option::Option<std::boxed::Box<translation::Node<i64, i64>>>"
abbrev C : String := "translation::Color"
abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev ptr : MiniRust.PtrType := boxPtrTy 40 8
abbrev u8 : MiniRust.IntType := ⟨.Unsigned, 1⟩

/-- `enum Color { Red, Black }`. -/
abbrev colorTy : MiniRust.Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 1 1) none) [(0, (u8, 0))]), (1, .mk (.Tuple [] (headL 1 1) none) [(0, (u8, 1))])]
    ⟨.Signed, 8⟩ (.Branch 0 u8 .Invalid [((0, 1), .Known 0), ((1, 2), .Known 1)]) 1 1
/-- `struct Tree { node: Option<Box<Node>> }`. -/
abbrev treeTy : MiniRust.Ty := .Tuple [(0, optPtrTy ptr)] (headL 8 8) none
/-- `struct Node { left: Tree, color: Color, key: i64, val: i64, right: Tree }`. -/
abbrev nodeTy : MiniRust.Ty := .Tuple [(0, treeTy), (32, colorTy), (8, i64), (16, i64), (24, treeTy)] (headL 40 8) none

example : (tt.get? C).map (·.ty) = some colorTy := rfl
example : (tt.get? T).map (·.ty) = some treeTy := rfl
example : (tt.get? N).map (·.ty) = some nodeTy := rfl

def colorR : Color → RepV
  | .red => VariantV 1 0 [.Init 0 none] []
  | .black => VariantV 1 0 [.Init 1 none] []
def colorPl : Color → Pl
  | .red => (Pl.fields []).variant 0
  | .black => (Pl.fields []).variant 1

theorem encs_color (c : Color) (o : Ctx) : Encs tt 0 o color C colorTy (colorR c) (Color.toV c) (colorPl c) := by
  cases c
  · exact encs_enum (k := 0) (d := 0) (gs := []) (n := 0) (good_tagged (gs := []) (t := 0) (head := headL 1 1) rfl rfl rfl (by simp) (by decide +kernel))
      (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by decide +kernel) (by simp)
  · exact encs_enum (k := 1) (d := 1) (gs := []) (n := 0) (good_tagged (gs := []) (t := 1) (head := headL 1 1) rfl rfl rfl (by simp) (by decide +kernel))
      (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by decide +kernel) (by simp)

theorem decs_color (c : Color) (o : Ctx) : Decs tt 1 o color C colorTy (colorR c) (Color.toV c) := by
  cases c
  · exact decs_enum (k := 0) (d := 0) (gs := []) (n := 0) (head := headL 1 1) rfl rfl (tagOk_tagged (t := 0) (by decide) rfl rfl) (by decide +kernel)
      rfl rfl rfl rfl (by decide +kernel) (by simp)
  · exact decs_enum (k := 1) (d := 1) (gs := []) (n := 0) (head := headL 1 1) rfl rfl (tagOk_tagged (t := 1) (by decide) rfl rfl) (by decide +kernel)
      rfl rfl rfl rfl (by decide +kernel) (by simp)

mutual
/-- The bytes of a subtree `Tree { node }`: the pointer, null for an empty one. -/
def treeR : Tree → RepV
  | .nil => StructV 8 [⟨0, optPtrTy ptr, noneBoxR⟩]
  | .node l c k v r => StructV 8 [⟨0, optPtrTy ptr, fun A => Rep.box 40 8 MiniRust.Entry.evalR A (StructV 40 [⟨0, treeTy, treeR l⟩,
      ⟨32, colorTy, colorR c⟩, ⟨8, i64, fun A => Rep.int ⟨.Signed, 8⟩ A k⟩, ⟨16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A v⟩, ⟨24, treeTy, treeR r⟩])⟩]
end

/-- The fields of a node, its subtrees' layout `lt`. -/
abbrev fields (lt : Layout) (l : Tree) (c : Color) (k v : Int) (r : Tree) (pl pr : Pl) : List FE :=
  [⟨⟨"left", lt, "left", T, 0, treeTy, treeR l, Tree.toV l⟩, pl⟩, ⟨⟨"color", color, "color", C, 32, colorTy, colorR c, Color.toV c⟩, colorPl c⟩,
   ⟨⟨"key", .int .i64, "key", "i64", 8, i64, fun A => Rep.int ⟨.Signed, 8⟩ A k, .int k⟩, Pl.leaf (.int k)⟩,
   ⟨⟨"val", .int .i64, "val", "i64", 16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A v, .int v⟩, Pl.leaf (.int v)⟩,
   ⟨⟨"right", lt, "right", T, 24, treeTy, treeR r, Tree.toV r⟩, pr⟩]

def Fits : Tree → Prop
  | .nil => True
  | .node l _ k v r => Fits l ∧ IntTy.i64.Fits k ∧ IntTy.i64.Fits v ∧ Fits r

theorem safe : SafePtr ptr nodeTy.sizeN 8 := MiniRust.Entry.safePtr_box 40 8
theorem size_lt : nodeTy.sizeN < 9223372036854775808 := by decide +kernel

theorem encs_tree : ∀ (t : Tree) (o : Ctx), Fits t → ∃ p, Encs tt 1 o tree T treeTy (treeR t) (Tree.toV t) p
  | .nil, o, _ => by
    rw [treeR, Tree.toV]
    exact ⟨_, encs_wrapped (n := 0) (vn := "Tree") (g := ⟨⟨"node", .unit, "node", ON, 0, optPtrTy ptr, noneBoxR, _⟩, _⟩) (head := headL 8 8) rfl rfl rfl (show MiniRust.Entry.FieldsOk 8 [(0, optPtrTy ptr)] by decide +kernel)
      (encs_optBox_none rfl rfl rfl)⟩
  | .node l c k v r, o, h => by
    rw [Fits] at h
    obtain ⟨pl, hl⟩ := encs_tree l (some tree) h.1
    obtain ⟨pr, hr⟩ := encs_tree r (some tree) h.2.2.2
    rw [treeR, Tree.toV]
    refine ⟨_, encs_wrapped (n := 0) (vn := "Tree") (g := ⟨⟨"node", .unit, "node", ON, 0, optPtrTy ptr, _, _⟩, _⟩) (head := headL 8 8) rfl rfl rfl (show MiniRust.Entry.FieldsOk 8 [(0, optPtrTy ptr)] by decide +kernel)
      (encs_optBox_some (n := 2) (gs := fields .self l c k v r pl pr) (head := headL 40 8) safe rfl size_lt (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by shape [fields]) (by shape [fields]) rfl ?_)⟩
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨encs_self rfl hl, (encs_color c _).mono (by decide), (encs_int h.2.1).mono (by decide), (encs_int h.2.2.1).mono (by decide), encs_self rfl hr⟩

theorem decs_tree : ∀ (t : Tree) (o : Ctx), Decs tt 2 o tree T treeTy (treeR t) (Tree.toV t)
  | .nil, o => by
    rw [treeR, Tree.toV]
    exact decs_wrapped (n := 1) (vn := "Tree") (g := ⟨"node", .unit, "node", ON, 0, optPtrTy ptr, noneBoxR, _⟩) (head := headL 8 8) (by decide +kernel) rfl rfl
      (decs_optBox_none (by decide +kernel) rfl rfl rfl)
  | .node l c k v r, o => by
    rw [treeR, Tree.toV]
    refine decs_wrapped (n := 1) (vn := "Tree") (g := ⟨"node", .unit, "node", ON, 0, optPtrTy ptr, _, _⟩) (head := headL 8 8) (by decide +kernel) rfl rfl
      (decs_optBox_some (ty := ON) (n := 3) (gs := (fields .self l c k v r (Pl.leaf (.int 0)) (Pl.leaf (.int 0))).map FE.toFD) (head := headL 40 8) safe rfl
        size_lt (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl (by shape [fields]) (by decide) rfl ?_)
    simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨decs_self (by decide +kernel) rfl (decs_tree l _), (decs_color c _).mono (by decide), (decs_int .i64 k (ty := "i64") (by decide +kernel)).mono (by decide),
      (decs_int .i64 v (ty := "i64") (by decide +kernel)).mono (by decide), decs_self (by decide +kernel) rfl (decs_tree r _)⟩

/-- The node the function changes in place. -/
theorem encs (l : Tree) (c : Color) (k v : Int) (r : Tree) (hl : Fits l) (hk : IntTy.i64.Fits k) (hv : IntTy.i64.Fits v) (hr : Fits r) :
    ∃ pl pr, Encs tt 0 none node N nodeTy (structR ((fields tree l c k v r pl pr).map FE.toFD) (headL 40 8))
      (.tuple [Tree.toV l, Color.toV c, .int k, .int v, Tree.toV r]) (Pl.fields (fields tree l c k v r pl pr)) := by
  obtain ⟨pl, h1⟩ := encs_tree l none hl
  obtain ⟨pr, h2⟩ := encs_tree r none hr
  refine ⟨pl, pr, encs_struct (n := 1) (gs := fields tree l c k v r pl pr) (head := headL 40 8) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) ?_⟩
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h1, (encs_color c _).mono (by decide), (encs_int hk).mono (by decide), (encs_int hv).mono (by decide), h2⟩

end SV0005Test

namespace SV0006Test
open Problems.SV0006.rust
minirust_types tt from "SV0006.json"

/-- The result, a `&mut Node` read through: from the reading of a node (`r`, as in SV-0005). -/
theorem decs_result {r : RepV} {v : Val} (h : Decs tt 3 none binding.ret "translation::Node<i64, i64>" SV0005Test.nodeTy r v) :
    ∃ τ, (tt.get? tt.ret).map (·.ty) = some τ ∧ Decs tt 4 none binding.ret tt.ret τ (refR 40 8 r) v :=
  ⟨_, rfl, decs_ref (MiniRust.Entry.safePtr_ref rfl rfl) rfl SV0005Test.size_lt (by decide +kernel) rfl rfl rfl rfl h⟩

end SV0006Test
#print axioms AV0070Test.arg_matches
#print axioms AV0070Test.decs_some'
#print axioms LS0003Test.arg_matches
#print axioms LS0003Test.arg_final
#print axioms SV0005Test.encs
#print axioms SV0005Test.decs_tree
#print axioms SV0006Test.decs_result
