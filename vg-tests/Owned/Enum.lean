import Problems.SB0026.Problem
import Problems.SB0026.rust.Impl
import Problems.SB0034.Problem
import Problems.SB0034.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the owned layouts (plan C6): the recursive enums, with a tag of their own (SB-0026, `Tree23<i64>`) and with
the tag in a `Box` field's niche (SB-0034, `Tree<i64>`): what the encoder places and what the decoder reads. -/

open VG VG.Rust
open MiniRust (Rep)
open MiniRust.Entry (SafePtr RepV StructV VariantV GoodV headL boxPtrTy encodeInt_u64)
set_option maxRecDepth 100000

namespace SB0026Test
open Problems.SB0026 Problems.SB0026.rust
minirust_types tt from "SB0026.json"

abbrev T : String := "translation::Tree23<i64>"
abbrev BT : String := "std::boxed::Box<translation::Tree23<i64>>"
abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev ptr : MiniRust.PtrType := boxPtrTy 48 8
abbrev u64 : MiniRust.IntType := ⟨.Unsigned, 8⟩

/-- `enum Tree23 { Leaf, Node2(Box, i64, Box), Node3(Box, i64, Box, i64, Box) }`. -/
abbrev treeTy : MiniRust.Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 48 8) none) [(0, (u64, 0))]),
         (1, .mk (.Tuple [(16, .Ptr ptr), (8, i64), (24, .Ptr ptr)] (headL 48 8) none) [(0, (u64, 1))]),
         (2, .mk (.Tuple [(24, .Ptr ptr), (8, i64), (32, .Ptr ptr), (16, i64), (40, .Ptr ptr)] (headL 48 8) none) [(0, (u64, 2))])]
    ⟨.Signed, 8⟩ (.Branch 0 u64 .Invalid [((0, 1), .Known 0), ((1, 2), .Known 1), ((2, 3), .Known 2)]) 48 8

example : (tt.get? T).map (·.ty) = some treeTy := rfl

abbrev boxOf (r : RepV) : RepV := fun A => Rep.box 48 8 MiniRust.Entry.evalR A r
abbrev intR (i : Int) : RepV := fun A => Rep.int ⟨.Signed, 8⟩ A i
abbrev kidF (off : Nat) (r : RepV) (v : Val) (pl : Pl) : FE := ⟨⟨"", .box .self, "", BT, off, .Ptr ptr, boxOf r, v⟩, Pl.boxed treeTy pl⟩
abbrev intF (off : Nat) (i : Int) : FE := ⟨⟨"", .int .i64, "", "i64", off, i64, intR i, .int i⟩, Pl.leaf (.int i)⟩

/-- Positional fields, named `0`, `1`, …. -/
abbrev named : List FE → List FE := fun gs => gs.zipIdx.map fun x => { x.1 with g := toString x.2 }

def treeR : Tree23 → RepV
  | .Leaf => VariantV 48 0 (MiniRust.u64Bytes 0).toList []
  | .Node2 l a r => VariantV 48 0 (MiniRust.u64Bytes 1).toList [⟨16, .Ptr ptr, boxOf (treeR l)⟩, ⟨8, i64, intR a⟩, ⟨24, .Ptr ptr, boxOf (treeR r)⟩]
  | .Node3 l a m b r => VariantV 48 0 (MiniRust.u64Bytes 2).toList [⟨24, .Ptr ptr, boxOf (treeR l)⟩, ⟨8, i64, intR a⟩, ⟨32, .Ptr ptr, boxOf (treeR m)⟩,
      ⟨16, i64, intR b⟩, ⟨40, .Ptr ptr, boxOf (treeR r)⟩]

def treePl : Tree23 → Pl
  | .Leaf => (Pl.fields []).variant 0
  | .Node2 l a r => (Pl.fields [kidF 16 (treeR l) .unit (treePl l), intF 8 a, kidF 24 (treeR r) .unit (treePl r)]).variant 1
  | .Node3 l a m b r => (Pl.fields [kidF 24 (treeR l) .unit (treePl l), intF 8 a, kidF 32 (treeR m) .unit (treePl m), intF 16 b,
      kidF 40 (treeR r) .unit (treePl r)]).variant 2

/-- Every integer of a tree is an `i64`. -/
def Fits : Tree23 → Prop
  | .Leaf => True
  | .Node2 l a r => Fits l ∧ IntTy.i64.Fits a ∧ Fits r
  | .Node3 l a m b r => Fits l ∧ IntTy.i64.Fits a ∧ Fits m ∧ IntTy.i64.Fits b ∧ Fits r

theorem safe : SafePtr ptr treeTy.sizeN 8 := MiniRust.Entry.safePtr_box 48 8

theorem encs_kid {t : Tree23} (h : ∀ o, Encs tt 0 o tree T treeTy (treeR t) (Tree23.toV t) (treePl t)) :
    Encs tt 2 (some tree) (.box .self) BT (.Ptr ptr) (boxOf (treeR t)) (Tree23.toV t) (Pl.boxed treeTy (treePl t)) :=
  encs_box safe rfl (by decide +kernel) rfl rfl rfl rfl (encs_self rfl (h _))

theorem encs_key {a : Int} (h : IntTy.i64.Fits a) : Encs tt 2 (some tree) (.int .i64) "i64" i64 (intR a) (.int a) (Pl.leaf (.int a)) :=
  (encs_int h).mono (by decide)

theorem encs : ∀ (t : Tree23) (o : Ctx), Fits t → Encs tt 0 o tree T treeTy (treeR t) (Tree23.toV t) (treePl t)
  | .Leaf, o, _ => by
    rw [treeR, treePl, Tree23.toV]
    exact encs_enum (k := 0) (d := 0) (gs := []) (good_tagged (gs := []) (t := 0) (head := headL 48 8) rfl rfl (encodeInt_u64 (by decide) (by decide)) (by simp)
      (by decide +kernel)) (n := 0) (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by decide +kernel) (by simp)
  | .Node2 l a r, o, h => by
    rw [Fits] at h
    rw [treeR, treePl, Tree23.toV]
    let gs : List FE := [{ kidF 16 (treeR l) (Tree23.toV l) (treePl l) with g := "0" }, { intF 8 a with g := "1" },
      { kidF 24 (treeR r) (Tree23.toV r) (treePl r) with g := "2" }]
    have hg : ∀ g ∈ gs, Encs tt 2 (some tree) g.l g.ty g.τ g.r g.v g.pl := by
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨encs_kid fun o => encs l o h.1, encs_key h.2.1, encs_kid fun o => encs r o h.2.2⟩
    exact encs_enum (k := 1) (d := 1) (gs := gs) (good_tagged (head := headL 48 8) rfl rfl (encodeInt_u64 (by decide) (by decide))
      (fun g h => (hg g h).good) (by shape [gs])) (n := 2) (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by shape [gs]) hg
  | .Node3 l a m b r, o, h => by
    rw [Fits] at h
    rw [treeR, treePl, Tree23.toV]
    let gs : List FE := [{ kidF 24 (treeR l) (Tree23.toV l) (treePl l) with g := "0" }, { intF 8 a with g := "1" },
      { kidF 32 (treeR m) (Tree23.toV m) (treePl m) with g := "2" }, { intF 16 b with g := "3" },
      { kidF 40 (treeR r) (Tree23.toV r) (treePl r) with g := "4" }]
    have hg : ∀ g ∈ gs, Encs tt 2 (some tree) g.l g.ty g.τ g.r g.v g.pl := by
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨encs_kid fun o => encs l o h.1, encs_key h.2.1, encs_kid fun o => encs m o h.2.2.1, encs_key h.2.2.2.1,
        encs_kid fun o => encs r o h.2.2.2.2⟩
    exact encs_enum (k := 2) (d := 2) (gs := gs) (good_tagged (head := headL 48 8) rfl rfl (encodeInt_u64 (by decide) (by decide))
      (fun g h => (hg g h).good) (by shape [gs])) (n := 2) (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by shape [gs]) hg

/-! Reading a tree back -/

theorem decs_kid {t : Tree23} (h : ∀ o, Decs tt 4 o tree T treeTy (treeR t) (Tree23.toV t)) :
    Decs tt 1 (some tree) (.box .self) BT (.Ptr ptr) (boxOf (treeR t)) (Tree23.toV t) :=
  decs_box (n := 5) safe rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl (by decide) (decs_self (by decide +kernel) rfl (h _))

theorem decs_key (a : Int) : Decs tt 1 (some tree) (.int .i64) "i64" i64 (intR a) (.int a) := decs_int .i64 a (by decide +kernel)

theorem decs : ∀ (t : Tree23) (o : Ctx), Decs tt 4 o tree T treeTy (treeR t) (Tree23.toV t)
  | .Leaf, o => by
    rw [treeR, Tree23.toV]
    exact (decs_enum (k := 0) (d := 0) (gs := []) (head := headL 48 8) (n := 0) rfl rfl
      (tagOk_tagged (t := 0) (by decide) (encodeInt_u64 (by decide) (by decide)) rfl) (by decide +kernel) rfl rfl rfl rfl (by decide +kernel)
      (by simp)).mono (by decide)
  | .Node2 l a r, o => by
    rw [treeR, Tree23.toV]
    let gs : List FD := [{ kidF 16 (treeR l) (Tree23.toV l) (treePl l) with g := "0" }, { intF 8 a with g := "1" },
      { kidF 24 (treeR r) (Tree23.toV r) (treePl r) with g := "2" }]
    have hg : ∀ g ∈ gs, Decs tt 1 (some tree) g.l g.ty g.τ g.r g.v := by
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨decs_kid fun o => decs l o, decs_key a, decs_kid fun o => decs r o⟩
    exact (decs_enum (k := 1) (d := 1) (gs := gs) (head := headL 48 8) (n := 1) rfl rfl
      (tagOk_tagged (t := 1) (by decide) (encodeInt_u64 (by decide) (by decide)) rfl) (by decide +kernel) rfl rfl rfl rfl (by shape [gs]) hg).mono (by decide)
  | .Node3 l a m b r, o => by
    rw [treeR, Tree23.toV]
    let gs : List FD := [{ kidF 24 (treeR l) (Tree23.toV l) (treePl l) with g := "0" }, { intF 8 a with g := "1" },
      { kidF 32 (treeR m) (Tree23.toV m) (treePl m) with g := "2" }, { intF 16 b with g := "3" },
      { kidF 40 (treeR r) (Tree23.toV r) (treePl r) with g := "4" }]
    have hg : ∀ g ∈ gs, Decs tt 1 (some tree) g.l g.ty g.τ g.r g.v := by
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨decs_kid fun o => decs l o, decs_key a, decs_kid fun o => decs m o, decs_key b, decs_kid fun o => decs r o⟩
    exact (decs_enum (k := 2) (d := 2) (gs := gs) (head := headL 48 8) (n := 1) rfl rfl
      (tagOk_tagged (t := 2) (by decide) (encodeInt_u64 (by decide) (by decide)) rfl) (by decide +kernel) rfl rfl rfl rfl (by shape [gs]) hg).mono (by decide)

end SB0026Test

namespace SB0034Test
open Problems.SB0034.rust
minirust_types tt from "SB0034.json"

abbrev T : String := "translation::Tree<i64>"
abbrev BT : String := "std::boxed::Box<translation::Tree<i64>>"
abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev ptr : MiniRust.PtrType := boxPtrTy 24 8

/-- `enum Tree { Empty, Node(Box, i64, Box) }`, `Empty` the null pointer in the first `Box`'s place. -/
abbrev treeTy : MiniRust.Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 24 8) none) [(0, (⟨.Unsigned, 8⟩, 0))]),
         (1, .mk (.Tuple [(0, .Ptr ptr), (16, i64), (8, .Ptr ptr)] (headL 24 8) none) [])]
    ⟨.Signed, 8⟩ (.Branch 0 ⟨.Unsigned, 8⟩ (.Known 1) [((0, 1), .Known 0)]) 24 8

example : (tt.get? T).map (·.ty) = some treeTy := rfl
theorem safe : SafePtr ptr treeTy.sizeN 8 := MiniRust.Entry.safePtr_box 24 8

/-- The bytes of `Node(l, a, r)`, its children's predicates `l` and `r`. -/
abbrev nodeR (l : RepV) (a : Int) (r : RepV) : RepV := StructV 24 [⟨0, .Ptr ptr, fun A => Rep.box 24 8 MiniRust.Entry.evalR A l⟩,
  ⟨16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A a⟩, ⟨8, .Ptr ptr, fun A => Rep.box 24 8 MiniRust.Entry.evalR A r⟩]

/-- A node from its children: the step of the induction on the tree. -/
theorem encs_node {l r : RepV} {vl vr : Val} {pl pr : Pl} {a : Int} (ha : IntTy.i64.Fits a)
    (hl : Encs tt 0 (some (binding.params[0].layout)) (binding.params[0].layout) T treeTy l vl pl)
    (hr : Encs tt 0 (some (binding.params[0].layout)) (binding.params[0].layout) T treeTy r vr pr) (o : Ctx) :
    ∃ p, Encs tt 0 o (binding.params[0].layout) T treeTy (nodeR l a r) (.ctor 1 [vl, .int a, vr]) p := by
  let gs : List FE := [⟨⟨"", .box .self, "0", BT, 0, .Ptr ptr, fun A => Rep.box 24 8 MiniRust.Entry.evalR A l, vl⟩, Pl.boxed treeTy pl⟩,
    ⟨⟨"", .int .i64, "1", "i64", 16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A a, .int a⟩, Pl.leaf (.int a)⟩,
    ⟨⟨"", .box .self, "2", BT, 8, .Ptr ptr, fun A => Rep.box 24 8 MiniRust.Entry.evalR A r, vr⟩, Pl.boxed treeTy pr⟩]
  have hg : ∀ g ∈ gs, Encs tt 2 (some (binding.params[0].layout)) g.l g.ty g.τ g.r g.v g.pl := by
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨encs_box safe rfl (by decide +kernel) rfl rfl rfl rfl (encs_self rfl hl), (encs_int ha).mono (by decide),
      encs_box safe rfl (by decide +kernel) rfl rfl rfl rfl (encs_self rfl hr)⟩
  exact ⟨_, encs_enum (k := 1) (d := 1) (gs := gs) (good_niche rfl rfl (good_struct (head := headL 24 8) (fun g h => (hg g h).good) (by shape [gs])))
    (n := 2) (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by shape [gs]) hg⟩

theorem decs_node {l r : RepV} {vl vr : Val} {a : Int}
    (hl : Decs tt 4 (some (binding.params[0].layout)) (binding.params[0].layout) T treeTy l vl)
    (hr : Decs tt 4 (some (binding.params[0].layout)) (binding.params[0].layout) T treeTy r vr) (o : Ctx) :
    Decs tt 4 o (binding.params[0].layout) T treeTy (nodeR l a r) (.ctor 1 [vl, .int a, vr]) := by
  let gs : List FD := [⟨"", .box .self, "0", BT, 0, .Ptr ptr, fun A => Rep.box 24 8 MiniRust.Entry.evalR A l, vl⟩,
    ⟨"", .int .i64, "1", "i64", 16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A a, .int a⟩,
    ⟨"", .box .self, "2", BT, 8, .Ptr ptr, fun A => Rep.box 24 8 MiniRust.Entry.evalR A r, vr⟩]
  have hg : ∀ g ∈ gs, Decs tt 1 (some (binding.params[0].layout)) g.l g.ty g.τ g.r g.v := by
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨decs_box (n := 5) safe rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl (by decide) (decs_self (by decide +kernel) rfl hl),
      decs_int .i64 a (by decide +kernel),
      decs_box (n := 5) safe rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl (by decide) (decs_self (by decide +kernel) rfl hr)⟩
  exact (decs_enum (k := 1) (d := 1) (gs := gs) (head := headL 24 8) (n := 1) rfl rfl
    (tagOk_niche (P := fun t => 0 < t) (hasTag_struct (o := 0) (f := ⟨0, .Ptr ptr, fun A => Rep.box 24 8 MiniRust.Entry.evalR A l⟩)
      List.mem_cons_self hasTag_box (show 0 + 8 ≤ (MiniRust.Ty.Ptr ptr).sizeN by decide))
      fun t h => branchAt_fallback (by simp; omega)) (by decide +kernel) rfl rfl rfl rfl (by shape [gs]) hg).mono (by decide)

end SB0034Test
#print axioms SB0026Test.encs
#print axioms SB0026Test.decs
#print axioms SB0034Test.encs_node
#print axioms SB0034Test.decs_node
