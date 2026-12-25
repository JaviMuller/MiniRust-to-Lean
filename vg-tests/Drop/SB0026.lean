import MiniRustStd.Drop.Enum

/-! The drop of a whole `Tree23<i64>` of SB-0026, `enum { Leaf, Node2(Box, i64, Box), Node3(Box, i64, Box, i64, Box) }`,
and of its `UpD`, `enum { Eq(Tree23), Uf(Tree23) }`: the drop glue
of enums. `SB0026.json` has the drop glue's functions of the problem's translation (`prune.py`). -/

open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV VariantV GoodV evalR boxPtrTy)
set_option maxRecDepth 100000

namespace DropTest

/-- A fact about the numbers of a layout. -/
local macro "minirust_num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

minirust_program SB0026 from "SB0026.json"
minirust_generic_library_in SB0026 from "SB0026.json" fn 4 is DropEnum023
minirust_generic_library_in SB0026 from "SB0026.json" fn 7 is DropBox
minirust_generic_library_in SB0026 from "SB0026.json" fn 20 is DropEnum11

inductive Tree
  | leaf
  | node2 (l : Tree) (a : Int) (r : Tree)
  | node3 (l : Tree) (a : Int) (m : Tree) (b : Int) (r : Tree)

abbrev kidTy : Ty := .Ptr (boxPtrTy 48 8)
abbrev i64Ty : Ty := .Int ⟨.Signed, 8⟩
abbrev intR (i : Int) : RepV := fun A => Rep.int ⟨.Signed, 8⟩ A i
abbrev boxOf (r : RepV) : RepV := fun A => Rep.box 48 8 evalR A r

def treeR : Tree → RepV
  | .leaf => VariantV 48 0 (u64Bytes 0).toList []
  | .node2 l a r => VariantV 48 0 (u64Bytes 1).toList [⟨16, kidTy, boxOf (treeR l)⟩, ⟨8, i64Ty, intR a⟩, ⟨24, kidTy, boxOf (treeR r)⟩]
  | .node3 l a m b r => VariantV 48 0 (u64Bytes 2).toList [⟨24, kidTy, boxOf (treeR l)⟩, ⟨8, i64Ty, intR a⟩,
      ⟨32, kidTy, boxOf (treeR m)⟩, ⟨16, i64Ty, intR b⟩, ⟨40, kidTy, boxOf (treeR r)⟩]

theorem intR_good (i : Int) : GoodV (intR i) := .of_good (Rep.pure_good _) i

theorem treeR_good : ∀ t, GoodV (treeR t)
  | .leaf => .variant (by simp)
  | .node2 l a r => by
    refine .variant ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.box (treeR_good l), intR_good a, .box (treeR_good r)⟩
  | .node3 l a m b r => by
    refine .variant ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.box (treeR_good l), intR_good a, .box (treeR_good m), intR_good b, .box (treeR_good r)⟩

variable (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

theorem box_drop (hfn : ∀ x ∈ SB0026.functions, ∃ q, FnAt fp x.1 q) {r : RepV} (h : DropsV o SB0026 gp fp vp ⟨4⟩ 48 r) :
    DropsV o SB0026 gp fp vp ⟨7⟩ 8 (boxOf r) :=
  DropsV.box SB0026.DropBox_body (DropBox.ptrs_of_fns SB0026.DropBox_body hfn) rfl (by minirust_num) (by minirust_num) h

/-- **The drop of a `Tree23`** kills the tree's allocations. -/
theorem tree_drop (hfn : ∀ x ∈ SB0026.functions, ∃ q, FnAt fp x.1 q) :
    ∀ t : Tree, DropsV o SB0026 gp fp vp ⟨4⟩ 48 (treeR t)
  | .leaf => DropsV.variant (t := 0) (xs := []) (glue_enum023_none SB0026.DropEnum023_body (DropEnum023.ptrs_of_fns SB0026.DropEnum023_body hfn) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) rfl rfl rfl (by simp)
  | .node2 l a r => by
    refine DropsV.variant (t := 1) (xs := [⟨⟨16, kidTy, boxOf (treeR l)⟩, some ⟨7⟩⟩, ⟨⟨8, i64Ty, intR a⟩, none⟩,
        ⟨⟨24, kidTy, boxOf (treeR r)⟩, some ⟨7⟩⟩])
      (glue_enum023_two SB0026.DropEnum023_body (DropEnum023.ptrs_of_fns SB0026.DropEnum023_body hfn) ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) rfl rfl rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨(GoodV.box (treeR_good l)).local_, box_drop _ _ _ _ hfn (tree_drop hfn l), by minirust_num, by minirust_num⟩,
      ⟨(intR_good a).local_, noIds_int⟩,
      ⟨(GoodV.box (treeR_good r)).local_, box_drop _ _ _ _ hfn (tree_drop hfn r), by minirust_num, by minirust_num⟩⟩
  | .node3 l a m b r => by
    refine DropsV.variant (t := 2) (xs := [⟨⟨24, kidTy, boxOf (treeR l)⟩, some ⟨7⟩⟩, ⟨⟨8, i64Ty, intR a⟩, none⟩,
        ⟨⟨32, kidTy, boxOf (treeR m)⟩, some ⟨7⟩⟩, ⟨⟨16, i64Ty, intR b⟩, none⟩, ⟨⟨40, kidTy, boxOf (treeR r)⟩, some ⟨7⟩⟩])
      (glue_enum023_three SB0026.DropEnum023_body (DropEnum023.ptrs_of_fns SB0026.DropEnum023_body hfn) ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) rfl rfl rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨(GoodV.box (treeR_good l)).local_, box_drop _ _ _ _ hfn (tree_drop hfn l), by minirust_num, by minirust_num⟩,
      ⟨(intR_good a).local_, noIds_int⟩,
      ⟨(GoodV.box (treeR_good m)).local_, box_drop _ _ _ _ hfn (tree_drop hfn m), by minirust_num, by minirust_num⟩,
      ⟨(intR_good b).local_, noIds_int⟩,
      ⟨(GoodV.box (treeR_good r)).local_, box_drop _ _ _ _ hfn (tree_drop hfn r), by minirust_num, by minirust_num⟩⟩

/-- The drop of an `UpD::Eq`, a tree at offset 8. -/
theorem upd_drop_eq (hfn : ∀ x ∈ SB0026.functions, ∃ q, FnAt fp x.1 q) (t : Tree) (τ : Ty) (hτ : τ.sizeN = 48) :
    DropsV o SB0026 gp fp vp ⟨20⟩ 56 (VariantV 56 0 (u64Bytes 0).toList [⟨8, τ, treeR t⟩]) := by
  refine DropsV.variant (t := 0) (xs := [⟨⟨8, τ, treeR t⟩, some ⟨4⟩⟩])
    (glue_enum11_fst SB0026.DropEnum11_body (DropEnum11.ptrs_of_fns SB0026.DropEnum11_body hfn)
      ⟨by decide, by decide, _, rfl⟩ (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) rfl rfl rfl ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact ⟨(treeR_good t).local_, by rw [hτ]; exact tree_drop _ _ _ _ hfn t, Nat.mod_self 8, by dsimp only; omega⟩

/-- The drop of an `UpD::Uf`, a tree at offset 8. -/
theorem upd_drop_uf (hfn : ∀ x ∈ SB0026.functions, ∃ q, FnAt fp x.1 q) (t : Tree) (τ : Ty) (hτ : τ.sizeN = 48) :
    DropsV o SB0026 gp fp vp ⟨20⟩ 56 (VariantV 56 0 (u64Bytes 1).toList [⟨8, τ, treeR t⟩]) := by
  refine DropsV.variant (t := 1) (xs := [⟨⟨8, τ, treeR t⟩, some ⟨4⟩⟩])
    (glue_enum11_snd SB0026.DropEnum11_body (DropEnum11.ptrs_of_fns SB0026.DropEnum11_body hfn)
      ⟨by decide, by decide, _, rfl⟩ (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) rfl rfl rfl ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact ⟨(treeR_good t).local_, by rw [hτ]; exact tree_drop _ _ _ _ hfn t, Nat.mod_self 8, by dsimp only; omega⟩

end DropTest
#print axioms DropTest.tree_drop
#print axioms DropTest.upd_drop_eq
#print axioms DropTest.upd_drop_uf
