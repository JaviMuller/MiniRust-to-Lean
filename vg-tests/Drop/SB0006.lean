import MiniRustStd.Drop.Enum

/-! The drop of a whole `enum Tree { E(Color), Node(Color, Box<Tree>, i64, Box<Tree>) }` of SB-0006. `SB0006.json` has the drop glue's functions of the problem's translation (`prune.py`). -/

open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV VariantV GoodV evalR boxPtrTy)
set_option maxRecDepth 100000

namespace DropTest

/-- A fact about the numbers of a layout. -/
local macro "minirust_num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

minirust_program SB0006 from "SB0006.json"
minirust_generic_library_in SB0006 from "SB0006.json" fn 4 is DropEnum02
minirust_generic_library_in SB0006 from "SB0006.json" fn 7 is DropBox

/-- The color of either variant as its byte. -/
inductive Tree
  | e (c : Int)
  | node (c : Int) (l : Tree) (v : Int) (r : Tree)

abbrev kidTy : Ty := .Ptr (boxPtrTy 32 8)
abbrev colTy : Ty := .Int ⟨.Unsigned, 1⟩
abbrev i64Ty : Ty := .Int ⟨.Signed, 8⟩
abbrev intR (it : IntType) (i : Int) : RepV := fun A => Rep.int it A i
abbrev boxOf (r : RepV) : RepV := fun A => Rep.box 32 8 evalR A r

def treeR : Tree → RepV
  | .e c => VariantV 32 0 [.Init 0 none] [⟨1, colTy, intR ⟨.Unsigned, 1⟩ c⟩]
  | .node c l v r => VariantV 32 0 [.Init 1 none] [⟨1, colTy, intR ⟨.Unsigned, 1⟩ c⟩, ⟨16, kidTy, boxOf (treeR l)⟩,
      ⟨8, i64Ty, intR ⟨.Signed, 8⟩ v⟩, ⟨24, kidTy, boxOf (treeR r)⟩]

theorem intR_good (it : IntType) (i : Int) : GoodV (intR it i) := .of_good (Rep.pure_good _) i

theorem treeR_good : ∀ t, GoodV (treeR t)
  | .e c => .variant (by simpa using intR_good _ c)
  | .node c l v r => by
    refine .variant ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨intR_good _ c, .box (treeR_good l), intR_good _ v, .box (treeR_good r)⟩

variable (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The drop of a `Tree`** kills the tree's allocations. -/
theorem tree_drop (hfn : ∀ x ∈ SB0006.functions, ∃ q, FnAt fp x.1 q) :
    ∀ t : Tree, DropsV o SB0006 gp fp vp ⟨4⟩ 32 (treeR t)
  | .e c => DropsV.variant (t := 0) (xs := [⟨⟨1, colTy, intR _ c⟩, none⟩])
      (glue_enum02_none SB0006.DropEnum02_body (DropEnum02.ptrs_of_fns SB0006.DropEnum02_body hfn) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) rfl rfl rfl
      (by simp only [List.mem_singleton, forall_eq]; exact ⟨(intR_good _ c).local_, noIds_int⟩)
  | .node c l v r => by
    have hb := fun t => DropsV.box (o := o) (gp := gp) (vp := vp) (r := treeR t)
      SB0006.DropBox_body (DropBox.ptrs_of_fns SB0006.DropBox_body hfn) rfl (by minirust_num) (by minirust_num)
    refine DropsV.variant (t := 1) (xs := [⟨⟨1, colTy, intR _ c⟩, none⟩, ⟨⟨16, kidTy, boxOf (treeR l)⟩, some ⟨7⟩⟩,
        ⟨⟨8, i64Ty, intR _ v⟩, none⟩, ⟨⟨24, kidTy, boxOf (treeR r)⟩, some ⟨7⟩⟩])
      (glue_enum02_some SB0006.DropEnum02_body (DropEnum02.ptrs_of_fns SB0006.DropEnum02_body hfn) ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) rfl rfl rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨(intR_good _ c).local_, noIds_int⟩,
      ⟨(GoodV.box (treeR_good l)).local_, hb l (tree_drop hfn l), by minirust_num, by minirust_num⟩,
      ⟨(intR_good _ v).local_, noIds_int⟩,
      ⟨(GoodV.box (treeR_good r)).local_, hb r (tree_drop hfn r), by minirust_num, by minirust_num⟩⟩

end DropTest
#print axioms DropTest.tree_drop
