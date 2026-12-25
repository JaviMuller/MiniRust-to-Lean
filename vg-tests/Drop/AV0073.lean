import MiniRustStd.Drop.Owned

/-! The drop of a whole `Node { is_end: bool, children: Vec<Option<Box<Node>>> }` of AV-0073 (a trie): the children in a
`Vec`, dropped by the loop of `drop_in_place::<[Option<Box<Node>>]>`. `AV0073.json` has the drop glue's functions of the
problem's translation (`prune.py`). -/

open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV GoodV evalR boxPtrTy)
set_option maxRecDepth 100000

namespace DropTest

/-- A fact about the numbers of a layout. -/
local macro "minirust_num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

minirust_program AV0073 from "AV0073.json"
minirust_generic_library_in AV0073 from "AV0073.json" fn 4 is DropOptBox
minirust_generic_library_in AV0073 from "AV0073.json" fn 6 is DropBox
minirust_generic_library_in AV0073 from "AV0073.json" fn 15 is DropFields1
minirust_generic_library_in AV0073 from "AV0073.json" fn 24 is DropVec
minirust_generic_library_in AV0073 from "AV0073.json" fn 53 is DropSlice

inductive Node
  | mk (isEnd : Bool) (children : List (Option Node))

abbrev vecTy : Ty := .Tuple [] ⟨24, 8, .none⟩ .none

mutual
def nodeR : Node → RepV
  | .mk b cs => StructV 32 [⟨24, .Bool, fun A => Rep.bool A b⟩, ⟨0, vecTy, fun A => Rep.vec 8 8 evalR A (kidsR cs)⟩]
def kidR : Option Node → RepV
  | none => fun _ ids bs => ids = [] ∧ bs = optPtrBytes none
  | some t => fun A => Rep.box 32 8 evalR A (nodeR t)
def kidsR : List (Option Node) → List RepV
  | [] => []
  | c :: cs => kidR c :: kidsR cs
end

mutual
theorem nodeR_good : ∀ t, GoodV (nodeR t)
  | .mk b cs => by
    rw [nodeR]
    refine .struct ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.of_good (Rep.pure_good _) b, .vec (kidsR_good cs)⟩
theorem kidR_good : ∀ c, GoodV (kidR c)
  | none => goodV_none
  | some t => .box (nodeR_good t)
theorem kidsR_good : ∀ cs, ∀ r ∈ kidsR cs, GoodV r
  | [] => by simp [kidsR]
  | c :: cs => by
    simp only [kidsR, List.mem_cons, forall_eq_or_imp]
    exact ⟨kidR_good c, kidsR_good cs⟩
end

variable (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

mutual
/-- **The drop of a `Node`** kills the allocations of the trie. -/
theorem node_drop (hfn : ∀ x ∈ AV0073.functions, ∃ q, FnAt fp x.1 q) :
    ∀ t : Node, DropsV o AV0073 gp fp vp ⟨15⟩ 32 (nodeR t)
  | .mk b cs => by
    have hv : DropsV o AV0073 gp fp vp ⟨24⟩ 24 (fun A => Rep.vec 8 8 evalR A (kidsR cs)) :=
      DropsV.vec AV0073.DropVec_body (DropVec.ptrs_of_fns AV0073.DropVec_body hfn) (by minirust_num) (by minirust_num) (by minirust_num)
        (DropsSliceV.glue AV0073.DropSlice_body (DropSlice.ptrs_of_fns AV0073.DropSlice_body hfn) rfl (by minirust_num)
          (by minirust_num) fun r hr => ⟨(kidsR_good cs r hr).local_, kids_drop hfn cs r hr⟩)
    rw [nodeR]
    refine DropsV.struct (xs := [⟨⟨24, .Bool, fun A => Rep.bool A b⟩, none⟩, ⟨⟨0, vecTy, _⟩, some ⟨24⟩⟩])
      (glue_fields1 AV0073.DropFields1_body (DropFields1.ptrs_of_fns AV0073.DropFields1_body hfn)
        ⟨by decide, by decide, _, rfl⟩ (by minirust_num) (by minirust_num) (by minirust_num)) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨(show GoodV (fun A => Rep.bool A b) from .of_good (Rep.pure_good _) b).local_, noIds_bool⟩,
      ⟨(GoodV.vec (kidsR_good cs)).local_, hv, by minirust_num, by minirust_num⟩⟩
theorem kid_drop (hfn : ∀ x ∈ AV0073.functions, ∃ q, FnAt fp x.1 q) :
    ∀ c : Option Node, DropsV o AV0073 gp fp vp ⟨4⟩ 8 (kidR c)
  | none => DropsV.optBox_none AV0073.DropOptBox_body (DropOptBox.ptrs_of_fns AV0073.DropOptBox_body hfn)
  | some t => DropsV.optBox_some AV0073.DropOptBox_body (DropOptBox.ptrs_of_fns AV0073.DropOptBox_body hfn) (by minirust_num)
      (DropsV.box AV0073.DropBox_body (DropBox.ptrs_of_fns AV0073.DropBox_body hfn) rfl (by minirust_num) (by minirust_num)
        (node_drop hfn t))
theorem kids_drop (hfn : ∀ x ∈ AV0073.functions, ∃ q, FnAt fp x.1 q) :
    ∀ cs : List (Option Node), ∀ r ∈ kidsR cs, DropsV o AV0073 gp fp vp ⟨4⟩ 8 r
  | [] => by simp [kidsR]
  | c :: cs => by
    simp only [kidsR, List.mem_cons, forall_eq_or_imp]
    exact ⟨kid_drop hfn c, kids_drop hfn cs⟩
end

end DropTest
#print axioms DropTest.node_drop
