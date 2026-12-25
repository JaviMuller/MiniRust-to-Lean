import MiniRustStd.Drop.Owned

/-! The drop of a whole `Rope { left, right: Option<Box<Rope>>, value: Vec<u8> }` of SB-0002: a node with children and a
`Vec` of plain elements. `SB0002.json` has the drop glue's functions of the problem's translation (`prune.py`). -/

open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV GoodV evalR boxPtrTy)
set_option maxRecDepth 100000

namespace DropTest

/-- A fact about the numbers of a layout. -/
local macro "minirust_num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

minirust_program SB0002 from "SB0002.json"
minirust_generic_library_in SB0002 from "SB0002.json" fn 4 is DropFields3
minirust_generic_library_in SB0002 from "SB0002.json" fn 8 is DropOptBox
minirust_generic_library_in SB0002 from "SB0002.json" fn 19 is DropBox
minirust_generic_library_in SB0002 from "SB0002.json" fn 9 is DropVec
minirust_generic_library_in SB0002 from "SB0002.json" fn 43 is DropSliceNop

/-- `Option<Box<Rope>>`. -/
inductive Rope
  | none
  | node (left right : Rope) (value : List Int)

abbrev byteR : Rep Int := Rep.int ⟨.Unsigned, 1⟩
abbrev kidTy : Ty := .Ptr (boxPtrTy 48 8)
abbrev vecTy : Ty := .Tuple [] ⟨24, 8, .none⟩ .none

def ropeR : Rope → RepV
  | .none => fun _ ids bs => ids = [] ∧ bs = optPtrBytes .none
  | .node l r v => fun A => Rep.box 48 8 evalR A
      (StructV 48 [⟨24, kidTy, ropeR l⟩, ⟨32, kidTy, ropeR r⟩, ⟨0, vecTy, fun A => Rep.vec 1 1 byteR A v⟩])

theorem ropeR_good : ∀ t, GoodV (ropeR t)
  | .none => goodV_none
  | .node l r v => by
    rw [ropeR]
    refine .box (.struct ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ropeR_good l, ropeR_good r, .of_good (Rep.vec_good (Rep.pure_good _)) v⟩

variable (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The drop of an `Option<Box<Rope>>`** kills the rope's allocations. -/
theorem rope_drop (hfn : ∀ x ∈ SB0002.functions, ∃ q, FnAt fp x.1 q) :
    ∀ t : Rope, DropsV o SB0002 gp fp vp ⟨8⟩ 8 (ropeR t)
  | .none => DropsV.optBox_none SB0002.DropOptBox_body (DropOptBox.ptrs_of_fns SB0002.DropOptBox_body hfn)
  | .node l r v => by
    have hv : DropsV o SB0002 gp fp vp ⟨9⟩ 24 (fun A => Rep.vec 1 1 byteR A v) :=
      DropsV.vec SB0002.DropVec_body (DropVec.ptrs_of_fns SB0002.DropVec_body hfn) (by minirust_num) (by minirust_num) (by minirust_num)
        (DropsSliceV.nop SB0002.DropSliceNop_body (DropSliceNop.ptrs_of_fns SB0002.DropSliceNop_body hfn) rfl (by minirust_num)
          (by minirust_num) (by minirust_num) fun _ _ => noIds_int)
    have hn : DropsV o SB0002 gp fp vp ⟨4⟩ 48 (StructV 48 [⟨24, kidTy, ropeR l⟩, ⟨32, kidTy, ropeR r⟩,
        ⟨0, vecTy, fun A => Rep.vec 1 1 byteR A v⟩]) := by
      refine DropsV.struct (xs := [⟨⟨24, kidTy, ropeR l⟩, some ⟨8⟩⟩, ⟨⟨32, kidTy, ropeR r⟩, some ⟨8⟩⟩, ⟨⟨0, vecTy, _⟩, some ⟨9⟩⟩])
        (glue_fields3 SB0002.DropFields3_body (DropFields3.ptrs_of_fns SB0002.DropFields3_body hfn)
          ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩
          (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨(ropeR_good l).local_, rope_drop hfn l, by minirust_num, by minirust_num⟩,
        ⟨(ropeR_good r).local_, rope_drop hfn r, by minirust_num, by minirust_num⟩,
        ⟨(GoodV.of_good (Rep.vec_good (Rep.pure_good _)) v).local_, hv, by minirust_num, by minirust_num⟩⟩
    rw [ropeR]
    exact DropsV.optBox_some SB0002.DropOptBox_body (DropOptBox.ptrs_of_fns SB0002.DropOptBox_body hfn) (by minirust_num)
      (DropsV.box SB0002.DropBox_body (DropBox.ptrs_of_fns SB0002.DropBox_body hfn) rfl (by minirust_num) (by minirust_num) hn)

end DropTest
#print axioms DropTest.rope_drop
