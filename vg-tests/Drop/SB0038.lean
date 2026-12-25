import MiniRustStd.Drop.Owned

/-! The drop of a whole `Rope { data: Vec<char>, weight: usize, left, right: Option<Box<Rope>> }` of SB-0038: a node
with a `Vec` of plain elements and children; and of a pair of them. `SB0038.json` has the drop glue's functions of the problem's translation (`prune.py`). -/

open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV GoodV evalR boxPtrTy)
set_option maxRecDepth 100000

namespace DropTest

/-- A fact about the numbers of a layout. -/
local macro "minirust_num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

minirust_program SB0038 from "SB0038.json"
minirust_generic_library_in SB0038 from "SB0038.json" fn 29 is DropFields3
minirust_generic_library_in SB0038 from "SB0038.json" fn 14 is DropOptBox
minirust_generic_library_in SB0038 from "SB0038.json" fn 17 is DropBox
minirust_generic_library_in SB0038 from "SB0038.json" fn 16 is DropVec
minirust_generic_library_in SB0038 from "SB0038.json" fn 65 is DropSliceNop
minirust_generic_library_in SB0038 from "SB0038.json" fn 4 is DropFields2

/-- `Option<Box<Rope>>`. -/
inductive Rope
  | none
  | node (data : List Int) (weight : Int) (left right : Rope)

abbrev charR : Rep Int := Rep.int ⟨.Unsigned, 4⟩
abbrev wR (w : Int) : RepV := fun A => Rep.int ⟨.Unsigned, 8⟩ A w
abbrev wTy : Ty := .Int ⟨.Unsigned, 8⟩
abbrev kidTy : Ty := .Ptr (boxPtrTy 48 8)
abbrev vecTy : Ty := .Tuple [] ⟨24, 8, .none⟩ .none

def ropeR : Rope → RepV
  | .none => fun _ ids bs => ids = [] ∧ bs = optPtrBytes .none
  | .node v w l r => fun A => Rep.box 48 8 evalR A
      (StructV 48 [⟨0, vecTy, fun A => Rep.vec 4 4 charR A v⟩, ⟨24, wTy, wR w⟩, ⟨32, kidTy, ropeR l⟩, ⟨40, kidTy, ropeR r⟩])

theorem ropeR_good : ∀ t, GoodV (ropeR t)
  | .none => goodV_none
  | .node v w l r => by
    rw [ropeR]
    refine .box (.struct ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.of_good (Rep.vec_good (Rep.pure_good _)) v, .of_good (Rep.pure_good _) w, ropeR_good l, ropeR_good r⟩

variable (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The drop of an `Option<Box<Rope>>`** kills the rope's allocations. -/
theorem rope_drop (hfn : ∀ x ∈ SB0038.functions, ∃ q, FnAt fp x.1 q) :
    ∀ t : Rope, DropsV o SB0038 gp fp vp ⟨14⟩ 8 (ropeR t)
  | .none => DropsV.optBox_none SB0038.DropOptBox_body (DropOptBox.ptrs_of_fns SB0038.DropOptBox_body hfn)
  | .node v w l r => by
    have hv : DropsV o SB0038 gp fp vp ⟨16⟩ 24 (fun A => Rep.vec 4 4 charR A v) :=
      DropsV.vec SB0038.DropVec_body (DropVec.ptrs_of_fns SB0038.DropVec_body hfn) (by minirust_num) (by minirust_num) (by minirust_num)
        (DropsSliceV.nop SB0038.DropSliceNop_body (DropSliceNop.ptrs_of_fns SB0038.DropSliceNop_body hfn) rfl (by minirust_num)
          (by minirust_num) (by minirust_num) fun _ _ => noIds_int)
    have hn : DropsV o SB0038 gp fp vp ⟨29⟩ 48 (StructV 48 [⟨0, vecTy, fun A => Rep.vec 4 4 charR A v⟩,
        ⟨24, wTy, wR w⟩, ⟨32, kidTy, ropeR l⟩, ⟨40, kidTy, ropeR r⟩]) := by
      refine DropsV.struct (xs := [⟨⟨0, vecTy, _⟩, some ⟨16⟩⟩, ⟨⟨24, wTy, wR w⟩, none⟩, ⟨⟨32, kidTy, ropeR l⟩, some ⟨14⟩⟩,
        ⟨⟨40, kidTy, ropeR r⟩, some ⟨14⟩⟩])
        (glue_fields3 SB0038.DropFields3_body (DropFields3.ptrs_of_fns SB0038.DropFields3_body hfn)
          ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩
          (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨(GoodV.of_good (Rep.vec_good (Rep.pure_good _)) v).local_, hv, by minirust_num, by minirust_num⟩,
        ⟨(show GoodV (wR w) from .of_good (Rep.pure_good _) w).local_, noIds_int⟩,
        ⟨(ropeR_good l).local_, rope_drop hfn l, by minirust_num, by minirust_num⟩,
        ⟨(ropeR_good r).local_, rope_drop hfn r, by minirust_num, by minirust_num⟩⟩
    rw [ropeR]
    exact DropsV.optBox_some SB0038.DropOptBox_body (DropOptBox.ptrs_of_fns SB0038.DropOptBox_body hfn) (by minirust_num)
      (DropsV.box SB0038.DropBox_body (DropBox.ptrs_of_fns SB0038.DropBox_body hfn) rfl (by minirust_num) (by minirust_num) hn)

/-- The drop of an `(Option<Box<Rope>>, Option<Box<Rope>>)`, the result of the problem's `split`. -/
theorem pair_drop (hfn : ∀ x ∈ SB0038.functions, ∃ q, FnAt fp x.1 q) (l r : Rope) :
    DropsV o SB0038 gp fp vp ⟨4⟩ 16 (StructV 16 [⟨0, kidTy, ropeR l⟩, ⟨8, kidTy, ropeR r⟩]) := by
  refine DropsV.struct (xs := [⟨⟨0, kidTy, ropeR l⟩, some ⟨14⟩⟩, ⟨⟨8, kidTy, ropeR r⟩, some ⟨14⟩⟩])
    (glue_fields2 SB0038.DropFields2_body (DropFields2.ptrs_of_fns SB0038.DropFields2_body hfn)
      ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨(ropeR_good l).local_, rope_drop _ _ _ _ hfn l, by minirust_num, by minirust_num⟩,
    ⟨(ropeR_good r).local_, rope_drop _ _ _ _ hfn r, by minirust_num, by minirust_num⟩⟩

end DropTest
#print axioms DropTest.rope_drop
#print axioms DropTest.pair_drop
