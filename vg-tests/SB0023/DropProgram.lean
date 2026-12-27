import SB0023.Tree
import SB0023.Program
import MiniRustStd.Drop.Owned

/-!
# SB-0023: the drop of a tree and of a forest in the translated program

`drop_in_place::<Tree>` is function 16, `drop_in_place::<Vec<Tree>>` function 4: they kill the allocations of the tree or
the forest and change nothing else.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV GoodV evalR)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A fact about the numbers of a layout. -/
local macro "num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

minirust_generic_library_in program from "program.json" fn 16 is DropFields1
minirust_generic_library_in program from "program.json" fn 4 is DropVec
minirust_generic_library_in program from "program.json" fn 23 is DropSlice

variable (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- The drop of a `Vec<Tree>`, given that of its trees. -/
theorem vec_drop (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) {rs : List RepV}
    (h : ∀ r ∈ rs, GoodV r ∧ DropsV o program gp fp vp ⟨16⟩ 40 r) :
    DropsV o program gp fp vp ⟨4⟩ 24 (fun A => Rep.vec 40 8 evalR A rs) :=
  DropsV.vec program.DropVec_body (DropVec.ptrs_of_fns program.DropVec_body hfn) (by num) (by num) (by num)
    (DropsSliceV.glue program.DropSlice_body (DropSlice.ptrs_of_fns program.DropSlice_body hfn) rfl (by num)
      (by num) fun r hr => ⟨(h r hr).1.local_, (h r hr).2⟩)

mutual
/-- **The drop of a tree.** -/
theorem tree_drop (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) :
    ∀ t : Tr, DropsV o program gp fp vp ⟨16⟩ 40 (trV t)
  | .node r x ts => by
    have hv := vec_drop o gp fp vp hfn (rs := trVs ts) fun r hr => ⟨trVs_good ts r hr, trees_drop hfn ts r hr⟩
    rw [trV]
    refine DropsV.struct (xs := [⟨⟨24, u64Ty, uR r⟩, none⟩, ⟨⟨32, i64Ty, iR x⟩, none⟩, ⟨⟨0, vecTy, _⟩, some ⟨4⟩⟩])
      (glue_fields1 program.DropFields1_body (DropFields1.ptrs_of_fns program.DropFields1_body hfn)
        ⟨by decide, by decide, _, rfl⟩ (by num) (by num) (by num)) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨(show GoodV (uR r) from .of_good (Rep.pure_good _) _).local_, noIds_int⟩,
      ⟨(show GoodV (iR x) from .of_good (Rep.pure_good _) _).local_, noIds_int⟩,
      ⟨(GoodV.vec (trVs_good ts)).local_, hv, by num, by num⟩⟩
theorem trees_drop (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) :
    ∀ ts : List Tr, ∀ r ∈ trVs ts, DropsV o program gp fp vp ⟨16⟩ 40 r
  | [] => by simp [trVs]
  | t :: ts => by
    simp only [trVs, List.mem_cons, forall_eq_or_imp]
    exact ⟨tree_drop hfn t, trees_drop hfn ts⟩
end

/-- **The drop of a forest.** -/
theorem forest_drop (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) (ts : List Tr) :
    DropsV o program gp fp vp ⟨4⟩ 24 (fun A => forestR A ts) := by
  have h := vec_drop o gp fp vp hfn (rs := trVs ts) fun r hr => ⟨trVs_good ts r hr, trees_drop o gp fp vp hfn ts r hr⟩
  rwa [trVs_eq, Entry.evalR_vec] at h

end MiniRust.VGTest.SB0023

