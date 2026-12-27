import SB0023.Clone
import SB0023.Program

/-!
# SB-0023: the clone in the translated program

`Tree::clone` is function 82 of `program.json`, `Vec::<Tree>::clone` function 14.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library_in program from "program.json" fn 82 is TreeClone
minirust_generic_library_in program from "program.json" fn 14 is VecCloneD
minirust_generic_library_in program from "program.json" fn 123 is ScalarClone

/- `i64::clone` is a second instance of `ScalarClone`; the program has one name per bundle, so its body is matched as a
bundle of its own and read as `ScalarClone`'s. -/
minirust_generic_library RootClone from "program.json" fn 124
minirust_generic_library_in program from "program.json" fn 124 is RootClone

/-- `i64::clone` in the program. -/
theorem rootClone_body : ScalarClone.Body program ⟨⟨124⟩⟩ i64Ty 8 := ⟨program.RootClone_body.1⟩

/-- **The clone of a tree and of a forest in the translated program of SB-0023.** -/
theorem clones_program (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) :
    (∀ t : Tr, t.Fits → RefCloneTo o program gp fp vp ⟨82⟩ treeTy 40 8 trR t) ∧
    ∀ ts : List Tr, CloneBytes (40 * ts.length) → (∀ t ∈ ts, t.Fits) → RefCloneTo o program gp fp vp ⟨14⟩ vecTy 24 8 forestR ts :=
  forest_clones o program gp fp vp _ program.TreeClone_body (TreeClone.ptrs_of_fns program.TreeClone_body hfn)
    _ program.VecCloneD_body (VecCloneD.ptrs_of_fns program.VecCloneD_body hfn) rfl rfl
    _ program.ScalarClone_body (ScalarClone.ptrs_of_fns program.ScalarClone_body hfn) rfl
    _ rootClone_body (ScalarClone.ptrs_of_fns rootClone_body hfn) rfl

end MiniRust.VGTest.SB0023

