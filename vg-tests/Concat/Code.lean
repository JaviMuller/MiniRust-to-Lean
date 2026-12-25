import MiniRustStd.Concat.Concat
import MiniRustTools.Bundles.Instance

/-! The code that `concat`'s summary asks for (`ConcatCode`) is the code of a real translation: the program of `src/MiniRustStd/rust/concat.rs` (`concat.json`: cut to these functions with `../Drop/prune.py`), for `[&[i64]]::concat`
and `[Vec<i64>]::concat`. Without an instance, a wrong number in `ConcatCode` would make the summary true but useless. -/

open MiniRust MiniRust.Library
set_option maxRecDepth 100000

namespace ConcatTest

minirust_program P from "concat.json"

minirust_generic_library_in P from "concat.json" fn 40 is SliceConcat as SSliceConcat
minirust_generic_library_in P from "concat.json" fn 71 is MapSum as SMapSum
minirust_generic_library_in P from "concat.json" fn 264 is MapFold as SMapFold
minirust_generic_library_in P from "concat.json" fn 382 is SliceFold as SSliceFold
minirust_generic_library_in P from "concat.json" fn 492 is MapFoldCall as SMapFoldCall
minirust_generic_library_in P from "concat.json" fn 580 is SumCall as SSumCall
minirust_generic_library_in P from "concat.json" fn 579 is ConcatLen as SConcatLen
minirust_generic_library_in P from "concat.json" fn 76 is ExtendFromSlice as SExtendFromSlice

minirust_generic_library_in P from "concat.json" fn 59 is SliceConcat as VSliceConcat
minirust_generic_library_in P from "concat.json" fn 129 is MapSum as VMapSum
minirust_generic_library_in P from "concat.json" fn 339 is MapFold as VMapFold
minirust_generic_library_in P from "concat.json" fn 471 is SliceFold as VSliceFold
minirust_generic_library_in P from "concat.json" fn 568 is MapFoldCall as VMapFoldCall
minirust_generic_library_in P from "concat.json" fn 633 is SumCall as VSumCall
minirust_generic_library_in P from "concat.json" fn 632 is ConcatLen as VConcatLen
minirust_generic_library_in P from "concat.json" fn 76 is ExtendFromSlice as VExtendFromSlice

/-- The code of `[&[i64]]::concat`. -/
theorem codeS {fp : Map FnName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :
    ∃ vt ptT M M2, ConcatCode P fp ⟨P.SSliceConcat_names, P.SMapSum_names, P.SMapFold_names, P.SSliceFold_names, P.SMapFoldCall_names, P.SSumCall_names, P.SConcatLen_names, P.SExtendFromSlice_names⟩ vt (.Int ⟨.Signed, 8⟩) ptT 16 8 8 M M2 :=
  ⟨_, _, _, _, {
    concat := P.SSliceConcat_body, concatP := SliceConcat.ptrs_of_fns P.SSliceConcat_body hfn,
    sum := P.SMapSum_body, sumP := MapSum.ptrs_of_fns P.SMapSum_body hfn,
    mapFold := P.SMapFold_body, mapFoldP := MapFold.ptrs_of_fns P.SMapFold_body hfn,
    fold := P.SSliceFold_body, foldP := SliceFold.ptrs_of_fns P.SSliceFold_body hfn,
    step := P.SMapFoldCall_body, stepP := MapFoldCall.ptrs_of_fns P.SMapFoldCall_body hfn,
    add := P.SSumCall_body, addP := SumCall.ptrs_of_fns P.SSumCall_body hfn,
    len := P.SConcatLen_body, lenP := ConcatLen.ptrs_of_fns P.SConcatLen_body hfn,
    extend := P.SExtendFromSlice_body, extendP := ExtendFromSlice.ptrs_of_fns P.SExtendFromSlice_body hfn,
    sumIs := rfl, mapFoldIs := rfl, foldIs := rfl, stepIs := rfl, addIs := rfl, lenIs := rfl, borrowIs := rfl, extendIs := rfl }⟩

/-- The code of `[Vec<i64>]::concat`. -/
theorem codeV {fp : Map FnName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :
    ∃ vt ptT M M2, ConcatCode P fp ⟨P.VSliceConcat_names, P.VMapSum_names, P.VMapFold_names, P.VSliceFold_names, P.VMapFoldCall_names, P.VSumCall_names, P.VConcatLen_names, P.VExtendFromSlice_names⟩ vt (.Int ⟨.Signed, 8⟩) ptT 24 8 8 M M2 :=
  ⟨_, _, _, _, {
    concat := P.VSliceConcat_body, concatP := SliceConcat.ptrs_of_fns P.VSliceConcat_body hfn,
    sum := P.VMapSum_body, sumP := MapSum.ptrs_of_fns P.VMapSum_body hfn,
    mapFold := P.VMapFold_body, mapFoldP := MapFold.ptrs_of_fns P.VMapFold_body hfn,
    fold := P.VSliceFold_body, foldP := SliceFold.ptrs_of_fns P.VSliceFold_body hfn,
    step := P.VMapFoldCall_body, stepP := MapFoldCall.ptrs_of_fns P.VMapFoldCall_body hfn,
    add := P.VSumCall_body, addP := SumCall.ptrs_of_fns P.VSumCall_body hfn,
    len := P.VConcatLen_body, lenP := ConcatLen.ptrs_of_fns P.VConcatLen_body hfn,
    extend := P.VExtendFromSlice_body, extendP := ExtendFromSlice.ptrs_of_fns P.VExtendFromSlice_body hfn,
    sumIs := rfl, mapFoldIs := rfl, foldIs := rfl, stepIs := rfl, addIs := rfl, lenIs := rfl, borrowIs := rfl, extendIs := rfl }⟩

end ConcatTest
