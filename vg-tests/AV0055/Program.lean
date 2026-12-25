import MiniRustTools.Speed.ProgramDefs
import AV0055.Bundle

/-! AV-0055: the translation as `minimize` produced it, and the bundles in it. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

minirust_program_defs program from "program.json"

minirust_generic_library_in program from "program.json" fn 3 is Deq
minirust_generic_library_in program from "program.json" fn 316 is Clo
minirust_generic_library_in program from "program.json" fn 137 is ForEach
minirust_generic_library_in program from "program.json" fn 25 is MapSizeHint
minirust_generic_library_in program from "program.json" fn 44 is RangeSizeHint
minirust_generic_library_in program from "program.json" fn 233 is RangeFoldUnit
minirust_generic_library_in program from "program.json" fn 40 is DropSliceNop
minirust_generic_library_in program from "program.json" fn 15 is ScalarClone

/-- The program has the functions that `collect` runs, under one name each. -/
theorem collectFns {fp : Map FnName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) :
    CollectFns program fp program.Deq_names.FromRing.Collect program.Clo_names :=
  ⟨program.Deq_body.FromRing.Collect, (Deq.ptrs_of_fns program.Deq_body hfn).FromRing.Collect, program.Clo_body, Clo.ptrs_of_fns program.Clo_body hfn,
    program.ForEach_names, program.RangeFoldUnit_names, program.MapSizeHint_names, program.RangeSizeHint_names,
    program.ForEach_body, ForEach.ptrs_of_fns program.ForEach_body hfn, program.RangeFoldUnit_body, RangeFoldUnit.ptrs_of_fns program.RangeFoldUnit_body hfn,
    program.MapSizeHint_body, MapSizeHint.ptrs_of_fns program.MapSizeHint_body hfn, program.RangeSizeHint_body,
    RangeSizeHint.ptrs_of_fns program.RangeSizeHint_body hfn, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `i64::clone` as `resize` calls it, on the value 0. -/
theorem cloneZero (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) {fp : Map FnName (ThinPointer BasicProvenance)}
    (vp : Map VTableName (ThinPointer BasicProvenance)) (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) :
    RefCallTo o program gp fp vp program.Deq_names.ToRing.VecResize.ExtendWith.impls_clone 8 8 i64T 8 8 (i64Bytes 0) (i64Bytes 0) :=
  scalarClone_refCall o program gp fp vp program.ScalarClone_names i64T 8 program.ScalarClone_body (ScalarClone.ptrs_of_fns program.ScalarClone_body hfn)
    (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl (.Int 0) (i64Bytes 0) rfl (TypedBytes.int (it := ⟨.Signed, 8⟩) (encodeInt_i64 (by decide)) (by decide))

end MiniRust.VGTest.AV0055
