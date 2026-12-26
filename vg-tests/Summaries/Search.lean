import MiniRustStd.Iter.MapSliceMax
import MiniRustStd.Iter.SliceMax
import MiniRustStd.Slice.Contains
import MiniRustTools.Bundles.Command
import MiniRustTools.Speed.ProgramDefs

/-! The summaries whose conditions name the code of several functions apply to a real translation (`summaries.rs`): `contains`, `max` and `min`.
Without this, a wrong number in one of the conditions would make a summary true but useless. -/

open MiniRust MiniRust.Library
set_option maxRecDepth 100000

namespace SummaryCode

minirust_program_defs P from "summaries.json"

minirust_generic_library_in P from "summaries.json" fn 23 is SliceContains as SliceContains23
minirust_generic_library_in P from "summaries.json" fn 203 is ContainsEq as ContainsEq203
minirust_generic_library_in P from "summaries.json" fn 24 is SliceContains as SliceContains24
minirust_generic_library_in P from "summaries.json" fn 213 is ContainsEq as ContainsEq213
minirust_generic_library_in P from "summaries.json" fn 26 is SliceMax as SliceMax26
minirust_generic_library_in P from "summaries.json" fn 220 is SliceFold as SliceFold220
minirust_generic_library_in P from "summaries.json" fn 294 is MaxByCall as MaxByCall294
minirust_generic_library_in P from "summaries.json" fn 29 is SliceMax as SliceMax29
minirust_generic_library_in P from "summaries.json" fn 226 is SliceFold as SliceFold226
minirust_generic_library_in P from "summaries.json" fn 295 is MaxByCall as MaxByCall295
minirust_generic_library_in P from "summaries.json" fn 31 is SliceMin as SliceMin31
minirust_generic_library_in P from "summaries.json" fn 228 is SliceFold as SliceFold228
minirust_generic_library_in P from "summaries.json" fn 296 is MinByCall as MinByCall296
minirust_generic_library_in P from "summaries.json" fn 32 is SliceMin as SliceMin32
minirust_generic_library_in P from "summaries.json" fn 229 is SliceFold as SliceFold229
minirust_generic_library_in P from "summaries.json" fn 297 is MinByCall as MinByCall297
minirust_generic_library_in P from "summaries.json" fn 34 is MapMax as MapMax34
minirust_generic_library_in P from "summaries.json" fn 230 is MapSliceNext as MapSliceNext230
minirust_generic_library_in P from "summaries.json" fn 232 is MapFold as MapFold232
minirust_generic_library_in P from "summaries.json" fn 300 is SliceFold as SliceFold300
minirust_generic_library_in P from "summaries.json" fn 370 is MapFoldCall as MapFoldCall370
minirust_generic_library_in P from "summaries.json" fn 437 is MaxByValCall as MaxByValCall437
minirust_generic_library_in P from "summaries.json" fn 37 is MapMax as MapMax37
minirust_generic_library_in P from "summaries.json" fn 234 is MapSliceNext as MapSliceNext234
minirust_generic_library_in P from "summaries.json" fn 236 is MapFold as MapFold236
minirust_generic_library_in P from "summaries.json" fn 303 is SliceFold as SliceFold303
minirust_generic_library_in P from "summaries.json" fn 372 is MapFoldCall as MapFoldCall372
minirust_generic_library_in P from "summaries.json" fn 439 is MaxByValCall as MaxByValCall439

/-- `contains_i64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceContains_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.SliceContains23_body) (hp := SliceContains.ptrs_of_fns P.SliceContains23_body hfn)
    (hbE := P.ContainsEq203_body) (hpE := ContainsEq.ptrs_of_fns P.ContainsEq203_body hfn)
    (hcl := rfl)

/-- `contains_u64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceContains_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.SliceContains24_body) (hp := SliceContains.ptrs_of_fns P.SliceContains24_body hfn)
    (hbE := P.ContainsEq213_body) (hpE := ContainsEq.ptrs_of_fns P.ContainsEq213_body hfn)
    (hcl := rfl)

/-- `largest_i64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceMax_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.SliceMax26_body) (hp := SliceMax.ptrs_of_fns P.SliceMax26_body hfn)
    (hbF := P.SliceFold220_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold220_body hfn)
    (hbC := P.MaxByCall294_body) (hpC := MaxByCall.ptrs_of_fns P.MaxByCall294_body hfn)
    (hn1 := rfl) (hn2 := rfl)

/-- `largest_u64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceMax_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.SliceMax29_body) (hp := SliceMax.ptrs_of_fns P.SliceMax29_body hfn)
    (hbF := P.SliceFold226_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold226_body hfn)
    (hbC := P.MaxByCall295_body) (hpC := MaxByCall.ptrs_of_fns P.MaxByCall295_body hfn)
    (hn1 := rfl) (hn2 := rfl)

/-- `smallest_i64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceMin_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.SliceMin31_body) (hp := SliceMin.ptrs_of_fns P.SliceMin31_body hfn)
    (hbF := P.SliceFold228_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold228_body hfn)
    (hbC := P.MinByCall296_body) (hpC := MinByCall.ptrs_of_fns P.MinByCall296_body hfn)
    (hn1 := rfl) (hn2 := rfl)

/-- `smallest_u64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceMin_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.SliceMin32_body) (hp := SliceMin.ptrs_of_fns P.SliceMin32_body hfn)
    (hbF := P.SliceFold229_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold229_body hfn)
    (hbC := P.MinByCall297_body) (hpC := MinByCall.ptrs_of_fns P.MinByCall297_body hfn)
    (hn1 := rfl) (hn2 := rfl)

/-- `largest_half_i64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  mapSliceMax_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.MapMax34_body) (hp := MapMax.ptrs_of_fns P.MapMax34_body hfn)
    (hbN := P.MapSliceNext230_body) (hpN := MapSliceNext.ptrs_of_fns P.MapSliceNext230_body hfn)
    (hbM := P.MapFold232_body) (hpM := MapFold.ptrs_of_fns P.MapFold232_body hfn)
    (hbF := P.SliceFold300_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold300_body hfn)
    (hbC := P.MapFoldCall370_body) (hpC := MapFoldCall.ptrs_of_fns P.MapFoldCall370_body hfn)
    (hbA := P.MaxByValCall437_body) (hpA := MaxByValCall.ptrs_of_fns P.MaxByValCall437_body hfn)
    (hn0 := rfl) (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hn5 := rfl)

/-- `largest_half_u64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  mapSliceMax_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.MapMax37_body) (hp := MapMax.ptrs_of_fns P.MapMax37_body hfn)
    (hbN := P.MapSliceNext234_body) (hpN := MapSliceNext.ptrs_of_fns P.MapSliceNext234_body hfn)
    (hbM := P.MapFold236_body) (hpM := MapFold.ptrs_of_fns P.MapFold236_body hfn)
    (hbF := P.SliceFold303_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold303_body hfn)
    (hbC := P.MapFoldCall372_body) (hpC := MapFoldCall.ptrs_of_fns P.MapFoldCall372_body hfn)
    (hbA := P.MaxByValCall439_body) (hpA := MaxByValCall.ptrs_of_fns P.MaxByValCall439_body hfn)
    (hn0 := rfl) (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hn5 := rfl)

end SummaryCode
