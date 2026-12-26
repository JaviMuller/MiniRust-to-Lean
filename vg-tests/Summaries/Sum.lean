import MiniRustStd.Iter.FilterCount
import MiniRustStd.Iter.MapSum
import MiniRustStd.Iter.RangeSum
import MiniRustTools.Bundles.Command
import MiniRustTools.Speed.ProgramDefs

/-! The summaries whose conditions name the code of several functions apply to a real translation (`summaries.rs`): sums and counts.
Without this, a wrong number in one of the conditions would make a summary true but useless. -/

open MiniRust MiniRust.Library
set_option maxRecDepth 100000

namespace SummaryCode

minirust_program_defs P from "summaries.json"

minirust_generic_library_in P from "summaries.json" fn 40 is FilterCount as FilterCount40
minirust_generic_library_in P from "summaries.json" fn 79 is SliceSizeHint as SliceSizeHint79
minirust_generic_library_in P from "summaries.json" fn 83 is MapSum as MapSum83
minirust_generic_library_in P from "summaries.json" fn 240 is MapFold as MapFold240
minirust_generic_library_in P from "summaries.json" fn 306 is SliceFold as SliceFold306
minirust_generic_library_in P from "summaries.json" fn 375 is MapFoldCall as MapFoldCall375
minirust_generic_library_in P from "summaries.json" fn 442 is SumCall as SumCall442
minirust_generic_library_in P from "summaries.json" fn 441 is ToUsizeCall as ToUsizeCall441
minirust_generic_library_in P from "summaries.json" fn 42 is MapSum as MapSum42
minirust_generic_library_in P from "summaries.json" fn 165 is MapFold as MapFold165
minirust_generic_library_in P from "summaries.json" fn 244 is SliceFold as SliceFold244
minirust_generic_library_in P from "summaries.json" fn 308 is MapFoldCall as MapFoldCall308
minirust_generic_library_in P from "summaries.json" fn 377 is SumCall as SumCall377
minirust_generic_library_in P from "summaries.json" fn 44 is MapSum as MapSum44
minirust_generic_library_in P from "summaries.json" fn 166 is MapFold as MapFold166
minirust_generic_library_in P from "summaries.json" fn 246 is SliceFold as SliceFold246
minirust_generic_library_in P from "summaries.json" fn 309 is MapFoldCall as MapFoldCall309
minirust_generic_library_in P from "summaries.json" fn 379 is SumCall as SumCall379
minirust_generic_library_in P from "summaries.json" fn 46 is MapSum as MapSum46
minirust_generic_library_in P from "summaries.json" fn 167 is MapFold as MapFold167
minirust_generic_library_in P from "summaries.json" fn 248 is RangeFold as RangeFold248
minirust_generic_library_in P from "summaries.json" fn 311 is MapFoldCall as MapFoldCall311
minirust_generic_library_in P from "summaries.json" fn 382 is SumCall as SumCall382
minirust_generic_library_in P from "summaries.json" fn 47 is RangeSum as RangeSum47
minirust_generic_library_in P from "summaries.json" fn 168 is RangeFold as RangeFold168
minirust_generic_library_in P from "summaries.json" fn 250 is SumCall as SumCall250

/-- `count_even` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceFilterCount (o := o) (gp := gp) (vp := vp)
    (hb := P.FilterCount40_body) (hp := FilterCount.ptrs_of_fns P.FilterCount40_body hfn)
    (hbH := P.SliceSizeHint79_body) (hpH := SliceSizeHint.ptrs_of_fns P.SliceSizeHint79_body hfn)
    (hbS := P.MapSum83_body) (hpS := MapSum.ptrs_of_fns P.MapSum83_body hfn)
    (hbM := P.MapFold240_body) (hpM := MapFold.ptrs_of_fns P.MapFold240_body hfn)
    (hbF := P.SliceFold306_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold306_body hfn)
    (hbC := P.MapFoldCall375_body) (hpC := MapFoldCall.ptrs_of_fns P.MapFoldCall375_body hfn)
    (hbA := P.SumCall442_body) (hpA := SumCall.ptrs_of_fns P.SumCall442_body hfn)
    (hbT := P.ToUsizeCall441_body) (hpT := ToUsizeCall.ptrs_of_fns P.ToUsizeCall441_body hfn)
    (hn0 := rfl) (hnS := rfl) (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hn5 := rfl) (hpt := rfl) (hes := (by decide)) (hes2 := (by decide)) (hea := (.inr (.inr (.inr rfl))))

/-- `sum_half_i64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (n : Nat) (q : Option (Nat × Int)) (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceMapSum (o := o) (gp := gp) (vp := vp)
    (hbS := P.MapSum42_body) (hpS := MapSum.ptrs_of_fns P.MapSum42_body hfn)
    (hbM := P.MapFold165_body) (hpM := MapFold.ptrs_of_fns P.MapFold165_body hfn)
    (hbF := P.SliceFold244_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold244_body hfn)
    (hbC := P.MapFoldCall308_body) (hpC := MapFoldCall.ptrs_of_fns P.MapFoldCall308_body hfn)
    (hbA := P.SumCall377_body) (hpA := SumCall.ptrs_of_fns P.SumCall377_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hpt := rfl) (hes := (by decide)) (_hes2 := (by decide)) (hesa := rfl) (hea := (.inr (.inr (.inr rfl)))) (hfa := (.inl rfl)) (hfs := rfl) (hfs2 := (by decide)) (hog := (by decide)) (env := (fun _ => [])) (hm := ⟨rfl, by decide, .inr ⟨0, rfl, rfl, rfl⟩⟩) (n := n) (q := q)

/-- `sum_half_u64` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (n : Nat) (q : Option (Nat × Int)) (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  sliceMapSum (o := o) (gp := gp) (vp := vp)
    (hbS := P.MapSum44_body) (hpS := MapSum.ptrs_of_fns P.MapSum44_body hfn)
    (hbM := P.MapFold166_body) (hpM := MapFold.ptrs_of_fns P.MapFold166_body hfn)
    (hbF := P.SliceFold246_body) (hpF := SliceFold.ptrs_of_fns P.SliceFold246_body hfn)
    (hbC := P.MapFoldCall309_body) (hpC := MapFoldCall.ptrs_of_fns P.MapFoldCall309_body hfn)
    (hbA := P.SumCall379_body) (hpA := SumCall.ptrs_of_fns P.SumCall379_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hpt := rfl) (hes := (by decide)) (_hes2 := (by decide)) (hesa := rfl) (hea := (.inr (.inr (.inr rfl)))) (hfa := (.inl rfl)) (hfs := rfl) (hfs2 := (by decide)) (hog := (by decide)) (env := (fun _ => [])) (hm := ⟨rfl, by decide, .inr ⟨0, rfl, rfl, rfl⟩⟩) (n := n) (q := q)

/-- `sum_capped` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  rangeMapSum (o := o) (gp := gp) (vp := vp)
    (hbS := P.MapSum46_body) (hpS := MapSum.ptrs_of_fns P.MapSum46_body hfn)
    (hbM := P.MapFold167_body) (hpM := MapFold.ptrs_of_fns P.MapFold167_body hfn)
    (hbF := P.RangeFold248_body) (hpF := RangeFold.ptrs_of_fns P.RangeFold248_body hfn)
    (hbC := P.MapFoldCall311_body) (hpC := MapFoldCall.ptrs_of_fns P.MapFoldCall311_body hfn)
    (hbA := P.SumCall382_body) (hpA := SumCall.ptrs_of_fns P.SumCall382_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hfa := (.inr (.inr (.inr rfl)))) (hfs := rfl) (hfs2 := (by decide)) (hog := (by decide))

/-- `sum_to` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  rangeSum_summary (o := o) (gp := gp) (vp := vp)
    (hbR := P.RangeSum47_body) (hpR := RangeSum.ptrs_of_fns P.RangeSum47_body hfn)
    (hbF := P.RangeFold168_body) (hpF := RangeFold.ptrs_of_fns P.RangeFold168_body hfn)
    (hbC := P.SumCall250_body) (hpC := SumCall.ptrs_of_fns P.SumCall250_body hfn)
    (hn1 := rfl) (hn2 := rfl)

end SummaryCode
