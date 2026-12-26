import MiniRustStd.Iter.CollectRange
import MiniRustStd.Iter.CollectSlice
import MiniRustStd.Iter.CollectStep
import MiniRustTools.Bundles.Command
import MiniRustTools.Speed.ProgramDefs

/-! The summaries whose conditions name the code of several functions apply to a real translation (`summaries.rs`): `collect` with a known length.
Without this, a wrong number in one of the conditions would make a summary true but useless. -/

open MiniRust MiniRust.Library
set_option maxRecDepth 100000

namespace SummaryCode

minirust_program_defs P from "summaries.json"

minirust_generic_library_in P from "summaries.json" fn 49 is Collect as Collect49
minirust_generic_library_in P from "summaries.json" fn 460 is ForEach as ForEach460
minirust_generic_library_in P from "summaries.json" fn 571 is RangeFoldUnit as RangeFoldUnit571
minirust_generic_library_in P from "summaries.json" fn 93 is MapSizeHint as MapSizeHint93
minirust_generic_library_in P from "summaries.json" fn 169 is RangeSizeHint as RangeSizeHint169
minirust_generic_library_in P from "summaries.json" fn 51 is Collect as Collect51
minirust_generic_library_in P from "summaries.json" fn 463 is ForEach as ForEach463
minirust_generic_library_in P from "summaries.json" fn 573 is SliceFoldUnit as SliceFoldUnit573
minirust_generic_library_in P from "summaries.json" fn 99 is MapSizeHint as MapSizeHint99
minirust_generic_library_in P from "summaries.json" fn 79 is SliceSizeHint as SliceSizeHint79
minirust_generic_library_in P from "summaries.json" fn 53 is Collect as Collect53
minirust_generic_library_in P from "summaries.json" fn 464 is StepForEach as StepForEach464
minirust_generic_library_in P from "summaries.json" fn 103 is StepSizeHint as StepSizeHint103

/-- `squares` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (s e : Nat) (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  collectRange_summary (o := o) (gp := gp) (vp := vp)
    (hbC := P.Collect49_body) (hpC := Collect.ptrs_of_fns P.Collect49_body hfn)
    (hbF := P.ForEach460_body) (hpF := ForEach.ptrs_of_fns P.ForEach460_body hfn)
    (hbR := P.RangeFoldUnit571_body) (hpR := RangeFoldUnit.ptrs_of_fns P.RangeFoldUnit571_body hfn)
    (hbH := P.MapSizeHint93_body) (hpH := MapSizeHint.ptrs_of_fns P.MapSizeHint93_body hfn)
    (hbS := P.RangeSizeHint169_body) (hpS := RangeSizeHint.ptrs_of_fns P.RangeSizeHint169_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hn5 := rfl) (hrt := rfl) (hrs := (by decide)) (hrs2 := (by decide)) (hral := (.inr (.inr (.inr rfl)))) (hrsa := rfl) (hfa := (.inl rfl)) (hfs := rfl) (hfs2 := (by decide)) (pad := 0) (htot := rfl) (htot8 := rfl) (htot2 := (by decide)) (env := (fun _ => [])) (hm := ⟨rfl, by decide, .inr ⟨0, rfl, rfl, rfl⟩⟩) (s := s) (e := e)

/-- `halves` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (n : Nat) (q : Option (Nat × Int)) (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  collectSlice_summary (o := o) (gp := gp) (vp := vp)
    (hbC := P.Collect51_body) (hpC := Collect.ptrs_of_fns P.Collect51_body hfn)
    (hbF := P.ForEach463_body) (hpF := ForEach.ptrs_of_fns P.ForEach463_body hfn)
    (hbR := P.SliceFoldUnit573_body) (hpR := SliceFoldUnit.ptrs_of_fns P.SliceFoldUnit573_body hfn)
    (hbH := P.MapSizeHint99_body) (hpH := MapSizeHint.ptrs_of_fns P.MapSizeHint99_body hfn)
    (hbS := P.SliceSizeHint79_body) (hpS := SliceSizeHint.ptrs_of_fns P.SliceSizeHint79_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hn5 := rfl) (hrt := rfl) (hrs := (by decide)) (hrs2 := (by decide)) (hral := (.inr (.inr (.inr rfl)))) (hrsa := rfl) (hfa := (.inl rfl)) (hfs := rfl) (hfs2 := (by decide)) (pad := 0) (htot := rfl) (htot8 := rfl) (htot2 := (by decide)) (hpt := rfl) (hes := (by decide)) (hes2 := (by decide)) (hesa := rfl) (hea := (.inr (.inr (.inr rfl)))) (env := (fun _ => [])) (hm := ⟨rfl, by decide, .inr ⟨0, rfl, rfl, rfl⟩⟩) (n := n) (q := q)

/-- `every` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  collectStep_summary (o := o) (gp := gp) (vp := vp)
    (hbC := P.Collect53_body) (hpC := Collect.ptrs_of_fns P.Collect53_body hfn)
    (hbF := P.StepForEach464_body) (hpF := StepForEach.ptrs_of_fns P.StepForEach464_body hfn)
    (hbH := P.StepSizeHint103_body) (hpH := StepSizeHint.ptrs_of_fns P.StepSizeHint103_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl)

end SummaryCode
