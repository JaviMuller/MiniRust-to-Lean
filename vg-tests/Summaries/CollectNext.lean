import MiniRustStd.Iter.CollectRevStep
import MiniRustStd.Iter.FilterCollect
import MiniRustTools.Bundles.Command
import MiniRustTools.Speed.ProgramDefs

/-! The summaries whose conditions name the code of several functions apply to a real translation (`summaries.rs`): `collect` with an unknown length.
Without this, a wrong number in one of the conditions would make a summary true but useless. -/

open MiniRust MiniRust.Library
set_option maxRecDepth 100000

namespace SummaryCode

minirust_program_defs P from "summaries.json"

minirust_generic_library_in P from "summaries.json" fn 57 is CollectNext as CollectNext57
minirust_generic_library_in P from "summaries.json" fn 330 is RevStepNext as RevStepNext330
minirust_generic_library_in P from "summaries.json" fn 108 is RevStepSizeHint as RevStepSizeHint108
minirust_generic_library_in P from "summaries.json" fn 337 is FilterNext as FilterNext337
minirust_generic_library_in P from "summaries.json" fn 113 is FilterSizeHint as FilterSizeHint113
minirust_generic_library_in P from "summaries.json" fn 60 is CollectNext as CollectNext60

/-- `down` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  collectRevStep_summary (o := o) (gp := gp) (vp := vp)
    (hbC := P.CollectNext57_body) (hpC := CollectNext.ptrs_of_fns P.CollectNext57_body hfn)
    (hbN := P.RevStepNext330_body) (hpN := RevStepNext.ptrs_of_fns P.RevStepNext330_body hfn)
    (hbH := P.RevStepSizeHint108_body) (hpH := RevStepSizeHint.ptrs_of_fns P.RevStepSizeHint108_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl)

/-- `below` -/
example {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ P.functions, ∃ q, FnAt fp x.1 q) :=
  filterCollect_summary (o := o) (gp := gp) (vp := vp)
    (hb := P.FilterNext337_body) (hp := FilterNext.ptrs_of_fns P.FilterNext337_body hfn)
    (hbh := P.FilterSizeHint113_body) (hph := FilterSizeHint.ptrs_of_fns P.FilterSizeHint113_body hfn)
    (hbc := P.CollectNext60_body) (hpc := CollectNext.ptrs_of_fns P.CollectNext60_body hfn)
    (hn1 := rfl) (hn2 := rfl) (hn3 := rfl) (hn4 := rfl) (hea := (.inr (.inr (.inr rfl)))) (hesa := rfl) (hes8 := rfl) (hes := (by decide))

end SummaryCode
