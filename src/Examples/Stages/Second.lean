import Examples.Stages.First

/-!
# One execution over two files: the second part

`stage_intro` starts where `Stages/First.lean` stopped, with the same hypotheses under the same names.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem maxTwice_second : maxTwice_first.1 := by
  stage_intro maxTwice_first
  iterate 1 minirust_step
  minirust_call (max_summary o a b c _ _ _ (max a b) c (by simp only [I32_iff] at ha hb ⊢; omega) hc) entering 3
  simp only [soloMachine, maxFnPtrs, i32Bytes]
  repeat minirust_step
  minirust_no_leak

/-- The two parts together. -/
theorem maxTwice_in_parts : MaxTwiceSpec := maxTwice_first.2 maxTwice_second

end MiniRust.Examples
