import VE0045.Defs

/-! VE-0045, for the three cases of `add_aux` with digits: side conditions of the call of `insert`. -/

namespace MiniRust.VGTest.VE0045
open MiniRust MiniRust.Entry MiniRust.Library
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The buffer of the `Vec`, somewhere in the allocations of an earlier call and those after it. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      apply vecBuf_of
      · assumption
      · assumption
      · assumption
      · assumption
      · minirust_lookup
        first
          | refine getElem?_of_index_eq (by assumption) ?_
          | refine getElem?_of_index_eq (getElem?_append_of_some (by assumption)) ?_
        omega))
/-- The header of the `Vec` against the bytes the machine holds. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append]
      minirust_call_side))

end MiniRust.VGTest.VE0045
