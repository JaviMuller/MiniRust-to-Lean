import MiniRustTools.Types.VecLayout

/-!
# The type `Option<T>` of the results of `Vec::pop` and `Vec::try_remove`

One definition for the layouts with a tag and with a niche; the bundles of the two functions have its parameters.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- `Option<T>` as `Vec::try_remove` returns it: `None` has a tag of `oal` bytes in front, `Some` the field(s) `fs` and the tags
`ts` (none for a niche); the rest is the discriminator. -/
abbrev tryRemoveTy (osz oal : Nat) (t0 : Int) (fs : List (Nat × Ty)) (ts : List (Nat × IntType × Int)) (dd : Discriminator)
    (u0 u1 : Int) (de : Discriminator) (cs : List ((Int × Int) × Discriminator)) : Ty :=
  .Enum
    [(0, .mk (.Tuple [] ⟨osz, oal, none⟩ none) [(0, (⟨.Unsigned, oal⟩, t0))]), (1, .mk (.Tuple fs ⟨osz, oal, none⟩ none) ts)]
    ⟨.Signed, 8⟩
    (.Branch 0 ⟨.Unsigned, oal⟩ dd (((u0, u1), de) :: cs))
    osz oal


end MiniRust.Library
