import MiniRustLean.Library.Bundles.Basic

/-!
# The bundles of the drop glue of enums

`drop_in_place` of an enum whose variants own memory (`Library/Drop/Enum.lean`), by the number of fields that need a
drop in each variant: it switches on the discriminant, then drops the variant's fields in a row. From
`rust/enum.rs`; the enum's layout (the variants' fields, the size, the discriminator: a tag or the niche of a
field), the fields that need a drop and their glue functions (left out, as in `Library/Bundles/Box.lean`) are
parameters.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

-- `enum { A(..), B(.., X, ..) }`: a drop in the second variant only (`Option<Vec<T>>`, `Nil | Cons(T, Box<..>)`).
minirust_generic_library DropEnum01 from "../rust/enum.json" fn 50 also 69, 49, 48 leaving 41
-- `enum { A(..), B(.., X, .., Y, ..) }`: two drops in the second variant (a tree's `Leaf | Node(l, x, r)`).
minirust_generic_library DropEnum02 from "../rust/enum.json" fn 47 also 68, 46, 45 leaving 41, 70
-- `enum { A(.., X, ..), B(.., Y, ..) }`: a drop in each variant.
minirust_generic_library DropEnum11 from "../rust/enum.json" fn 37 also 67, 36 leaving 41, 70
-- `enum { A(..), B(.., X, .., Y, ..), C(.., X', .., Y', .., Z', ..) }`: two drops, three drops (a 2-3 tree).
minirust_generic_library DropEnum023 from "../rust/enum.json" fn 44 also 43, 42, 40 leaving 41, 70, 39, 38, 71

end MiniRust.Library
