import VGRustAdapterEntry
import MiniRustLean.Frontend.TypesElab

/-! Test of the `optBox` layout class on HS-0015's type table (a copy of
`Problems/HS0015/rust/types.json`, `check_rust.py --write`): `Option<Box<Node>>` is `optBoxTy 32 8`,
with the table facts `optionOf_none/_some` and `dec_optBox_some` take. Check it from the Rust
adapter's folder:

    cd ~/GitHub/c6/verification-gym/adapters/rust/minirust && MEM=6G SECS=1200 \
      ~/GitHub/c6/MiniRust-to-Lean/scripts/capped.sh lake env lean ~/GitHub/c6/MiniRust-to-Lean/vg-tests/HS0015/Table.lean
-/

namespace HS0015Test

minirust_types hs15 from "types.json"

abbrev optTy : String := "std::option::Option<std::boxed::Box<translation::Node>>"

example : (hs15.get? optTy).map (·.ty) = some (MiniRust.Entry.optBoxTy 32 8) := rfl
example : (hs15.get? optTy).map (·.discrs) = some [0, 1] := rfl
example : (hs15.get? optTy).map (·.variants) =
    some [("None", []), ("Some", [("0", "std::boxed::Box<translation::Node>")])] := rfl
example : (hs15.get? "std::boxed::Box<translation::Node>").bind (·.pointee) = some "translation::Node" := rfl
/-- The node's children are `Option<Box<Node>>` again. -/
example : (hs15.get? "translation::Node").map (·.variants) =
    some [("Node", [("ele", "i64"), ("height", "i64"), ("left", optTy), ("right", optTy)])] := rfl

end HS0015Test

namespace HS0015Test
open MiniRust.Entry (NodeSpec slots childOffs)

/-- `Node`'s layout: `ele`, `height` (`i64`) at 0 and 8, `left`, `right` at 16 and 24. -/
abbrev spec : NodeSpec := [(0, some ⟨.Signed, 8⟩), (8, some ⟨.Signed, 8⟩), (16, none), (24, none)]

/-- The binding's fields (`Problems/HS0015/rust/Impl.lean`). -/
abbrev fields : List (String × VG.Rust.Layout) :=
  [("vals", .spread [("ele", .int .i64), ("height", .int .i64)]),
   ("kids", .spread [("left", .self), ("right", .self)])]

/-- The table facts `dec_otree` takes, on HS-0015's table. -/
def table : VG.Rust.OptBoxTable hs15 optTy spec 32 :=
  { bt := _, node := _, nn := _, names := ["ele", "height", "left", "right"], tys := ["i64", "i64", optTy, optTy], ti := _, bi := _, ni := _,
    hti := rfl, htd := rfl, htv := rfl, hbi := rfl, hbp := rfl, hni := rfl, hnt := rfl, hnv := rfl,
    hl1 := rfl, hl2 := rfl, hamp := by decide +kernel, htys := by decide +kernel, hchild := rfl }

/-- The binding's fields reference every child once, in order. -/
example : (VG.Rust.fieldKinds table.names (slots spec) fields).map (·.filterMap id) =
    some (List.range (childOffs spec).length) := by decide +kernel

end HS0015Test
