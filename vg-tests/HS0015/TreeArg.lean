import VGRustAdapterEntry
import MiniRustLean.Frontend.TypesElab

/-! Test of the layout class `optBox/value` (an `Option<Box<N>>` tree passed by value) on HS-0015's
type table (`types.json`, a copy of `Problems/HS0015/rust/types.json`): the specification
`SliceSpec.tree` of a tree argument matches HS-0015's parameter and fits, so `encodeAll_slices`
places it (`encodeArg_tree`: its nodes as heap cells in pre-order) and `sliceImage_tree` gives its
`Rep.otree` on the entry machine. Check it from the Rust adapter's folder:

    cd ~/GitHub/c6/verification-gym/adapters/rust/minirust && MEM=6G SECS=1200 \
      ~/GitHub/c6/MiniRust-to-Lean/scripts/capped.sh lake env lean ~/GitHub/c6/MiniRust-to-Lean/vg-tests/HS0015/TreeArg.lean
-/

namespace HS0015TreeArg
open MiniRust (OTree)
open MiniRust.Entry (NodeSpec slots childOffs)

minirust_types hs15 from "types.json"

abbrev optTy : String := "std::option::Option<std::boxed::Box<translation::Node>>"

abbrev spec : NodeSpec := [(0, some ⟨.Signed, 8⟩), (8, some ⟨.Signed, 8⟩), (16, none), (24, none)]

/-- The binding's fields (`Problems/HS0015/rust/Impl.lean`). -/
abbrev fields : List (String × VG.Rust.Layout) :=
  [("vals", .spread [("ele", .int .i64), ("height", .int .i64)]),
   ("kids", .spread [("left", .self), ("right", .self)])]

def table : VG.Rust.OptBoxTable hs15 optTy spec 32 :=
  { bt := _, node := _, nn := _, names := ["ele", "height", "left", "right"], tys := ["i64", "i64", optTy, optTy],
    ti := _, bi := _, ni := _,
    hti := rfl, htd := rfl, htv := rfl, hbi := rfl, hbp := rfl, hni := rfl, hnt := rfl, hnv := rfl,
    hl1 := rfl, hl2 := rfl, hamp := by decide +kernel, htys := by decide +kernel, hchild := rfl }

/-- A tree with a root `(5, 1)` and a left child `(3, 0)`. -/
def t : OTree (List Int) := .node [5, 1] [.node [3, 0] [.leaf, .leaf], .leaf]

theorem treeFits : VG.Rust.TreeFits spec t := by
  simp only [t, VG.Rust.TreeFits, VG.Rust.TreesFit, MiniRust.Entry.NodeFits]; decide

/-- **The tree argument's specification matches HS-0015's parameter.** -/
theorem tree_matches : (VG.Rust.SliceSpec.tree spec 32 t (VG.Rust.treeVal fields table.names (slots spec) id t)).Matches
    hs15 optTy ⟨.optBox "Node" fields, .value⟩ (VG.Rust.treeVal fields table.names (slots spec) id t) :=
  ⟨rfl, rfl, "Node", fields, table, [none, none, some 0, some 1], rfl, rfl, rfl, by decide, by decide, by decide +kernel,
    by decide, by decide, treeFits⟩

/-- It fits: payloads of `i64`s, the node layout disjoint within 32 bytes. -/
theorem tree_fits : (VG.Rust.SliceSpec.tree spec 32 t (VG.Rust.treeVal fields table.names (slots spec) id t)).Fits :=
  ⟨treeFits, by unfold MiniRust.Entry.NodeLayoutOk; decide⟩

/-- The entry function's argument local takes it (`optBoxTy 32 8`). -/
example : (VG.Rust.SliceSpec.tree spec 32 t (VG.Rust.treeVal fields table.names (slots spec) id t)).LocalOk
    (MiniRust.Entry.optBoxTy 32 8) := ⟨rfl, by decide, by decide⟩

end HS0015TreeArg
