import SB0023.Tactic

/-!
# SB-0023: `ins_tree`, its code and the statement
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Ins from "program.json" fn 20 leaving 4, 12, 13, 15, 16, 19, 34, 35

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`ins_tree t ts`**. -/
abbrev InsTakes (ns : Ins.Names) (t : Tr) (ts : List Tr) : Prop :=
  Takes2At o prog gp fp vp (Ins.translation_ins_tree ns) 20 24 40 24 (treeV t) (forestV ts) (fun bs es => es = [(forestV (insTree t ts), bs)])

end
end MiniRust.VGTest.SB0023
