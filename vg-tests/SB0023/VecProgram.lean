import MiniRustStd.Bundles.Vec
import MiniRustStd.Bundles.VecOps
import MiniRustStd.Memory.BoxNewUninit
import MiniRustStd.Vec.FromBoxD
import MiniRustStd.Vec.InsertD
import MiniRustStd.Vec.InsertGrowD
import MiniRustStd.Vec.RemoveD
import SB0023.Program

/-!
# SB-0023: the library functions that the program's own functions call

Together with `Clone` (`CloneProgram`) and the drops (`DropProgram`) these are all calls of `del_min`, `get_min_rest`,
`itrev`, `merge`, `link` and `ins_tree`.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library_in program from "program.json" fn 6 is VecNew
minirust_generic_library_in program from "program.json" fn 11 is VecLen
minirust_generic_library_in program from "program.json" fn 12 is VecRemoveD
minirust_generic_library_in program from "program.json" fn 13 is VecIsEmpty
minirust_generic_library_in program from "program.json" fn 15 is VecInsertD
minirust_generic_library_in program from "program.json" fn 18 is VecIndex
minirust_generic_library_in program from "program.json" fn 34 is BoxNewUninitT
minirust_generic_library_in program from "program.json" fn 35 is BoxIntoVecD

end MiniRust.VGTest.SB0023

