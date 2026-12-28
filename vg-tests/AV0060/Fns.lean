import MiniRustStd.Bundles.Box
import MiniRustStd.Bundles.Int
import MiniRustTools.Bundles.Command
import MiniRustTools.Bundles.Open

/-! The bodies of the functions of AV0060, cut out of the program. -/

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_library Leaf from "program.json" fn 5
minirust_generic_library NodeF from "program.json" fn 7 uses BoxNew leaving 4, 10
minirust_generic_library ModF from "program.json" fn 3 uses Leaf, NodeF, BoxDrop, I64Max leaving 4, 9

end MiniRust.VGTest.AV0060
