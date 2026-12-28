import MiniRustTools.Speed.ProgramDefs
import MiniRustCore.Start.Program

/-! # SB-0023: the translated program (`program.json`, VerificationGym's `Problems/SB0023/rust`) -/

namespace MiniRust.VGTest.SB0023
open MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_program_defs program from "program.json"

end MiniRust.VGTest.SB0023
