import Problems.W30979.Problem
import Problems.W30979.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustEntry.Call
import MiniRustLean.Frontend.TypesElab
import MiniRustTools.Speed.ProgramDefs
import W30979.Bundle

/-! W3-0979: the translation as `minimize` produced it, the entry function's types, and the library's bundles in it. -/

namespace MiniRust.VGTest.W30979
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.W30979 Problems.W30979.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_program_defs program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is Even
minirust_generic_library_in program from "program.json" fn 159 is StepForEach
minirust_generic_library_in program from "program.json" fn 19 is StepSizeHint
minirust_generic_library_in program from "program.json" fn 92 is RevStepNext
minirust_generic_library_in program from "program.json" fn 26 is RevStepSizeHint

end MiniRust.VGTest.W30979
