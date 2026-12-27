import MiniRustTools.Speed.ProgramDefs
import Problems.AV0002.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustEntry.Call
import MiniRustEntry.Values.Rc
import MiniRustLean.Frontend.TypesElab
import AV0002.Bundle

/-! AV-0002: the translation as `minimize` produced it, the entry function's types, and the library's bundles in it. Its elaboration needs 31 GB. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
open MiniRust.Entry VG.Rust Problems.AV0002 Problems.AV0002.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_program_defs program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is BF
minirust_generic_library_in program from "program.json" fn 64 is DropSliceNop
minirust_generic_library_in program from "program.json" fn 45 is IsZeroInt
minirust_generic_library_in program from "program.json" fn 411 is CL
minirust_generic_library_in program from "program.json" fn 16 is IterMap
minirust_generic_library_in program from "program.json" fn 17 is Collect
minirust_generic_library_in program from "program.json" fn 38 is MapSizeHint
minirust_generic_library_in program from "program.json" fn 72 is SliceSizeHint
minirust_generic_library_in program from "program.json" fn 227 is ForEach
minirust_generic_library_in program from "program.json" fn 322 is SliceFoldUnit

end MiniRust.VGTest.AV0002
