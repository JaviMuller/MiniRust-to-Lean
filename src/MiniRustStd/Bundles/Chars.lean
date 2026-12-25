import MiniRustStd.Bundles.Slice
import MiniRustStd.Bundles.VecGrow
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.RefCall
import MiniRustTools.Types.Append
import MiniRustTools.Types.DecodeFields
import MiniRustTools.Types.SliceRef

/-!
# The functions of `s.chars().collect::<Vec<char>>()`

The reference program is `rust/vec12.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library StrChars from "../rust/vec12.json" fn 1 uses SliceIter
minirust_generic_library CharsNext from "../rust/vec12.json" fn 57 uses SliceIterNext
minirust_generic_library CharsSizeHint from "../rust/vec12.json" fn 7
minirust_generic_library ExtendChars from "../rust/vec12.json" fn 87 uses CharsNext, CharsSizeHint, VecLen, RawVecCapacity, VecReserve, VecAsMutPtr, MutPtrAdd, PtrWrite, SetLen
minirust_generic_library FromIterChars from "../rust/vec12.json" fn 43 uses CharsNext, CharsSizeHint, VecWithCapacity, VecNew, VecAsMutPtr, PtrWrite, SetLen, ExtendChars
minirust_generic_library CollectChars from "../rust/vec12.json" fn 2 uses CharsSizeHint, FromIterChars

end MiniRust.Library
