import MiniRustStd.Bundles.SliceOps

/-!
# Bundles: `str::contains` of a character above ASCII

The bodies that the summaries in `MiniRustStd/Str/` are about, cut out of `rust/str.json` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `char::encode_utf8`, without the panic of a buffer that is too short.
minirust_generic_library EncodeUtf8 from "../rust/str.json" fn 7 leaving 23

-- `windows(n).any(..)`'s loop (`Windows::try_fold`) in `str`'s search for a short needle.
minirust_generic_library WinLoop from "../rust/str.json" fn 60 uses SliceEq

-- `str::pattern::simd_contains`, without the paths of a haystack of 16 bytes and more.
minirust_generic_library SimdContains from "../rust/str.json" fn 15 uses WinLoop leaving 32, 33, 34, 35, 36, 37, 108

-- `<&str as Pattern>::is_contained_in`, without the paths of a needle of one byte, of an empty one, and of a haystack of 16 bytes and more.
minirust_generic_library StrInStr from "../rust/str.json" fn 8 uses SimdContains, SliceEq leaving 6, 16, 17, 18

-- `str::contains::<char>`, without the paths of an ASCII character.
minirust_generic_library StrContainsWide from "../rust/str.json" fn 2 uses EncodeUtf8, StrInStr leaving 6

end MiniRust.Library
