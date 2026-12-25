import MiniRustTools.Bundles.Command

/-!
# Bundles: `str::contains`

The bodies that the summaries in `MiniRustStd/` are about, cut out of the programs in `rust/` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `core::slice::memchr::memchr_naive`: the loop over a short slice.
minirust_library MemchrNaive from "../rust/str.json" fn 41

-- `str::contains::<char>` and what it calls, without the paths of a character above ASCII (`encode_utf8`, `<&str as
-- Pattern>::is_contained_in`) and of 16 bytes or more (`memchr_aligned`).
minirust_generic_library StrContains from "../rust/str.json" fn 2 uses MemchrNaive leaving 7, 8, 42

end MiniRust.Library
