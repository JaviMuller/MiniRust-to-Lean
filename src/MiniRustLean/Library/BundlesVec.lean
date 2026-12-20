import MiniRustLean.Library.FromElem

/-!
# Bundles of `rust/vec2.rs`: `Vec` paths beyond `lib.rs`'s `Vec<i64>`

The instantiations VerificationGym's translations reach besides `lib.rs`'s (`rust/vec2.rs`,
`rust/vec2.json`, `rust/vec2.names`: `scripts/minimize.sh --minimize-dump=json` with
`MINIMIZE_FN_NAMES`): `vec![x; n]` with a non-zero element for `usize`, `u16`, `char` and
`Option<usize>` (their `Vec::extend_with` loops), `Vec::<i64>::resize`, `<[i64]>::to_vec` and
`<[char]>::to_vec`, and `Vec::clone` for `i64` and `u8`. Callees already bundled from `lib.json`
(`RangeNext`, `VecReserve`, …) are used by name: their bodies are checked equal across the two
dumps when a bundle here is declared.
-/

namespace MiniRust.Library
open MiniRust

-- `Vec::<usize>::extend_with(&mut self, n, value)`.
minirust_library ExtendWithUsize from "rust/vec2.json" fn 76 uses RangeNext, VecReserve

-- `copy_nonoverlapping::<i64>`'s body (`minimize`'s shim, patch 12): a byte loop.
minirust_library CopyI64 from "rust/vec2.json" fn 337

end MiniRust.Library
