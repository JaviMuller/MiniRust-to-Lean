import MiniRustLean.Frontend.Elab

/-!
# Example programs over heap structures (plan part C3)

As `Examples.Programs` (each a Rust file in `../rust/`, translated by
`scripts/minimize.sh --minimize-dump=json`), kept apart because these programs are large (`Box`,
its allocator shims and drop glue bring about 90 functions each) and only the heap examples use
them. **Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Examples

-- `rust/get_next.rs`: HS-0108 `get_next(x: &mut Node) -> Option<Box<Node>>` (`x.next.take()`),
-- with a `main` that builds the list `INPUT` (first node on the stack, the rest in `Box`es),
-- calls it and prints both lists. `get_next` is fn 6.
minirust_program getNext0 from "../rust/get_next.json"
-- `rust/bst_search.rs`: AV-0009 `search(t: Option<&Node>, x: i64) -> bool` on a binary search
-- tree of `Box`es, with a `main` that builds a 7-node tree and searches it for -1..10. `search`
-- is fn 5.
minirust_program bstSearch0 from "../rust/bst_search.json"

end MiniRust.Examples
