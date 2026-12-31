# vg-tests: VerificationGym problems as tests of the proof layer

VerificationGym is a benchmark that agents solve themselves, so no proof of one of its problems is in it. The proofs here test that this
repository's proof layer and library are enough for real problems. Nothing in `src/` depends on them, and `lake build` does not build
them: they also need a VerificationGym checkout with the Rust adapter's entry lemma (`adapters/rust/minirust`).

## Whole problems

Each folder proves `Impl.Correct` for the problem's Rust translation: `Proof.lean`, in some folders with the modules it imports.
`program.json`, `types.json` and `program.names` are copies of VerificationGym's `Problems/<ID>/rust/`.

| Problem | What it exercises | Time | Peak memory |
| --- | --- | --- | --- |
| SB0032 | integer methods | 1 min | 2.5 GB |
| CL0159 | integer methods; the shortest example of a whole proof | 1 min | 6.7 GB |
| SB0027 | integer methods | 34 min | 9.2 GB |
| SB0030 | a `Vec` by value, `slice::swap` | 8 min | 7.8 GB |
| SV0022 | five recursive functions | 8 min | 10.0 GB |
| ACSL0036 | a loop over a slice | 13 min | 8.2 GB |
| W30263 | mutual recursion, `Vec::remove` | 7 min | 11.7 GB |
| W30979 | the even numbers of a range, `step_by` and `rev`, `collect` (5 modules) | 16 min | 4.2 GB |
| VE0045 | recursion on slices, `vec![..]`, `insert` (8 modules) | 58 min | 9.0 GB |
| AV0055 | ring buffer: `Vec` with `resize`, `clone`, `map`, `collect` (13 modules) | 90 min | 13.6 GB |
| AV0002 | Bellman-Ford: loops over adjacency lists (8 modules) | 51 min | 14.8 GB |
| AV0009 | search in a tree of boxes | 8 min | 7.0 GB |
| SV0001 | rotation of a tree of boxes | 27 min | 5.3 GB |
| SV0005 | a balancing step of a red-black tree | 14 min | 10.9 GB |
| AV0063 | splay tree (9 modules) | 156 min | 13.1 GB |
| SV0034 | queue of `Rc<RefCell<_>>` cells | 12 min | 10.2 GB |
| SV0004 | insertion into a doubly linked list with `Weak` links (21 modules) | 74 min | 10.2 GB |
| SB0002 | deletion of a range from a rope, a tree of boxes with a `Vec<u8>` in each node (41 modules) | 80 min | 8.5 GB |
| SB0023 | `del_min` of a binomial heap: trees whose children are a `Vec` of trees; recursive functions that take and return owned values (30 modules) | 63 min | 14.1 GB |
| AV0060 | update of a segment tree, a recursive function that takes and returns a tree of boxes by value (29 modules, one execution over several files) | 70 min | 10.6 GB |
| AV0029 | unbounded knapsack: `vec![0; n]`, two nested loops over ranges, reads and writes by index (17 modules) | 36 min | 8.4 GB |
| HS0070 | deletion from a doubly linked list with `Weak` links | 25 min | 12.5 GB |

Times are the sum over the modules and upper bounds: the checks ran side by side on shared servers that load every file over the network. On a laptop with the files on its
own disk, CL0159 takes 40 s, AV0029 15 min and AV0060 37 min. The peak is that of the largest module and counts the mapped `.olean` files (2 to 7 GB, mostly Mathlib).

## Parts of problems

| Folder | What it tests |
| --- | --- |
| `BoxArgs`, `Owned`, `Rc`, `HS0015` | the entry lemma, one example per layout of arguments and results, on the type tables of real problems; the summary of the entry function is a hypothesis |
| `Concat` | the code that `concat`'s summary asks for is the code of a real translation (`&[i64]` and `Vec<i64>`) |
| `Summaries` | the summaries whose conditions name the code of several functions (`contains`, `max`, `min`, sums, counts, `collect`) apply to one real translation, at `i64` and `u64` |
| `Drop` | the drop of the input types of five problems; `prune.py` cuts the drop glue out of a translation |

## Checking a proof

From the root of a VerificationGym checkout. It uses the checkout's own copy of this repository's libraries (`interpreters/rust`), which has to be
as new as the proof, and the modules that the proof imports have to be built there (for example `lake build VGRustAdapterEntry MiniRustTools MiniRustStd`):

```bash
cd <verification-gym>
MEM=6G SECS=3600 <this repository>/scripts/capped.sh lake env lean <this repository>/vg-tests/CL0159/Proof.lean
```

The proofs in several modules import each other as `<ID>.<module>`, so each module is compiled in order into a folder on `LEAN_PATH`.
`AV0029/check.sh`, `AV0055/check.sh`, `AV0060/check.sh`, `AV0063/check.sh`, `SB0002/check.sh`, `SB0023/check.sh`, `VE0045/check.sh` and `W30979/check.sh` do that. For AV0002 and SV0004, the header of `Proof.lean` names the modules in order.

A change of `src/` needs a new check only of the proofs that import a changed module.
