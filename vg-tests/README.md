# vg-tests: VerificationGym problems as tests of the proof layer

VerificationGym is a benchmark that agents solve themselves, so no proof of one of its problems is in it. The proofs here test that this
repository's proof layer and library are enough for real problems. Nothing in `src/` depends on them, and `lake build` does not build
them: they also need a VerificationGym checkout with the Rust adapter's entry lemma (`adapters/rust/minirust`).

## Whole problems

Each folder proves `Impl.Correct` for the problem's Rust translation: `Proof.lean`, in some folders with the modules it imports.
`program.json`, `types.json` and `program.names` are copies of VerificationGym's `Problems/<ID>/rust/`.

| Problem | What it exercises | Time | Peak memory |
| --- | --- | --- | --- |
| SB0032 | integer methods | 1 min | |
| CL0159 | integer methods; the shortest example of a whole proof | 40 s | 7.3 GB, of which 0.7 GB the proof and the rest mapped Mathlib files |
| SB0027 | integer methods | | |
| SB0030 | a `Vec` by value, `slice::swap` | 8 min | 10.8 GB |
| SV0022 | five recursive functions | 8 min | 19.4 GB |
| ACSL0036 | a loop over a slice | | |
| W30263 | mutual recursion, `Vec::remove` | 5 min | 26 GB |
| W30979 | the even numbers of a range, `step_by` and `rev`, `collect` (5 modules) | 18 min | 5.7 GB |
| VE0045 | recursion on slices, `vec![..]`, `insert` (8 modules) | 122 min | 27.1 GB |
| AV0055 | ring buffer: `Vec` with `resize`, `clone`, `map`, `collect` (13 modules) | 106 min | 14.0 GB |
| AV0002 | Bellman-Ford: loops over adjacency lists (8 modules) | 83 min | 25.6 GB |
| AV0009 | search in a tree of boxes | 10 min | |
| SV0001 | rotation of a tree of boxes | | |
| SV0005 | a balancing step of a red-black tree | 62 min | 4.6 GB |
| AV0063 | splay tree (9 modules) | about 12 h | 14.4 GB |
| SV0034 | queue of `Rc<RefCell<_>>` cells | | |
| SV0004 | insertion into a doubly linked list with `Weak` links (21 modules) | 138 min | 18.6 GB |
| SB0002 | deletion of a range from a rope, a tree of boxes with a `Vec<u8>` in each node (42 modules) | 244 min | 8.9 GB |
| SB0023 | `del_min` of a binomial heap: trees whose children are a `Vec` of trees; recursive functions that take and return owned values (30 modules) | 126 min | 24.6 GB |
| HS0070 | deletion from a doubly linked list with `Weak` links | 49 min | 22.6 GB |

Times are the sum over the modules on one machine, for orientation. An empty cell was not recorded.

## Parts of problems

| Folder | What it tests |
| --- | --- |
| `BoxArgs`, `Owned`, `Rc`, `HS0015` | the entry lemma, one example per layout of arguments and results, on the type tables of real problems; the summary of the entry function is a hypothesis |
| `Concat` | the code that `concat`'s summary asks for is the code of a real translation (`&[i64]` and `Vec<i64>`) |
| `Summaries` | the summaries whose conditions name the code of several functions (`contains`, `max`, `min`, sums, counts, `collect`) apply to one real translation, at `i64` and `u64` |
| `Drop` | the drop of the input types of five problems; `prune.py` cuts the drop glue out of a translation |

## Checking a proof

From the Rust adapter's folder of a VerificationGym checkout, with this repository built:

```bash
cd <verification-gym>/adapters/rust/minirust
MEM=6G SECS=3600 <this repository>/scripts/capped.sh lake env lean <this repository>/vg-tests/CL0159/Proof.lean
```

The proofs in several modules import each other as `<ID>.<module>`, so each module is compiled in order into a folder on `LEAN_PATH`.
`AV0055/check.sh`, `AV0063/check.sh`, `SB0002/check.sh`, `SB0023/check.sh`, `VE0045/check.sh` and `W30979/check.sh` do that. For AV0002 and SV0004, the header of `Proof.lean` names the modules in order.

A change of `src/` needs a new check only of the proofs that import a changed module.
