# MiniRustEntry: arguments and results in memory

The bridge between a theorem about Lean values and the machine's bytes. VerificationGym's statements need it, so it belongs to the bare
setup ([`docs/SETUPS.md`](../../docs/SETUPS.md)).

| | What |
| --- | --- |
| `Layout/` | layout predicates: how a value lies in memory (`Rep.…`), for integers, slices, `Vec`, lists and trees of `Box`es, chains and trees of `Rc<RefCell<_>>` |
| `Values/` | per type: encoding and decoding are inverse, the adapter's cells satisfy the layout, a result is read back from the final memory |
| `Call.lean` | the entry function's summary from a summary in the form a call uses |

It imports `MiniRustLean` and `MiniRustCore`.
