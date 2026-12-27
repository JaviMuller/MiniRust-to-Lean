# MiniRustTools: faster proofs and shared proof steps

Optional. Nothing here adds a rule to the program logic: an agent without it can prove the same theorems, with more work and more time.

| Directory | What | Condition ([`docs/SETUPS.md`](../../docs/SETUPS.md)) |
| --- | --- | --- |
| `Speed/` | the same execution in less time or memory. `Engine` makes `minirust_step` faster without a change to a proof; `Stage` (one execution over several files), `Seal` and `ProgramDefs` are commands and tactics for large proofs | speed |
| `Calls/` | many calls in one function: walk to a call, prove a summary's side conditions, follow lookups through the callee's allocations, keep the context and the memory small (`Walk`, `Pack`), new heap blocks, close at the return; the owned values of a function that moves them between calls (`Own`, `OwnTactic`) | tools |
| `Bundles/` | summaries that hold in every program with the same function bodies (`minirust_library`, `minirust_open`); which functions of a program have one (`#minirust_find_bundles`, `Find`) | tools |
| `Types/` | values whose type is a parameter: size and alignment as variables, `Vec`, slices, structs; lists of a known number of bytes (`Literals`) | tools |
| `Closures/`, `Drop/` | what a closure, a `clone` or a drop does to memory, as a relation that a summary takes as a hypothesis (`HeapCall`: also for closures that change the heap; `OwnedCall`: functions that take owned values) | tools |

`Speed/` uses nothing from the other directories. It imports `MiniRustLean`, `MiniRustCore` and `MiniRustEntry`.
