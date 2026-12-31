# Auxiliary lemmas of `MiniRustTools` (Speed and Tools)

All 356 lemmas of `src/MiniRustTools/`, grouped by what they do: 340 theorems and 16 simplification procedures (a rewrite rule computed by code), marked as such in the text. 23 belong
to `Speed/`, 333 to the other tools. The summaries of `std` (`src/MiniRustStd/`) are not included.

"Memory" means the list of allocations. A new call or local adds allocations at its end, so many lemmas say that a fact still holds "with more allocations behind".

Some modules contain only tactics or commands and no lemma. In `Speed/`: `Assumption`, `Engine`, `Obtain`, `OmegaMemo`, `OmegaNear`, `Seal`, `Segment`, `Tidy`. In the tools: `Bundles/` (which generates
lemmas for each bundle, such as `X.ptrs_of_fns`) and `Calls/{Apply,Basic,IntVar,OwnTactic,Side,Steps,Walk}`. [`TOOL-TACTICS.md`](TOOL-TACTICS.md) lists the tactics.

| Group | Lemmas |
| --- | --- |
| A1. The fixed part of a machine step, proved once | 9 |
| A2. Evaluate only the code that runs | 6 |
| A3. List cells at an index that is not a literal | 2 |
| A4. Hide a fact from the execution | 3 |
| A5. Well-formedness of a large program, one function at a time | 3 |
| B1. Lookups and writes in the list of allocations | 14 |
| B2. New allocations do not overlap old ones | 6 |
| B3. How much live memory there can be | 5 |
| B4. Nothing leaks: what a call may leave behind | 27 |
| B5. Exits: the machine right after a function returned | 7 |
| B6. Return places | 5 |
| B7. Memory after nodes were freed | 8 |
| B8. Functions that change memory and may allocate, as a relation | 7 |
| C1. Which values a function owns | 8 |
| C2. Ownership across a call | 7 |
| C3. Ownership at the return | 3 |
| C4. What a call leaves on the heap | 17 |
| C5. Values and the blocks they own | 5 |
| C6. The heap is unchanged between two calls | 18 |
| D1. Bytes that represent a value of any type | 14 |
| D2. A value beside a `Vec` that changes | 3 |
| D3. The proof that a struct is encoded field by field | 12 |
| D4. Values that own heap blocks, kept valid during execution | 15 |
| D5. Child pointers | 4 |
| D6. Decoding structs field by field | 7 |
| D7. Alignment as a parameter | 26 |
| D8. `Vec`: header, buffer, growth | 14 |
| D9. Slices and sequences | 12 |
| D10. Fields inside an allocation | 13 |
| D11. Unknown bytes as named variables | 7 |
| E1. The shape of a function as `minimize` writes it | 30 |
| E2. Calls of one, two or three arguments that allocate nothing lasting | 9 |
| E3. Closures with an environment | 13 |
| E4. Closures and functions that allocate | 7 |
| E5. Functions of one reference, and `clone` | 5 |
| E6. Drops | 5 |

## Part A. Speed

Nothing here changes what can be proved. These lemmas make symbolic execution and the final check cheaper, and are used by the engine without being named in a proof.

### A1. The fixed part of a machine step, proved once

`Machine.step` does the same work around every statement (deadlock check, data-race reset, thread choice, lookup of frame and block). These lemmas do it once, so that execution no longer unfolds it at every step.

*In `src/MiniRustTools/Speed/Step.lean`:*

| Lemma | What it says |
| --- | --- |
| `step_run'_single` | One step of a machine with a single enabled thread is "the oracle answers 0, then `stepBody`": deadlock check, race reset, thread choice, and frame and block lookup are done. |
| `stepBody_storageLive_fresh` | `StorageLive` of a local that is not live: allocate its storage, then update the frame. |
| `stepBody_storageLive_live` | `StorageLive` of a local that is already live: free the old storage, then allocate the new one. |
| `stepBody_storageDead_live` | `StorageDead` of a live local: free its storage. |
| `stepBody_storageDead_dead` | `StorageDead` of a local that is not live: only the frame's bookkeeping. |
| `stepBody_stmt` | Any other statement: evaluate it, advance to the next statement, check for data races. |
| `stepBody_terminator` | The block's terminator: evaluate it, then check for data races. |
| `bindK_bindK` | Two nested continuations are one continuation (associativity of the machine's sequencing). |
| `next_stmt_lt` | If the block has a statement at the current index, the frame is not at the end of the block. |

### A2. Evaluate only the code that runs

Simplification procedures. Plain `simp` also simplifies the code after the current statement, before its inputs are known; these make it follow the order of execution.

*In `src/MiniRustTools/Speed/Lazy.lean`:*

| Lemma | What it says |
| --- | --- |
| `lazyRun'` | Unfolds one definition at the head of the machine's code before `simp` goes inside. |
| `lazyMemRun'` | The same for the code of a memory operation. |
| `lazyNdMemRun'` | The same for a memory operation with a free choice (`allocate`). |
| `lazyBindK` | In "first `r`, then `k`", simplifies `r` alone, and `k` only when the result of `r` is known. |
| `lazyCatchK` | The same for code that catches an error. |
| `lazyNdK` | The same inside a memory operation with a free choice. |

### A3. List cells at an index that is not a literal

Simplification procedures. After a call the memory is `cells ++ junk ++ cells`, with an index such as `junk.length + 108`. They skip all cells in front in one step instead of one at a time.

*In `src/MiniRustTools/Speed/ListIndex.lean`:*

| Lemma | What it says |
| --- | --- |
| `setAtIndex` | A write at such an index goes directly to its cell. |
| `getAtIndex` | A lookup at such an index gives that cell directly. |

### A4. Hide a fact from the execution

*In `src/MiniRustTools/Speed/Stage.lean`:*

| Lemma | What it says |
| --- | --- |
| `Hidden.intro` | Wraps a fact so that the execution does not see it (`minirust_hide`). |
| `Hidden.out` | Unwraps it again (`minirust_unhide`). |
| `Hidden.name` | Gives a term a variable as its name, with the equation hidden, so that execution treats it as opaque. |

### A5. Well-formedness of a large program, one function at a time

Used by `minirust_program_defs`: the kernel frees the memory of each function's check before the next.

*In `src/MiniRustTools/Speed/ProgramDefs.lean`:*

| Lemma | What it says |
| --- | --- |
| `wf_forM_cons_ok` | A check over a list succeeds if it does for the head and for the rest. |
| `wf_bind_ok` | A successful check followed by a successful check succeeds. |
| `Program.check_wf_of_parts` | A program is well-formed if its functions are and the rest of it is. |

## Part B. Tools: memory and calls

### B1. Lookups and writes in the list of allocations

Small list facts that find which cell an index means. Most are applied by `minirust_facts`, `minirust_lookup` and `minirust_store`.

*In `src/MiniRustTools/Calls/Facts.lean`:*

| Lemma | What it says |
| --- | --- |
| `List.lt_length_of_getElem?_some` | An allocation found by lookup is in range. |
| `List.getElem_of_getElem?_some` | The same lookup in the form `l[k]` that the executor reads. |

*In `src/MiniRustTools/Calls/Lookup.lean`:*

| Lemma | What it says |
| --- | --- |
| `getElem?_cons_of_pos` | A lookup at a positive index skips the head. |
| `getElem?_cons_of_eq_zero` | A lookup at an index that equals 0, literal or not, is the head. |
| `getElem?_set_of_index_eq` | A lookup at the index just written gives the value written. |
| `getElem?_of_index_eq` | A known lookup also holds at an index that is equal but written differently. |

*In `src/MiniRustTools/Calls/Heap.lean`:*

| Lemma | What it says |
| --- | --- |
| `getElem?_append_of_eq` | A lookup past a prefix of known length is a lookup in the second part. |
| `List.set_set_of_getElem?` | Writing back what a slot already holds changes nothing. |

*In `src/MiniRustTools/Calls/HeapRun.lean`:*

| Lemma | What it says |
| --- | --- |
| `getElem?_cons_pos` | Skips the head at a positive index (as `getElem?_cons_of_pos`). |

*In `src/MiniRustTools/Calls/HeapSplit.lean`:*

| Lemma | What it says |
| --- | --- |
| `List.set_cons_of_pos` | A write at a positive index goes past the head. |
| `List.set_cons_of_eq_zero` | A write at an index that equals 0 replaces the head. |

*In `src/MiniRustTools/Calls/KillAll.lean`:*

| Lemma | What it says |
| --- | --- |
| `List.modify_of_getElem?` | Modifying a known element is writing its new value. |

*In `src/MiniRustTools/Calls/Own.lean`:*

| Lemma | What it says |
| --- | --- |
| `getElem?_set_lt` | A write at or behind position `n` leaves everything before `n` as it was. |

*In `src/MiniRustTools/Closures/Closure.lean`:*

| Lemma | What it says |
| --- | --- |
| `set_env_append` | Puts the memory back into one form after a call replaced the caller's part and the closure's environment. |

### B2. New allocations do not overlap old ones

`Fresh pre a sz`: the new block of `sz` bytes at `a` overlaps no live allocation of `pre`.

*In `src/MiniRustTools/Calls/Heap.lean`:*

| Lemma | What it says |
| --- | --- |
| `Fresh.of_lookup` | Moves `Fresh` to a memory whose live allocations all occur, with the same address and size, in one where it holds. |
| `Fresh.of_noOverlap` | Gets `Fresh` from the allocator's own no-overlap check. |
| `Fresh.of_append` | Fresh for a longer memory means fresh for its first part (from callee to caller). |
| `Fresh.of_set` | Still fresh after an existing allocation's content was changed in place. |
| `Fresh.disjoint` | The new block and a given live allocation are disjoint, as an inequality for `omega`. |
| `Fresh.mono` | A smaller block at the same address is fresh too. |

### B3. How much live memory there can be

`Room A s`: `A` holds disjoint live allocations of `s` bytes together. This bounds the depth of a recursion by the size of the address space.

*In `src/MiniRustTools/Calls/Room.lean`:*

| Lemma | What it says |
| --- | --- |
| `Room.zero` | Every memory has room 0. |
| `Room.of_lookup` | `Room` depends only on the addresses and sizes of live allocations. |
| `Room.append` | More allocations behind do not matter. |
| `Room.push` | One more fresh live allocation adds its size. |
| `Room.le` | The total is at most 2^64. |

### B4. Nothing leaks: what a call may leave behind

`CallJunk n ids junk`: every allocation the call made is a dead local or a heap block listed in `ids`. `NewBut` and `NewIn` say the same while some slots `S` are still in use.

*In `src/MiniRustTools/Calls/Heap.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallJunk.nil` | Holds for no allocations. |
| `CallJunk.cons_iff` | Checks the condition one allocation at a time. |
| `CallJunk.append_iff` | Checks it for two pieces separately. |
| `CallJunk.mono` | More ids may be allowed. |
| `CallJunk.set_heap` | A write into one of the listed heap blocks keeps it. |
| `CallJunk.of_dead` | Dead locals satisfy it for any ids. |
| `CallJunk.of_eq` | The same condition with the first index written differently. |

*In `src/MiniRustTools/Calls/HeapSplit.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallJunk.split` | Takes what a call left apart: dead locals, the one new heap block, dead locals. |

*In `src/MiniRustTools/Calls/Memory.lean`:*

| Lemma | What it says |
| --- | --- |
| `DeadExcept.nil` | "All dead except the listed ones" holds for no allocations. |
| `DeadExcept.cons` | Adds one allocation in front that is dead or listed. |
| `DeadExcept.append` | Adds a list of dead ones in front. |

*In `src/MiniRustTools/Calls/Pack.lean`:*

| Lemma | What it says |
| --- | --- |
| `Allocation.dead_cons` | A dead local in front of dead ones: all dead (for `minirust_pack`). |
| `Allocation.dead_nil` | The empty list is all dead. |

*In `src/MiniRustTools/Calls/Return.lean`:*

| Lemma | What it says |
| --- | --- |
| `forall_mem_nil_iff` | "For all elements of the empty list" is true, in a form `simp` can use. |

*In `src/MiniRustTools/Closures/RefClone.lean`:*

| Lemma | What it says |
| --- | --- |
| `NewBut.callJunk` | With no slot in use, `NewBut` is the leak condition of the call. |
| `NewBut.mono` | More slots and more ids may be allowed. |
| `NewBut.set_dead` | A slot in use dies and leaves the list `S`. |
| `NewBut.set_live` | A write to a slot in use, to a listed heap block or to the caller's memory keeps the condition. |
| `NewBut.append` | Adds what another call left, with its heap blocks. |
| `NewBut.append_dead` | Adds dead locals. |
| `NewBut.append_in` | Adds allocations that satisfy `NewIn`. |
| `NewBut.pre` | Holds at the start, when there are only the caller's allocations. |
| `NewIn.nil` | Holds for no allocations. |
| `NewIn.cons_iff` | Checks one allocation at a time. |
| `NewIn.append_iff` | Checks two pieces separately. |
| `NewIn.of_dead` | Dead locals satisfy it. |
| `NewIn.of_callJunk` | What a call left (`CallJunk`) satisfies it. |

### B5. Exits: the machine right after a function returned

`CallExit`: nothing stays allocated. `CallExitH`: new heap blocks may stay. These lemmas turn one form into another.

*In `src/MiniRustTools/Calls/Heap.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallExit.toH` | An exit that leaves nothing is also an exit of the form with heap blocks. |

*In `src/MiniRustTools/Calls/HeapRun.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallExitH.callExit` | An exit of the heap form without new blocks is a plain exit. |
| `CallExit.exitH` | From the plain exit to the heap form, for use with `HeapRun`. |

*In `src/MiniRustTools/Calls/Return.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallExit.unit` | The exit of a function that returns `()`, without a write to the return place. |

*In `src/MiniRustTools/Closures/Closure.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallExit.unit_junk` | The same, with dead locals behind the caller's memory. |

*In `src/MiniRustTools/Calls/Memory.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallPost.callExit` | A result stated over an abstract memory becomes a plain exit, when the `Vec`'s buffer is in the caller's memory. |
| `CallPost.callExitH` | The same as a heap exit, when the buffer is a new block. |

### B6. Return places

*In `src/MiniRustTools/Calls/Frames.lean`:*

| Lemma | What it says |
| --- | --- |
| `RetSlot.elim0` | The return place of `()`: an empty live allocation. |

*In `src/MiniRustTools/Types/Literals.lean`:*

| Lemma | What it says |
| --- | --- |
| `RetSlot.elim2` | A 2-byte return place, its bytes as variables. |
| `RetSlot.elim32` | A 32-byte return place (a pair of slices), its bytes as variables. |

*In `src/MiniRustTools/Closures/Closure.lean`:*

| Lemma | What it says |
| --- | --- |
| `RetSlot.swap` | The return place is still there after a call changed the memory in front of it. |

*In `src/MiniRustTools/Types/VecGrowth.lean`:*

| Lemma | What it says |
| --- | --- |
| `VecBuf.ne_slot` | The return place, on the stack, is not the `Vec`'s buffer, on the heap. |

### B7. Memory after nodes were freed

`killAll A ids`: the memory `A` with the allocations `ids` dead, for example after a list was dropped.

*In `src/MiniRustTools/Calls/KillAll.lean`:*

| Lemma | What it says |
| --- | --- |
| `killAll_nil` | Freeing nothing changes nothing. |
| `length_killAll` | The number of allocations stays the same. |
| `killAll_getElem?_of_not_mem` | An allocation that is not in `ids` is unchanged. |
| `killAll_getElem?_some` | The same for an allocation whose lookup is known. |
| `killAll_getElem?` | Every allocation at once: dead if in `ids`, else unchanged. |
| `killAll_append` | Freed nodes in the first part of the memory do not touch the rest. |
| `killAll_append_ids` | Freeing two groups is freeing one, then the other. |
| `ListAt.lt` | The nodes of a linked list are allocations of the memory. |

### B8. Functions that change memory and may allocate, as a relation

`HeapRun`: called in the memory `pre`, the function leaves one of the memories `E i` and the new blocks `N i`. `News`: these new blocks lie in the memory.

*In `src/MiniRustTools/Calls/HeapRun.lean`:*

| Lemma | What it says |
| --- | --- |
| `News.nil` | No new blocks. |
| `News.frame` | The new blocks are found again after changes before them and with others behind. |
| `News.shift` | The same in a memory written in any form. |
| `HeapRun.append` | The relation holds with more allocations behind. |
| `HeapRun.mono` | A function may be said to touch more than it does. |
| `HeapRun.call` | Makes the relation a summary for `minirust_call_h`. |
| `Touches.append` | "Only these ids change" holds with more allocations behind. |

## Part C. Tools: ownership of heap values

For functions that own boxes, vectors or trees and pass them between calls. `Own c pre X es`: the function took the blocks `c` from its caller's memory `pre` and now, in the memory `X`, owns exactly the values `es`.

### C1. Which values a function owns

*In `src/MiniRustTools/Calls/Own.lean`:*

| Lemma | What it says |
| --- | --- |
| `Own.start` | At the start it owns the values it was given. |
| `Own.nothing` | A function that takes nothing owns nothing at its start. |
| `Own.of_holds` | The values in another order, or one of them taken apart. |
| `Own.front` | Moves one value to the front of the list. |
| `Own.has` | One of the owned values is in the memory. |
| `Own.step` | Only the function's own stack allocations changed: it owns the same values. |
| `Own.store` | The function writes to a heap block that it owns. |
| `Own.seg` | The part of the memory that belongs to the caller. |

### C2. Ownership across a call

*In `src/MiniRustTools/Calls/Own.lean`:*

| Lemma | What it says |
| --- | --- |
| `Own.call` | The central rule: a call takes the first values and leaves others; the rest is still owned. |
| `Own.owned` | The same, with the result written to a local. |
| `Own.ownedL` | The same, when the call also changes one local through a reference (a `Vec`'s 24-byte header, say). |
| `Own.more` | After a call that takes nothing. |
| `Own.after` | After a call that takes nothing and writes its result to a local. |
| `Own.newCell` | After a call that made one heap block (`Box::new_uninit`). |
| `Own.dropped` | After the drop of a value: its blocks are dead, the other values are still owned. |

### C3. Ownership at the return

*In `src/MiniRustTools/Calls/Own.lean`:*

| Lemma | What it says |
| --- | --- |
| `Own.ret` | The result is written to the caller's return place. |
| `Own.exit` | At the return, what is left on the heap belongs to the values still owned. |
| `Own.exit'` | The same, with the caller's part of the memory written first. |

### C4. What a call leaves on the heap

`LeftOwn c X M es`: a call that took the blocks `c` of `X` left the values `es` in `M`. `Remains`: the caller's memory after the blocks `c` were taken.

*In `src/MiniRustTools/Calls/Own.lean`:*

| Lemma | What it says |
| --- | --- |
| `LeftOwn.dead` | A call that leaves the heap as it was. |
| `LeftOwn.one` | A call that made one heap block, owned by its result. |
| `LeftOwn.new` | A call that made several blocks, all owned by its result. |
| `LeftOwn.kill` | A call that frees the blocks it took. |
| `LeftOwn.write` | A call that wrote to one of the blocks it took and left all of them live. |
| `LeftOwn.fresh` | After a call that took nothing: the old memory, then what the call added. |
| `LeftOwn.of_app` | From the parts of a function that freed some blocks, kept some and made some. |
| `LeftOwn.of_parts` | The same from the final memory, stated allocation by allocation. |
| `Left.seg` | The memory after a call, split into the old part and the new allocations. |
| `Remains.nil` | No allocations before, none after. |
| `Remains.cons` | A stack allocation in front is unchanged. |
| `Remains.app` | Splits along a concatenation. |
| `Remains.slot` | A stack allocation of the caller is unchanged after a drop. |
| `Remains.noStack` | A part without live locals has none afterwards. |

*In `src/MiniRustTools/Closures/OwnedCall.lean`:*

| Lemma | What it says |
| --- | --- |
| `CallExitH.owned` | A `clone` of an owned value is a call that takes nothing. |
| `Takes1At.takes` | From a statement about one function body to one about a function of the program: one owned argument. |
| `Takes2At.takes` | The same for two owned arguments. |

### C5. Values and the blocks they own

`Holds X es S`: the values `es` own the blocks `S` of `X`, no block twice.

*In `src/MiniRustTools/Calls/Own.lean`:*

| Lemma | What it says |
| --- | --- |
| `Holds.append` | Two groups of values own two groups of blocks. |
| `Holds.frame` | Depends only on the blocks owned: other changes do not matter. |
| `Holds.lt` | Every owned block is in the memory. |
| `Holds.good` | The first value's layout is well-behaved (`GoodV`). |
| `HeapCell.good` | The same for a raw heap block. |

### C6. The heap is unchanged between two calls

`SameHeap X Y`: same heap allocations, only stack allocations differ. `NoStack J`: no local in `J` is live. The tactics of `Calls/OwnTactic.lean` apply these piece by piece.

*In `src/MiniRustTools/Calls/Own.lean`:*

| Lemma | What it says |
| --- | --- |
| `SameHeap.refl` | A memory and itself. |
| `SameHeap.trans` | Two changes in a row. |
| `SameHeap.app` | With the same part in front. |
| `SameHeap.app_left` | With the same part behind. |
| `SameHeap.cons` | With a stack allocation in front of each, equal or not. |
| `SameHeap.cons_same` | With the same allocation in front. |
| `SameHeap.nil_cons` | One new stack allocation at the end. |
| `SameHeap.nil_app` | New dead locals at the end, then more. |
| `SameHeap.nil_all` | Only dead locals are new. |
| `SameHeap.to_app` | New stack allocations behind a given part. |
| `SameHeap.set` | A write to the return place. |
| `SameHeap.ret` | The same, with other allocations behind. |
| `NoStack.nil` | Holds for no allocations. |
| `NoStack.cons` | Adds a dead allocation. |
| `NoStack.consH` | Adds a heap allocation. |
| `NoStack.app` | Two parts together. |
| `NoStack.of_dead` | Dead locals satisfy it. |
| `NoStack.of_junk` | What a call left (`CallJunk`) satisfies it. |

## Part D. Tools: values and types

### D1. Bytes that represent a value of any type

`TypedAt pre ty v bs`: the bytes `bs` are the value `v` of type `ty`, valid in the memory `pre`. It replaces decoding, encoding and checking when the type is a parameter. `TypedBytes` is the version for values without pointers.

*In `src/MiniRustTools/Types/TypedAt.lean`:*

| Lemma | What it says |
| --- | --- |
| `TypedBytes.at` | A value without pointers is valid in every memory. |
| `TypedAt.int` | An integer that fits its type. |
| `TypedAt.bool` | A `bool`. |
| `TypedAt.optBox` | An `Option<Box<T>>` that is null or points to a live block. |
| `TypedAt.tuple` | A struct, from its fields; its padding is uninitialised. |
| `typedAt_node` | A tree or list node: integers and child pointers. |
| `Ty.meta_kind_of_sized` | A sized type's pointer carries no metadata. |

*In `src/MiniRustTools/Types/Tuple.lean`:*

| Lemma | What it says |
| --- | --- |
| `TypedAt.unit` | The value `()`. |
| `TypedAt.tuple1` | A struct with one field that fills it, such as a closure's argument `(x,)`. |
| `TypedAt.tuple01` | A struct with an empty field before the one that fills it: `((), x)`. |

*In `src/MiniRustTools/Closures/RefCallIn.lean`:*

| Lemma | What it says |
| --- | --- |
| `TypedAt.ref` | A reference to part of a live allocation. |
| `TypedAt.raw` | A raw pointer. |

*In `src/MiniRustTools/Types/Append.lean`:*

| Lemma | What it says |
| --- | --- |
| `TypedAt.append` | Stays valid with more allocations behind. |

*In `src/MiniRustTools/Closures/Closure.lean`:*

| Lemma | What it says |
| --- | --- |
| `TypedAt.of_take` | Stays valid in any memory that starts with the one it is valid in. |

### D2. A value beside a `Vec` that changes

`TypedBeside`: the value stays valid whatever happens to the `Vec`'s header and buffer.

*In `src/MiniRustTools/Types/Append.lean`:*

| Lemma | What it says |
| --- | --- |
| `TypedBeside.of_all` | Holds for a value that is valid everywhere. |
| `TypedBeside.self` | Gives back validity in the present memory. |
| `TypedBeside.append` | Holds with more allocations behind. |

### D3. The proof that a struct is encoded field by field

Steps towards `TypedAt.tuple`; rarely needed alone. `FieldsAt`: the fields hold the given values.

*In `src/MiniRustTools/Types/TypedAt.lean`:*

| Lemma | What it says |
| --- | --- |
| `FieldsAt.cons` | Adds one field, from its size, offset and bytes. |
| `FieldsAt.length` | As many values as fields. |
| `FieldsAt.zip` | For every field: its size, its bounds and its value. |
| `fieldsAt_node` | The fields of a node of integers and child pointers. |
| `writes_eq` | Writing every field at its place gives the struct's bytes. |
| `foldlM_writes` | The encoding loop of a struct gives exactly those bytes. |
| `abi_fields` | Each field is ABI-compatible with itself. |
| `retag_fields` | Retagging every field changes nothing. |
| `inRange_false` | When a byte is outside a range, as inequalities. |
| `sizeN_enum` | The size of an enum type. |
| `drop_i64Bytes` | Nothing is left after the 8 bytes of an `i64`. |
| `drop_optPtrBytes` | Nothing is left after the 8 bytes of a pointer. |

### D4. Values that own heap blocks, kept valid during execution

`HeapIn X Z`: every heap block of `X` is unchanged in `Z`. `TypedH`: a value valid wherever the heap blocks of `X` are.

*In `src/MiniRustTools/Types/TypedHeap.lean`:*

| Lemma | What it says |
| --- | --- |
| `HeapIn.refl` | A memory and itself. |
| `HeapIn.trans` | Two changes in a row. |
| `HeapIn.of_same` | From an unchanged heap (`SameHeap`). |
| `HeapIn.append` | With more allocations behind. |
| `HeapIn.nil` | The empty memory asks for nothing. |
| `HeapIn.app` | With the same part in front. |
| `HeapIn.cons` | With a stack allocation in front. |
| `HeapIn.cons_same` | With the same allocation in front. |
| `TypedH.of_at` | Gets `TypedH` from validity in all such memories. |
| `TypedH.at` | Uses `TypedH` in the memory at hand. |
| `decodeKnown` | Simplification procedure: the decoding of a value known by a `TypedH` hypothesis. |
| `encodeKnown` | The same for its encoding. |
| `abiKnown` | The same for its ABI check. |
| `retagKnown` | The same for its retagging. |
| `checkKnown` | The same for its validity check. |

### D5. Child pointers

`BoxTarget sz A c`: the pointer `c` is null or points to a live block of `sz` bytes. `minirust_call_side` applies these.

*In `src/MiniRustTools/Types/BoxSide.lean`:*

| Lemma | What it says |
| --- | --- |
| `BoxTarget.of_lookup` | From the lookup of the block it points to. |
| `BoxTarget.set` | A write to another allocation keeps it. |

*In `src/MiniRustTools/Types/TypedAt.lean`:*

| Lemma | What it says |
| --- | --- |
| `BoxTarget.append` | Holds with more allocations behind. |
| `Rep.otree_boxTarget` | The root pointer of a tree of boxes is one. |

### D6. Decoding structs field by field

*In `src/MiniRustTools/Types/DecodeFields.lean`:*

| Lemma | What it says |
| --- | --- |
| `decodeFields_nil` | No fields: the empty list of values. |
| `decodeFields_cons` | Decodes one field, then the others. |
| `decodeFields_eq` | This loop is the interpreter's own decoding of the fields. |
| `decode_tupleN` | Decodes a struct of three fields or more with this loop. |

*In `src/MiniRustTools/Types/ElemAlign.lean`:*

| Lemma | What it says |
| --- | --- |
| `decode_tuple1` | Decodes a struct of one field. |
| `decode_tuple2` | Decodes a struct of two fields. |
| `Ty.expectSize_eq` | The interpreter's size query, as a plain case distinction. |

### D7. Alignment as a parameter

`ElemAlign al`: `al` is 1, 2, 4 or 8. `std` passes an alignment as an enum with one variant per power of two; these lemmas handle it without a case split. The command `minirust_unfolded` derives 20 further forms from them (`decode_align`, `encode_align`, …) with the enum type written out, for the simp set.

*In `src/MiniRustTools/Types/ElemAlign.lean`:*

| Lemma | What it says |
| --- | --- |
| `ElemAlign.pos` | The alignment is positive. |
| `ElemAlign.le` | It is at most 8. |
| `decode_alignTy` | The 8 bytes of `al` decode to the variant `al`. |
| `decode_alignTy0` | The same for the bytes as execution writes them when it knows `al < 256`. |
| `decode_alignTy_1`, …, `decode_alignTy_14` | The same two facts for each way in which the bytes' type can be written, since `simp` compares types as written. |
| `encode_alignTy`, `encode_alignTy1` | The variant `al` encodes to those bytes (two spellings of the type). |
| `check_alignTy` | The variant is a valid value. |
| `retag_alignTy` | Retagging it changes nothing. |
| `decodeAlignLater` | Simplification procedure: waits with decoding an alignment until its bytes are known. |

*In `src/MiniRustTools/Types/VecLayout.lean`:*

| Lemma | What it says |
| --- | --- |
| `ElemAlign.pow2` | It is a power of two. |

*In `src/MiniRustTools/Types/Tuple.lean`:*

| Lemma | What it says |
| --- | --- |
| `alignTo_self` | A size that is a multiple of the alignment needs no rounding. |
| `size_padded` | The same in the form in which the executor computes a struct's size. |

### D8. `Vec`: header, buffer, growth

`VecBuf sz al A cap p d`: the buffer `d` of a `Vec` of capacity `cap` behind the pointer `p`. `vecFree`: the memory after the buffer is freed.

*In `src/MiniRustTools/Types/VecLayout.lean`:*

| Lemma | What it says |
| --- | --- |
| `vecPtr_length` | The buffer pointer has 8 bytes. |
| `vecHdr_length` | The header's length: 16 bytes and the pointer. |
| `VecBuf.length` | The buffer has `sz * cap` bytes. |
| `VecBuf.le` | They are at most `i64::MAX`. |
| `VecBuf.frame` | Depends on one allocation only: other changes do not matter. |
| `VecBuf.append` | Holds with more allocations behind. |
| `Rep.vec_iff` | The entry lemma's description of a `Vec` is the same as header, buffer and elements. |

*In `src/MiniRustTools/Types/Append.lean`:*

| Lemma | What it says |
| --- | --- |
| `VecBuf.lt_length` | The buffer is an allocation of the memory. |
| `vecFree_append` | Freeing the buffer does not touch allocations behind. |

*In `src/MiniRustTools/Types/VecGrowth.lean`:*

| Lemma | What it says |
| --- | --- |
| `vecFree_get` | Freeing the buffer changes no other allocation. |
| `minCap_pos` | `std`'s smallest capacity is at least 1. |
| `minCap_le` | It is at most 8. |
| `le_growCap` | The new capacity is enough for the elements needed. |

*In `src/MiniRustTools/Drop/Slice.lean`:*

| Lemma | What it says |
| --- | --- |
| `vecFree_length` | The number of allocations stays the same. |

### D9. Slices and sequences

`SliceRef sz al A n q`: the memory holds `n` elements behind the pointer `q`.

*In `src/MiniRustTools/Types/SliceRef.lean`:*

| Lemma | What it says |
| --- | --- |
| `SliceRef.append` | Holds with more allocations behind. |
| `SliceRef.frame` | Depends on one allocation only. |
| `VecBuf.sliceRef` | The first `n` elements of a `Vec`'s buffer are a slice. |

*In `src/MiniRustTools/Closures/RefClone.lean`:*

| Lemma | What it says |
| --- | --- |
| `SliceRef.drop` | The elements from `j` on are a slice. |
| `Rep.seq_get` | Element `i` of a sequence: its bytes, and its blocks are among the sequence's. |
| `Rep.seq_take_succ` | The first `j` elements and the next one are the first `j + 1`. |

*In `src/MiniRustTools/Types/SliceI32.lean`:*

| Lemma | What it says |
| --- | --- |
| `i32Bytes_length` | An `i32` has 4 bytes. |
| `i32Data_length` | `n` of them have `4 * n` bytes. |
| `i32Data_split` | The bytes before, of, and after element `k`. |
| `i32Data_take_length` | The length of the part before element `k`. |
| `i32Data_load` | Reading 4 bytes at `4 * k` gives element `k`. |
| `i32Data_set` | Writing 4 bytes there replaces element `k`. |

### D10. Fields inside an allocation

Execution reads a field with `drop`/`take` and writes it byte by byte; these turn both back into the field.

*In `src/MiniRustTools/Types/Field.lean`:*

| Lemma | What it says |
| --- | --- |
| `List.drop_length_add` | Dropping a prefix and `i` more drops `i` from the rest. |
| `List.drop_add_length` | The same with the sum in the other order. |
| `Int.toNat_add_add_sub` | The offset of a field inside a value inside an allocation. |
| `List.set8` | Eight single-byte writes in a row replace those 8 bytes. |
| `List.set8_sub` | The same at an index of the form `a - d`. |
| `List.set8_zero` | The same at the start of a buffer. |
| `List.set8_of_length` | The same for a list of exactly 8 bytes. |
| `signed64_emod_emod` | A stored `i64` that was read and is written back has the same bytes. |
| `signed32_emod_emod` | The same for `i32`. |

*In `src/MiniRustTools/Types/TypedBytes.lean`:*

| Lemma | What it says |
| --- | --- |
| `drop_append_of_eq` | Dropping past a known first part. |
| `replicate_eq_nil` | Zero copies of a value are the empty list. |
| `reduceDropConsAdd` | Simplification procedure: skips literal bytes when the count is a literal plus a variable. |
| `reduceReplicateNil` | Simplification procedure: removes padding whose length `omega` proves to be 0. |

### D11. Unknown bytes as named variables

A list or an array of which only the length is known becomes that many variables.

*In `src/MiniRustTools/Types/Literals.lean`:*

| Lemma | What it says |
| --- | --- |
| `Bytes.eight`, `Bytes.sixteen`, `Bytes.twentyfour` | A list of 8, 16 or 24 bytes. |
| `Bytes.oneArray`, `Bytes.fourArray`, `Bytes.eightArray`, `Bytes.sixteenArray` | An array of 1, 4, 8 or 16 bytes. |

## Part E. Tools: closures, `clone` and drops

Library functions such as `map` or `sort_by` call code of the program. Their summaries take what that code does as a hypothesis, stated with the relations below.

### E1. The shape of a function as `minimize` writes it

For each of five shapes, six equations read one field from the function. They are in the simp set, so execution uses them by itself.

*In `src/MiniRustTools/Closures/RefCall.lean`:*

| Lemma | What it says |
| --- | --- |
| `refFn_locals`, `refFn_args`, `refFn_ret`, `refFn_cc`, `refFn_start`, `refFn_iw` | A function of one argument: its locals, arguments, return place, calling convention, start block and implicit writes. |

*In `src/MiniRustTools/Closures/Closure.lean`:*

| Lemma | What it says |
| --- | --- |
| `fn2_locals`, `fn2_args`, `fn2_ret`, `fn2_cc`, `fn2_start`, `fn2_iw` | The same for a function of two arguments. |
| `fn3_locals`, `fn3_args`, `fn3_ret`, `fn3_cc`, `fn3_start`, `fn3_iw` | The same for three arguments. |

*In `src/MiniRustTools/Drop/Glue.lean`:*

| Lemma | What it says |
| --- | --- |
| `glueFn_locals`, `glueFn_args`, `glueFn_ret`, `glueFn_cc`, `glueFn_start`, `glueFn_iw` | The same for the drop glue of a type. |

*In `src/MiniRustTools/Drop/Slice.lean`:*

| Lemma | What it says |
| --- | --- |
| `sliceGlueFn_locals`, `sliceGlueFn_args`, `sliceGlueFn_ret`, `sliceGlueFn_cc`, `sliceGlueFn_start`, `sliceGlueFn_iw` | The same for the drop glue of a slice. |

### E2. Calls of one, two or three arguments that allocate nothing lasting

`Run1`, `Run2`, `Run3` are about a function body; `Fn1To`, `Fn2To`, `Fn3To` about a function of the program: called on these bytes it returns `res` and leaves the memory `post`.

*In `src/MiniRustTools/Closures/RefCallIn.lean`:*

| Lemma | What it says |
| --- | --- |
| `Run1.append`, `Fn1To.append` | Hold with more allocations behind. |
| `Run1.mono` | Fewer return places may be allowed. |

*In `src/MiniRustTools/Closures/Closure.lean`:*

| Lemma | What it says |
| --- | --- |
| `Run2.append`, `Fn2To.append`, `Run3.append`, `Fn3To.append` | The same for two and three arguments. |
| `Run2.mono`, `Run3.mono` | The same for two and three arguments. |

### E3. Closures with an environment

`ClosureTo`: one argument. `FoldClosureTo`: an accumulator and an item. `PredTo`: the predicate of a `filter`. `EnvDropsTo`: the drop of the environment. `FoldRow`: all calls of a loop.

*In `src/MiniRustTools/Closures/Closure.lean`:*

| Lemma | What it says |
| --- | --- |
| `ClosureTo.append` | Holds with more allocations behind. |
| `ClosureTo.call` | Makes it a summary for a caller whose locals hold the environment. |
| `ClosureTo.at` | The same for a memory in the middle of an execution. |
| `FoldClosureTo.append` | Holds with more allocations behind. |
| `FoldClosureTo.call` | Makes it a summary. |
| `FoldClosureTo.at` | The same in the middle of an execution. |
| `EnvDropsTo.intro` | Proves it for a known glue function, from its drops at each place. |
| `EnvDropsTo.append` | Holds with more allocations behind. |
| `EnvDropsTo.call` | Makes it a summary. |
| `FoldRow.length_eq` | The loop leaves the number of the caller's allocations as it was. |
| `FoldRow.append` | Holds with more allocations behind. |

*In `src/MiniRustTools/Closures/Predicate.lean`:*

| Lemma | What it says |
| --- | --- |
| `PredTo.append` | Holds with more allocations behind. |
| `PredTo.call` | Makes it a summary. |

### E4. Closures and functions that allocate

`Fn2ToH` states a postcondition on the result, since the addresses of new blocks are not known beforehand. `HeapStep`: how memory changes when an accumulator owns blocks.

*In `src/MiniRustTools/Closures/HeapCall.lean`:*

| Lemma | What it says |
| --- | --- |
| `Fn2ToH.mono` | The postcondition may be weakened. |
| `Fn2ToH.append` | Holds with more allocations behind. |
| `Fn2To.toH` | A call that allocates nothing is a special case. |
| `CallExitTo.mono` | The postcondition of an exit may be weakened. |
| `CallExitH.to` | Turns a summary's heap exit into this form. |

*In `src/MiniRustTools/Closures/ClosureHeap.lean`:*

| Lemma | What it says |
| --- | --- |
| `HeapStep.refl` | A step that changes nothing. |
| `HeapStep.trans` | Two calls in a row. |

### E5. Functions of one reference, and `clone`

`RefCallTo`: called on a reference, returns a value and changes nothing (`i64::clone`). `RefCallIn`: the value may contain pointers. `RefCloneTo`: returns a copy in new heap blocks.

*In `src/MiniRustTools/Closures/RefCall.lean`:*

| Lemma | What it says |
| --- | --- |
| `RefCallTo.whole` | For a value that is a whole allocation (a local). |

*In `src/MiniRustTools/Closures/RefCallIn.lean`:*

| Lemma | What it says |
| --- | --- |
| `RefCallIn.append` | Holds with more allocations behind. |
| `RefCallIn.call` | Makes it a summary. |
| `RefCallIn.at` | The same in the middle of an execution. |

*In `src/MiniRustTools/Closures/RefClone.lean`:*

| Lemma | What it says |
| --- | --- |
| `RefCallTo.cloneTo` | A function that returns a plain value is a `clone` that owns no blocks. |

### E6. Drops

`DropsTo`: the drop glue turns the memory `pre` into `post`. `DropsSliceTo`: the same for the elements of a slice. `LiveAt`: an allocation is live, with its address and size.

*In `src/MiniRustTools/Drop/Glue.lean`:*

| Lemma | What it says |
| --- | --- |
| `DropsTo.append` | Holds with more allocations behind. |
| `DropsTo.length_eq` | The number of the caller's allocations stays the same. |
| `LiveAt.append` | Holds with more allocations behind. |

*In `src/MiniRustTools/Drop/Slice.lean`:*

| Lemma | What it says |
| --- | --- |
| `DropsSliceTo.append` | Holds with more allocations behind. |
| `DropsSliceTo.length_eq` | The number of the caller's allocations stays the same. |
