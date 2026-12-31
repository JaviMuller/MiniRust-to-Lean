# Tactics and commands of `MiniRustTools` (Speed and Tools)

All 88 tactics and commands of `src/MiniRustTools/`, grouped by what they do: 12 in `Speed/` and 76 in the other tools. The 34 essential ones of `MiniRustCore` and of the importer are in Part C, because
everything else builds on them. The library of `std` summaries (`src/MiniRustStd/`) is not included.

- **Used in:** in how many files of `vg-tests/` + of `src/MiniRustStd/` the tactic is written out. `0 + 0` often means that other tactics call it.
- **Command:** stands on its own line, outside a proof. Everything else is used inside a proof.
- The lemmas behind the tactics are in [`TOOL-LEMMAS.md`](TOOL-LEMMAS.md). How a whole proof is built: [`PROOF-TACTICS.md`](PROOF-TACTICS.md).

## The tactics to know first

A usual proof of a function's summary needs only these, in this order:

```lean
minirust_open hb hp                      -- where the functions are, and their code
minirust_facts                           -- what the hypotheses say about memory
minirust_walk_at [f] h entering k        -- up to a call of `f`, and past it with its summary `h`
minirust_run                             -- the rest of the body
minirust_return_any                      -- close at the return
```

Loops add `minirust_walk_to_block b s`, new heap memory adds `minirust_call_h_at` and `minirust_split_new`, and very long executions add `stage`.

## Overview

| Group | Tactics and commands |
| --- | --- |
| A1. Faster versions of tactics you already use | automatic |
| A2. Cut a long execution into parts | 4 |
| A3. Keep the goal small | 7 |
| A4. Large programs | 1 |
| B1. Bundles: the functions a proof is about | 6 |
| B2. Facts and context before the first step | 6 |
| B3. Execute up to a place | 7 |
| B4. Apply the summary of a called function | 8 |
| B5. After a call that left new heap memory | 3 |
| B6. Find a cell in the memory | 6 |
| B7. Prove that nothing leaks | 7 |
| B8. Close the proof at the return | 9 |
| B9. Functions that own heap values | 16 |
| B10. Values and types | 7 |
| B11. Side conditions that a call proves by itself | 1 |
| C1. Load a program | 6 |
| C2. Execute | 12 |
| C3. Calls and returns | 6 |
| C4. Arithmetic, contradictions, names | 7 |
| C5. Termination | 3 |

## Part A. Speed (optional)

These save time and memory. They do not make a new kind of proof possible in principle, but large proofs need some of them in practice.

### A1. Faster versions of tactics you already use

Nothing to call: importing `MiniRustTools.Speed.Engine` is enough. If the faster way finds nothing, Lean's own version still runs (`assumption` gives it a limited amount of work).

| Module | What becomes faster | How |
| --- | --- | --- |
| `Speed/Lazy.lean` | every step | `simp` simplifies only the code that runs now. This is by far the largest gain |
| `Speed/Step.lean` | every step | the fixed part of a machine step is one lemma instead of being unfolded |
| `Speed/ListIndex.lean` | every step after a call | goes directly to a cell of a long list of allocations |
| `Speed/OmegaMemo.lean` | arithmetic inside a step | remembers `omega`'s answers from one step to the next |
| `Speed/Segment.lean` | `minirust_run`, `minirust_steps_to…`, `minirust_walk…` | makes every 24 steps a theorem of their own, and clears useless facts after each step (less memory at the end) |
| `Speed/OmegaNear.lean` | `omega` | tries the hypotheses connected to the goal first |
| `Speed/Assumption.lean` | `assumption` | compares without unfolding the memory first |
| `Speed/Obtain.lean` | `obtain` with a long pattern | takes the pattern apart as one proof term |

### A2. Cut a long execution into parts

*In `src/MiniRustTools/Speed/Stage.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `stage => tacs` | Runs `tacs` and stores the goal that is left, with its hypotheses, as a statement. The next declaration or file goes on from it. | An execution takes many minutes, and every attempt at its end repeats the beginning. | 31 + 0 |
| `stage_intro A` | Starts the next part: the stored goal, with the same names. | First line of the declaration after a `stage`. | 31 + 0 |
| `minirust_split => tacs` | Proves the rest of the goal as a theorem of its own, inside the same proof. | Memory peaks at the end of one long proof. | 1 + 0 |

*In `src/MiniRustTools/Speed/Seal.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_sealed tacs` | Runs `tacs`, then splits the finished proof into auxiliary theorems. | The steps work, but the kernel's check at the end runs out of memory. | 0 + 27 |

### A3. Keep the goal small

*In `src/MiniRustTools/Speed/Tidy.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_tidy` | Clears facts about the addresses of dead locals, and repeated facts. The executors already do this after each step for facts without a name. | Named facts that you no longer need pile up. | 19 + 4 |

*In `src/MiniRustTools/Speed/Stage.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_prune` | Clears more: all freshness facts, and every fact about an address that the goal does not mention. | `minirust_tidy` is not enough, and you no longer need those facts. | 1 + 0 |
| `minirust_forget_dead` | The bytes of dead allocations become variables. | Right before the end of a `stage`. | 0 + 0 |
| `minirust_hide h` | The execution no longer sees `h`. | An induction hypothesis or an unwanted equation makes the steps hang or rewrites the machine. | 0 + 0 |
| `minirust_unhide h` | Brings `h` back. | Before the call that needs it. | 0 + 0 |
| `quiet => tacs` | Runs `tacs` without the data that Lean keeps for the editor. | Rarely needed by hand: the executors and `stage` already do it. | 6 + 0 |
| `check_ok` | Stops at the first error that was logged. | After a call in a long script, so that it does not run on with unknown values. | 27 + 0 |

### A4. Large programs

*In `src/MiniRustTools/Speed/ProgramDefs.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_program_defs s from "f.json"` | Command. Defines the program without the equations of its parts. It needs far less memory, but `#eval` cannot run a problem's `impl` any more. | The program has hundreds of functions and the proof only matches it against bundles. | 17 + 0 |

## Part B. Tools (optional)

Tactics for functions that make many calls. An agent without them can do the same steps by hand.

### B1. Bundles: the functions a proof is about

A bundle is a function's code with everything it calls. A summary about a bundle holds in every program that contains the same code.

*In `src/MiniRustTools/Bundles/Command.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_library B from "f.json" fn N` | Command. Defines the bundle `B` of function `N`: its names, its code, its pointers. `uses A` takes over another bundle instead of copying it. | A function whose code does not depend on a type parameter. | 4 + 11 |
| `minirust_generic_library B from "f.json" fn N` | Command. The same for code that depends on a type. `also M` gives a second instance, and what differs becomes a parameter. `leaving L` names a function that is called but never run in the proof. | The usual choice. Without `also` it is an ordinary bundle that can use generic ones. | 30 + 28 |
| `minirust_library_in prog fn k is B` | Command. Shows that function `k` of a program is the root of `B`; the kernel checks every body. | To apply a summary in the program of the problem. | 3 + 0 |
| `minirust_generic_library_in prog from "f.json" fn k is B` | Command. The same for a generic bundle; it also finds the parameters. Without `fn k`, it lists the functions that match. | As above, for generic bundles. | 34 + 0 |

*In `src/MiniRustTools/Bundles/Find.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `#minirust_find_bundles "f.json"` | Command. Lists the functions of a program that an imported bundle already describes. | First thing for a new problem when the library is available. | 0 + 0 |

*In `src/MiniRustTools/Bundles/Open.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_open hb hp` | Turns the two hypotheses about a bundle into facts: where each function is and what it runs. Bundles that it uses stay whole, as `h_X` and `p_X`. | At the start of every summary's proof. | 90 + 231 |

### B2. Facts and context before the first step

*In `src/MiniRustTools/Calls/Facts.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_facts` | Derives what execution needs from the hypotheses: bounds, lookups, and the facts inside `LocalAddr` and `BoxAddr`. | At the start of a summary's proof, after `minirust_open`. | 79 + 231 |
| `minirust_alloc_facts` | The part of `minirust_facts` about allocations and `BoxAddr`. | Rarely alone: after new allocations became known. | 2 + 0 |

*In `src/MiniRustTools/Calls/Walk.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_only [f, …]` | Forgets where all other functions are. | A bundle has many functions and this proof runs only a few. | 17 + 0 |
| `minirust_ctx_stats` | Reports how many hypotheses of each kind there are. | Steps are slow and you want to know what fills the context. | 0 + 0 |

*In `src/MiniRustTools/Closures/RefCallIn.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_forget X` | Forgets where the functions of the bundle `X` are. | A summary describes a closure by a relation, and execution should not step into its code. | 0 + 7 |

*In `src/MiniRustTools/Calls/IntVar.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_int_var x h : e` | Replaces the integer `e` in the goal by a variable `x`, with its equation kept out of the execution's sight. | Execution rewrites `e` into a form that no longer matches a summary or a loop invariant. | 0 + 3 |

### B3. Execute up to a place

The `walk` tactics also clear useless facts after every step. Prefer them in long functions.

*In `src/MiniRustTools/Calls/Steps.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_steps_to [f, …]` | Runs up to the next call of one of `f, …`. | Before applying a summary by hand. | 43 + 107 |
| `minirust_steps_to_rec [f, …]` | The same when `f` itself is already running. | Recursive calls. | 11 + 0 |
| `minirust_steps_to_top [f, …]` | Runs until `f` is the running function again. | Returning to `f` from the functions it called. | 9 + 35 |
| `minirust_steps_to_block b s` | Runs up to statement `s` of block `b`. | Loops: the loop head, reached for the next time. | 16 + 50 |

*In `src/MiniRustTools/Calls/Walk.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_walk_to [f, …]` | As `minirust_steps_to_rec`, with clearing. | Usual choice before a call. | 29 + 38 |
| `minirust_walk_to_top [f, …]` | As `minirust_steps_to_top`, with clearing. | Loops that call closures. | 0 + 1 |
| `minirust_walk_to_block b s` | As `minirust_steps_to_block`, with clearing. | Usual choice for loops. | 22 + 11 |

### B4. Apply the summary of a called function

`h` is the summary, `k` the number of locals that the callee allocates at its entry (its return place and its arguments).

*In `src/MiniRustTools/Calls/Walk.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_walk_at [f] h entering k` | Walks to the call of `f`, applies `h`, and prepares the steps after it. | The usual case. | 17 + 7 |

*In `src/MiniRustTools/Calls/Apply.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_call_at [f] h entering k` | The same without clearing facts on the way. | A fact would be cleared that you still need. | 6 + 16 |
| `minirust_call_rec [f] h entering k` | The same for a recursive call. | `h` is the induction hypothesis. | 2 + 0 |
| `minirust_call' h entering k` | Applies `h` where the machine already is at the call. | Also for drops, whose exit has another form. | 42 + 27 |
| `minirust_call_h h entering k` | Applies a summary with any exit, which is left as the hypothesis `hexit`. | The callee leaves new heap memory. | 55 + 42 |
| `minirust_call_h_at [f] h entering k` | Runs to the call first, then as `minirust_call_h`. | The same, from further away. | 0 + 0 |

*In `src/MiniRustTools/Types/VecLayout.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_call2 h entering k` | As `minirust_call'`, with a second try at the conditions that were left. | A condition mentions a value that another one determines. | 18 + 107 |
| `minirust_call_vec h entering k` | The same for a callee that reads a local `Vec`. | The `Vec`'s header must be unfolded first. | 0 + 21 |

### B5. After a call that left new heap memory

*In `src/MiniRustTools/Calls/HeapSplit.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_split_new hcj hpost hkn` | Makes the callee's new block one of the caller's own allocations. | After `minirust_call_h`, when the new block is read or written later. | 12 + 15 |

*In `src/MiniRustTools/Calls/Heap.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_fresh h` | Weakens "the new block is fresh" from the callee's memory to the caller's. | To pass this fact on in the caller's own summary. | 14 + 26 |

*In `src/MiniRustTools/Calls/Pack.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_pack` | Replaces runs of dead locals in the memory by variables. | After a long execution, when every step has to visit many dead allocations. | 0 + 0 |

### B6. Find a cell in the memory

*In `src/MiniRustTools/Calls/Lookup.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_lookup` | Rewrites a lookup in a long list to a lookup in the part that holds the index. | A goal or hypothesis about an allocation behind other calls' allocations. | 41 + 48 |
| `minirust_lookup_rfl` | The same, then closes the goal by computation or fails. | As one of several ways after `first`. | 0 + 13 |
| `minirust_lookup_close h` | Closes a lookup goal from a lookup `h` in a list that is nested differently. | Carrying a callee's postcondition over to the caller's exit. | 2 + 12 |
| `minirust_lookup_disch` | The arithmetic side condition of one such step. | Called by the others, not by hand. | 2 + 0 |

*In `src/MiniRustTools/Calls/HeapSplit.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_store` | Moves a write to the part of the list that holds the index. | A write to a block that a callee made. | 8 + 22 |

*In `src/MiniRustTools/Calls/HeapRun.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_heap_shift` | Proves that new blocks are found at the same place in another memory. | The condition of the lemma `News.shift`. | 0 + 2 |

### B7. Prove that nothing leaks

*In `src/MiniRustTools/Calls/Return.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_junk_dead` | Proves that all that a function left behind is dead. | The leak goal, in the form with `∨`. | 5 + 1 |
| `minirust_junk_parts` | The same, piece by piece, without simplifying the bytes. | The leak goal over `++`, or large allocations. | 8 + 67 |

*In `src/MiniRustTools/Calls/HeapSplit.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_junk_split` | The leak condition when a callee's block was split off with `minirust_split_new`. | At the return of such a function. | 8 + 15 |

*In `src/MiniRustTools/Calls/Lookup.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_call_junk hcj` | The leak condition of a caller from that of its callee. | The function passes on the callee's new block. | 3 + 15 |

*In `src/MiniRustTools/Calls/HeapRun.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_heap_junk h` | The same when the last call left the new blocks. | For functions stated with `HeapRun`. | 0 + 2 |

*In `src/MiniRustTools/Calls/Memory.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_dead_except` | Proves "all dead except the listed ones". | For memories stated with `CallMem`. | 0 + 2 |

*In `src/MiniRustTools/Closures/RefClone.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_new_but S h` | Proves the leak condition while the slots `S` are still in use. | Loops that build a value, such as `Vec::clone`. | 0 + 11 |

### B8. Close the proof at the return

*In `src/MiniRustTools/Calls/Return.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_return_any` | Closes the proof after any number of calls, with the result's bytes written in any way. | The usual case. | 17 + 0 |
| `minirust_return_eq` | The result's bytes are those of another expression with the same value. | At most one call before the return. | 1 + 11 |
| `minirust_return_junk` | Takes the leftover allocations of earlier calls apart. | The calls left `junk` between other allocations. | 1 + 26 |
| `minirust_return_unit` | For a function that returns `()`. | Its result has no bytes to write. | 1 + 7 |
| `minirust_return_zst` | The same without running the executor again. | A large goal, or the `r ≠ k` facts are the other way round. | 2 + 0 |
| `minirust_exit_set hR and hne` | For a function that returns `()` and changed one allocation. | Functions such as a setter through a reference. | 0 + 2 |
| `minirust_exit` | Closes the exit without running the executor on it. | The goal is too large for the others. | 1 + 65 |
| `minirust_return_h` | Leaves the exit as a goal for `refine ⟨…⟩`. | The function leaves heap memory (`CallExitH`). | 0 + 0 |
| `minirust_bytes_eq` | Proves that two byte lists encode the same number. | Called by the tactics above; by hand for a goal about bytes. | 1 + 17 |

### B9. Functions that own heap values

For proofs with `Own` (`Calls/Own.lean`): trees and vectors that are passed by value between calls. These are newer and used only in `vg-tests/`.

*In `src/MiniRustTools/Calls/OwnTactic.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `own_here o` | States which values the function owns in the memory of the present goal. | Before a call or a drop. | 4 + 0 |
| `own_call o k` | The same at a callee's entry, in the caller's memory without the callee's `k` locals. | Right at a call that takes owned values. | 5 + 0 |
| `own_return o hR hrl` | Closes the return of a function that owns `o`. | At the end of the function. | 3 + 0 |
| `own_return_seg o hR hP` | The same after a drop changed the caller's memory. | At the end, after a drop. | 4 + 0 |
| `at_exit` | Leaves the function's exit as a goal, once it has returned; fails if it has not. | In front of `own_return`. | 8 + 0 |
| `seg_split h caller hP with o` | Gives the memory after a drop its shape: the caller's part, then the function's own allocations. The form without `with o` is for when no other fact names positions. | After a drop. | 5 + 0 |
| `split_new hcj hpost hkn` | As `minirust_split_new`, with the equation already substituted. | After a call that made one block. | 7 + 0 |
| `hide_own o` | Protects `o` from being cleared during a walk. | Before a `minirust_walk…` tactic. | 7 + 0 |
| `show_own o` | Gives it back. | After the walk. | 7 + 0 |
| `same_heap` | Proves that the heap is the same in two memories of known shape. | Side goals of the `Own` lemmas. | 15 + 0 |
| `no_stack` | Proves that no local is live in a list of known shape. | Side goals of the `Own` lemmas. | 14 + 0 |
| `norm_exit at h` | Puts the lists of a call's exit into the usual form. | After taking an exit apart. | 22 + 0 |
| `norm_goal` | The same for the goal. | Before a lemma that must match the goal's memory. | 37 + 0 |
| `pos_canon h a` | Writes the position of the allocation with address `a` in the usual form. | When two ways of writing an index do not match. | 7 + 0 |
| `split_list` | Proves that a list is "something, then `y`, then something". | Side goals of the others. | 2 + 0 |
| `rfl_or_diff` | Closes an equation by `rfl`, or shows which parts differ. | To find out why two memories do not match. | 2 + 0 |

### B10. Values and types

*In `src/MiniRustTools/Types/TypedBytes.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_typed_bytes [d, …]` | Proves that bytes are a valid value of a type without pointers. | A callee's summary asks for `TypedBytes`. | 8 + 4 |

*In `src/MiniRustTools/Types/TypedAt.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_typed_at [d, …]` | Proves it for a struct, each field from a hypothesis. | The struct contains pointers or fields of a type parameter. | 1 + 0 |

*In `src/MiniRustTools/Types/TypedHeap.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `heap_in` | Proves that the heap blocks of one memory are all in another. | Side goals about values that own heap memory (`TypedH`). | 22 + 0 |

*In `src/MiniRustTools/Types/ElemAlign.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_align_type n from "f.json" fn k` | Command. Reads the enum type `Alignment` from a program. | Used once in the tools; not needed in a proof. | 0 + 0 |
| `minirust_unfolded n from m unfolding d` | Command. States the lemma `m` with the definition `d` unfolded. | A lemma does not rewrite because the program has the type written out. | 0 + 0 |
| `align_bytes%`, `align_bytes0%` | Notation inside the file for the 8 bytes of an alignment. | Local to that file. | 0 + 0 |

### B11. Side conditions that a call proves by itself

*In `src/MiniRustTools/Calls/Side.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `inst_mem h` | From `h : a ∈ S`, applies every known fact about all elements of `S` to `a`. | Called by the rules below; by hand before `omega`. | 0 + 0 |

`minirust_call` tries these rules on the conditions of a summary that its own rules do not prove. They run by themselves; a condition that none proves is left as a goal. A new rule is added with `macro_rules | `(tactic| minirust_call_side_ext) => …`.

| Module | Rules | What they prove |
| --- | --- | --- |
| `Calls/Side.lean` | 11 | Linear facts about addresses, sizes and lengths; an allocation read through writes, freed nodes, other locals or a callee's leftovers; `BoxAddr` and `LocalAddr`; facts about every element of a list. One of them (reads through writes to the same place) only after `open scoped MiniRust.Rules.SetLookup` |
| `Calls/HeapSplit.lean` | 1 | A lookup of a block that an earlier call made |
| `Types/Append.lean` | 1 | `TypedAt`, in a larger memory |
| `Types/BoxSide.lean` | 2 | `BoxTarget`: a child pointer is null or points to a live block; the lookup of an allocation that an earlier call changed |
| `Types/SliceRef.lean` | 2 | `SliceRef`: a slice, or the slice of a `Vec`; the return place is not the slice |
| `Types/VecLayout.lean` | 1 | `VecBuf`: the buffer of a `Vec`, in a larger memory |
| `Types/VecGrowth.lean` | 1 | The buffer is not a given allocation |
| `Types/TypedAt.lean` | 1 | `TypedAt` from `TypedBytes`, only after `open scoped MiniRust.Rules.TypedBytesAt` |
| `Closures/Closure.lean` | 1 | Where a closure's result may be written |
| `Closures/RefCall.lean` | 1 | `TypedAt` for a value without pointers |
| `Closures/RefClone.lean` | 1 | A `Vec` whose buffer is a new block, only after `open scoped MiniRust.Rules.NewBuffer` |

## Part C. The essential tactics, for reference

These belong to `MiniRustCore` and the importer, not to Speed or Tools. Every setup has them, and all of the above builds on them.

### C1. Load a program

*In `src/MiniRustCore/Start/Program.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_program s from "f.json"` | Command. Defines the program, with an equation for each of its parts. With `abstracting k as x`, a constant of the program becomes a parameter. | Every proof about a program that is not very large. | 15 + 0 |

*In `src/MiniRustLean/Frontend/Program.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_program_term s from "f.json"` | Command. Defines the program only, without the equations. | Not needed in a proof: `minirust_program` builds on the same importer. | 0 + 0 |

*In `src/MiniRustLean/Frontend/TypesElab.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_types t from "types.json"` | Command. Defines the table of the program's types. | The statement of a VerificationGym problem. | 42 + 0 |

*In `src/MiniRustCore/Step/Step.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_init` | Executes the start of a small program (partial correctness). | Small whole programs only; VerificationGym's entry lemma covers the start. | 0 + 0 |
| `minirust_init_exec` | The same, before a loop invariant. | As above. | 0 + 0 |
| `minirust_init_total` | The same for total correctness. | As above. | 0 + 0 |

### C2. Execute

*In `src/MiniRustCore/Step/Step.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_step` | Executes one step, on every branch. | To go slowly, or to see why a step fails. | 13 + 8 |
| `minirust_xstep` | One step of a goal in the `Exec` form. | Loops proved with an invariant. | 0 + 0 |

*In `src/MiniRustCore/Step/Run.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_run` | Executes as many steps as possible, with a checkpoint every 24. `minirust_run k` sets the distance, `minirust_run k then t` runs `t` where the steps stop. | The usual way to execute. | 32 + 190 |

*In `src/MiniRustCore/Step/Exec.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_exec` | Simplifies the code of the present step. | When a step is stuck: it shows what is left. | 2 + 2 |
| `minirust_exec_running` | The same, but does nothing once the callee has returned. | Used by the steps. | 0 + 0 |
| `minirust_exec_split` | The same with case splits on unknown data. | Used by the steps. | 0 + 0 |
| `minirust_branches` | One goal per branch, and closes the impossible ones. | After `minirust_exec`. | 0 + 0 |
| `minirust_branches_open` | The same without closing any. | When closing takes too long. | 0 + 0 |

*In `src/MiniRustCore/Step/Simp.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_simp` | The simplification alone, with all hypotheses. | Goals about the machine outside a step. | 0 + 16 |
| `minirust_simp_hyps [h, …]` | The same with chosen hypotheses. | Too many hypotheses. | 0 + 0 |
| `minirust_simp_full` | The same with Lean's whole default simp set. | To find out whether a lemma is missing from the curated set. | 0 + 0 |
| `minirust_simp?` | The same, reporting the lemmas used. | As above. | 0 + 0 |

### C3. Calls and returns

*In `src/MiniRustCore/Step/Call.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_call h entering k` | Applies the summary `h` at a call, and continues after the callee's return. `as junk hjunk` names what the callee left. | The machine is right after the call. | 0 + 6 |
| `minirust_return` | Closes the proof at the return. | At most one call before. | 1 + 50 |
| `minirust_no_leak` | Proves that no heap block is live at the end of the program. | Whole programs only. | 0 + 0 |
| `minirust_call_side` | Proves one side condition of a call. | Called by `minirust_call`. | 9 + 15 |
| `minirust_call_side_ext` | The place where rules for more side conditions are added (B11). | Add a rule with `macro_rules`. | 38 + 9 |
| `minirust_split_allocs k` | Separates the callee's `k` locals from the rest of the memory. | Called by `minirust_call`. | 11 + 0 |

### C4. Arithmetic, contradictions, names

*In `src/MiniRustCore/Step/Omega.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_omega` | `omega` that also understands the machine's number types (`Address`, `Size`, …). | `omega` fails on facts about addresses or sizes. | 0 + 0 |

*In `src/MiniRustCore/Step/Exec.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_close` | Closes a goal whose hypotheses contradict each other. | Impossible branches. | 0 + 0 |
| `minirust_contra` | The same from one hypothesis that is not arithmetic. | Impossible branches where `omega` does not help. | 0 + 0 |
| `minirust_clean` | Tidies the facts about addresses that the allocator chose. | Used by the steps. | 0 + 0 |

*In `src/MiniRustCore/Step/Picks.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_gen_picks` | Gives the addresses that the allocator chose names (`a_k`). | Used by the steps. | 0 + 0 |
| `minirust_clear_loops` | Clears equations `x = e` where `e` contains `x`, which would rewrite forever. | Used by the steps. | 0 + 0 |
| `minirust_intro1` | `intro`, only if the goal is visibly a `∀` or `→`. | Used by the steps. | 0 + 0 |

### C5. Termination

*In `src/MiniRustCore/Step/Exec.lean`:*

| Tactic | What it does | When | Used in |
| --- | --- | --- | --- |
| `minirust_floor` | Fixes the stack depth below which the execution must not return. | The start of a total-correctness goal. | 0 + 0 |
| `minirust_depth_le` | Proves the side goal about that depth. | Used by steps and calls. | 6 + 1 |
| `minirust_inv_depth Inv` | Proves it for a loop invariant. | Loops with a variant. | 0 + 6 |
