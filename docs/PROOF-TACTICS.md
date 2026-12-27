# The tactics of a proof about a Rust program

Which tactic when, by the library it is in ([`SETUPS.md`](SETUPS.md)). Import what the proof uses rather than a whole library: it loads faster. Each tactic's
docstring has the details.

## The shape of a proof

A function is proved by a **summary**: from the machine right after its call, every run reaches the machine after its return. The caller
uses the summary as one step. The entry lemma (`MiniRustCore/Start/Summary.lean`, VerificationGym's `docs/PROVING-RUST.md`) turns the summary of the entry
function into the problem's statement.

```lean
theorem myFn_summary … : ∀ pre k r raddr x0 x1 …, … → Reaches o (CallExit …) … := by
  intro pre k r raddr x0 x1 …
  minirust_run                                -- up to the call
  minirust_call (callee_summary …) entering 2
  minirust_run                                -- the rest of the body
  minirust_return
```

With the tools, the functions come as a bundle, so the theorem holds in every program that contains them. The shortest complete example is
`vg-tests/CL0159/Proof.lean`:

```lean
minirust_generic_library MyFn from "program.json" fn 3 uses VecLen   -- the bundle: my function and what it calls

theorem myFn_summary … (hb : MyFn.Body prog ns) (hp : MyFn.Ptrs fp ns) … : ∀ pre k r raddr x0 x1 …, … → Reaches o (CallExit …) … := by
  intro pre k r raddr x0 x1 …
  subst hk
  minirust_open hb hp                                   -- where the functions are
  obtain ⟨b0, …, b7, hrl, hR, hR'⟩ := hslot.elim8       -- the return slot, byte by byte
  minirust_facts                                        -- what the hypotheses say about addresses and allocations
  minirust_walk_at [VecLen.Vec_len] (vecLen_summary o prog gp fp vp ns.VecLen h_VecLen p_VecLen …) entering 2
  minirust_run                                          -- the rest of the body
  minirust_return_any
```

## The entry function: from its call to the entry lemma

The entry lemmas ask for the summary in the form of `ArgsSummary` or `EntrySummaryH`, with the arguments as values. These lemmas give it back as
allocations with bytes, the form of every other summary (`MiniRustEntry/Call.lean`, `MiniRustCore/Start/Summary.lean`):

| Step | Lemma |
| --- | --- |
| scalar arguments | `ArgsSummary.of_call`; `(h : ArgsSummary …).entry` is the `EntrySummary` that the entry lemma takes |
| a `Vec`, a struct or a reference | `EntrySummaryH.of_call`: `A` is the caller's memory with the arguments' cells |
| where the functions are | `FnIn.ptr (n := ⟨4⟩) rfl hfn` for one function, `B.ptrs_of_fns body hfn` for a bundle `B` (`body : B.Body …`) |
| the bounds of the locals' addresses | `AddrFit.bounds`; `AddrFit.of_cell h rfl rfl` with the size and alignment as numbers |
| the arguments' bytes | `simp only [argLocals, encBytes, …]` with `encodeInt_u64` and its like |

The program facts `EntryFacts` are computations. For arguments of any types:

```lean
theorem facts : EntryFacts program entry fe rty lts where     -- entry : FnName, lts : List (LocalName × Ty)
  wf := program.check_wf_eq                                   -- from `minirust_program`
  gs := by decide +kernel
  ng := by decide +kernel
  abiS := by
    intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    decide +kernel
  start := ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  entryFn := rfl
  ret := rfl
  args := rfl
  argTys := by simp only [lts, List.forall_mem_cons]; exact ⟨rfl, rfl, by simp⟩                   -- one `rfl` per argument
  nd := by decide +kernel
  loc := by
    simp only [localCells, lts, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, by simp⟩                         -- the result, then one per argument
  abi := by
    simp only [localCells, lts, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp⟩
```

## The hypotheses of a summary

The execution decides every bounds check, overflow and branch from the hypotheses in the context. It uses them only in these forms:

- **One comparison per hypothesis.** A conjunction `0 < x ∧ x < n` is not looked into, and the step then hangs or gets stuck. Take it apart with `obtain`
  before the first step; the statement itself may have it.
- **An equation with a variable alone on one side is a rewrite rule.** `n = ↑ys.length` replaces every `n` (or every length) in the machine, and the next
  summary does not match. Turn it round, use `subst`, or clear it.
- **Lookups** of functions, globals and vtables as `FnAt` unfolds to them, `List.lookup … = some p`, not `Map.get?`: take `FnAt` apart with `obtain`.
- **Lengths:** `pre.length = k` with `subst` first.
- **No large literal around a cast of a length:** with a hypothesis such as `↑ys.length * 8 < 2^63`, `minirust_call` can fail with "maximum recursion depth".
  State the fact about an `Int` variable, and keep its connection to the length outside the call.
- **Nonlinear terms** (`a * b`, `a % n`) as variables with their bounds: `omega` treats them as unknowns anyway. `minirust_int_var` does it for the machine's integers.

- **Values with a structure of their own** (`t.left.max`) as variables: `obtain ⟨m, hm⟩ := Hidden.name t.left.max`, then rewrite the hypotheses with `hm.out`.
- **A general statement, such as an induction hypothesis,** can make a step hang: `minirust_hide ih` until the call that needs it, then `minirust_unhide ih`.

An execution takes more than Lean's default limit: `set_option maxHeartbeats 0 in` before the theorem.

## A long execution in several files

One check of a long execution takes many minutes, and every attempt at its end repeats its beginning. Cut it after a call:
`stage` stops the execution and stores the goal that is left, with its hypotheses, as a statement; the next declaration or file proves that statement.

```lean
-- First.lean
import MiniRustTools.Speed.Stage
def Spec : Prop := ∀ (o : Oracle) …, Leads o …          -- the theorem to prove, as a definition

noncomputable def first : Stage Spec := by
  stage =>
    intro o …
    minirust_steps_to [Max.max]
    minirust_call_h (max_summary …) entering 3
    minirust_forget_dead                                -- the bytes of dead allocations become variables

-- Second.lean, which imports First
theorem second : first.1 := by
  stage_intro first                                     -- the same goal, the same names
  …                                                     -- or `noncomputable def second : Stage first.1 := by stage => …` and a third file

theorem spec : Spec := first.2 second
```

- One goal may be left at the end of a stage. For a branch, prove the two sides as two statements before the first cut, each with its own files.
- Clear what the rest does not need before the cut, above all large hypotheses with an accessible name: they are part of the statement.
- Rules of thumb: a file per call or two, and at most a few minutes per file. Files of different branches are checked at the same time.
- A complete example: `src/Examples/Stages/`.

# Essential: `MiniRustCore`

## Programs and the start

| Command or tactic | What it does |
| --- | --- |
| `minirust_program s from "f.json"` | defines the program `s : Program`, one constant per function, with the equations of its parts |
| `minirust_init`, `minirust_init_exec`, `minirust_init_total` | execute `Machine.init` of a small program; the lemmas of `Start/` cover any program |

## Executing

| Tactic | Executes |
| --- | --- |
| `minirust_step` | one step, on every branch |
| `minirust_run` | as many steps as it can, with a checkpoint every 24 (`minirust_run k`: every `k`); `minirust_run k then t` closes the ends with `t` |
| `minirust_exec`, `minirust_branches` | the two halves of a step: simplify the code in the goal; split on its conditions and close what the hypotheses contradict |
| `minirust_simp`, `minirust_simp_hyps` | the simplification alone, in the goal, in the hypotheses |
| `minirust_omega` | arithmetic goals with the machine's integer types and `Int`/`Nat` casts |
| `minirust_gen_picks` | names the addresses that the allocator chose |

A loop is proved by `Exec.of_cycle` or, with a variant, by the rules of `Logic/Total.lean`; recursion by induction, with the hypothesis as the callee's summary.

## Calls and returns

| Tactic | Use it when |
| --- | --- |
| `minirust_call h entering k` | the machine is right after the call of a function with the summary `h`; `k` is the number of local variables that it allocates at its entry (its return place and its arguments). Conditions that the context does not prove become goals |
| `minirust_return` | the callee has returned, and its dead allocations come last |
| `minirust_no_leak` | the program has ended: no live heap block is left |
| `macro_rules` for `minirust_call_side_ext` | adds a rule by which `minirust_call` proves a condition |

# Optional: `MiniRustTools`

## Speed

| Module | What | Without it |
| --- | --- | --- |
| `Speed.Engine` | nothing to call: every tactic above is faster | the same proof, 25 times slower ([`SETUPS.md`](SETUPS.md)) |
| `Speed.Stage`: `stage => tacs`, `stage_intro A` | one execution over several declarations or files ("A long execution in several files" above) | every attempt repeats the whole execution |
| `Speed.Stage`: `minirust_forget_dead` | the bytes of dead allocations in the goal become variables | the statement of the next stage is longer |
| `Speed.Stage`: `minirust_hide h`, `minirust_unhide h`, `Hidden.name a` | the execution does not see `h`; a variable for the term `a` | steps hang on general hypotheses and on terms that are not variables |
| `Speed.Stage`: `minirust_split => tacs` | the rest of a long execution as a theorem of its own, inside one proof | more memory |
| `Speed.Tidy`: `minirust_tidy` | clears the facts about dead locals; the executors do it after every step for the facts without a name | larger goals |
| `Speed.Stage`: `minirust_prune` | clears more: every `noOverlap`, and every fact about an address that the goal does not mention | larger goals |
| `Speed.Seal`: `minirust_sealed tacs` | splits a finished proof into auxiliary theorems | the kernel needs several times the memory of the execution |
| `Speed.ProgramDefs`: `minirust_program_defs s from "f.json"` | a large program without the equations of its fields | `minirust_program` takes long on programs with hundreds of functions |

## Tools: before the first step

| Tactic | What it does |
| --- | --- |
| `minirust_open hb hp` | turns a bundle's `Body` and `Ptrs` into the facts the execution reads; keeps each used bundle `X` as `h_X`, `p_X` for its summary |
| `minirust_facts` | derives the bounds and lookups from `LocalAddr`, `BoxAddr` and `pre[k]? = some …` |
| `minirust_only [f, …]` | forgets where all other functions are: shorter context, faster steps |

## Tools: execute up to a place

| Tactic | Executes |
| --- | --- |
| `minirust_steps_to [f, …]` | up to the next call of one of `f, …` |
| `minirust_steps_to_rec [f, …]` | the same from inside `f` (a recursive call) |
| `minirust_steps_to_block b s` | up to statement `s` of block `b`: a loop's head |
| `minirust_walk_to`, `minirust_walk_to_block` | as `minirust_steps_to_rec` and `minirust_steps_to_block`, and clear the facts nobody needs after each step (`minirust_tidy`). Prefer these in long functions |
| `minirust_walk_to_top [f, …]` | as `minirust_steps_to_top`, and clears the facts nobody needs: up to where `f` itself runs again, past the closures that its loop calls |

## Tools: calling a proved function

As `minirust_call`, for more kinds of summaries, and with more conditions proved automatically (`Calls/Side.lean`).

| Tactic | Use it when |
| --- | --- |
| `minirust_walk_at [f] h entering k` | the usual case: walk to the call of `f`, apply `h`, go on after it |
| `minirust_call_at [f] h entering k` | the same without clearing facts on the way |
| `minirust_call_rec [f] h entering k` | `f` calls itself: `h` is the induction hypothesis |
| `minirust_call' h entering k` | the machine is already at the call; also for drops, whose summaries end in `CallExitZ` |
| `minirust_call2 h entering k`, `minirust_call_vec` | as `minirust_call'`, when a condition mentions a value that another condition fixes (a `Vec`'s buffer) |
| `minirust_call_h h entering k`, `minirust_call_h_at` | the callee leaves new heap memory (`CallExitH`): the exit is left as the hypothesis `hexit`, to take apart with `obtain` |

After `minirust_call_h`: `minirust_split_new` makes the new block one of the caller's allocations, `minirust_fresh h` states that it is
new for the caller too.

## Tools: returning

| Tactic | Use it when |
| --- | --- |
| `minirust_return_any` | the usual case: after any number of calls, the result's bytes written in any way |
| `minirust_return_eq` | at most one call, the result's bytes are those of another expression of the same value |
| `minirust_return_junk` | the calls before left `junk` among other allocations |
| `minirust_return_unit`, `minirust_return_zst` | the function returns `()`; the second does not run the executor again |
| `minirust_exit_set hR and hne` | the function returns `()` and changed one allocation |
| `minirust_exit` | the goal is too large for the others |
| `minirust_return_h` | the function leaves heap memory (`CallExitH`): the exit is left as a goal for `refine` |

## Tools: memory and types

| Tactic | What it does |
| --- | --- |
| `minirust_lookup` | finds which part of a list of allocations holds index `i` |
| `minirust_lookup_rfl` | the same, and closes the goal by computation or fails |
| `minirust_store` | the same for a write |
| `minirust_junk_dead`, `minirust_junk_parts`, `minirust_junk_split` | prove that all that a function left behind is dead (the leak condition) |
| `minirust_bytes_eq` | two expressions have the same bytes |
| `minirust_typed_bytes [d, …]` | bytes are a valid value of a type |
| `minirust_int_var` | makes an integer that the machine holds a variable |

# When a proof is stuck or too large

- A step fails without a message inside `repeat`: put one plain `minirust_step` there to see why.
- "symbolic execution of the step is stuck" does not say which fact is missing: run `minirust_exec` there instead and read what is left of the code in the goal.
- "minirust_split_allocs: the allocations do not end with a list literal" at a call can also mean that an argument is still an `if` or a `match`: split on it before the call.
- The bytes of a number are folded (`u64Bytes n`) in one place and written out in another: `simp only [u64Bytes]` on both, or `u64Bytes_small` for a small number.
- The context grows with every call, and so does each step's time. After a call, `clear` the facts that only it needed (`minirust_walk_at` does it), and give a function
  with several calls one theorem per part.
- A check that runs out of time or memory prints nothing. Find the slow step with `minirust.profileSteps`, whose file is written during the run
  ([`PERFORMANCE.md`](PERFORMANCE.md), "Measuring"), and leave the finished parts as `sorry` while you look for it.
- A lemma is missing from the simp set: `-Dweak.minirust.collectSimp=true` and `fullSimp` ([`PERFORMANCE.md`](PERFORMANCE.md), "Measuring").
- The kernel needs too much memory for a finished proof: split the proof, or `minirust_sealed`.
- The last step is done but Lean goes on for a long time: usually not the kernel but the linter `linter.unusedSectionVars`, which walks the finished
  proof without sharing if the file has `variable`s. While a proof is being developed, switch it off with
  `set_option linter.unusedSectionVars false`; the final file keeps it on. To see what a silent run does, take its
  stack: `gdb -p PID -batch -ex "thread apply all bt"`. In the finished file, write
  the hypotheses into the statements instead of `variable` and `include`: the theorem is the same, and the linter has nothing to walk
  (`MiniRustStd/Iter/FilterFoldStep.lean`: from more than two hours to 13 minutes).
- The program is large and only matched against bundles: `minirust_program_defs` instead of `minirust_program`.
- A condition of a summary is not proved automatically: prove it before the call with `have`, or add a rule for the whole file with
  `macro_rules | `(tactic| minirust_call_side_ext) => …`. Rules that fit one kind of proof only are `scoped`: `open scoped MiniRust.Rules.NewBuffer`
  (`Closures/RefClone.lean`), `MiniRust.Rules.TypedBytesAt` (`Types/TypedAt.lean`), `MiniRust.Rules.SetLookup` (`Calls/Side.lean`).
