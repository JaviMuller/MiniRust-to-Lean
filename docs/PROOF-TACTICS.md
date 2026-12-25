# The tactics of a proof about a Rust program

`import MiniRustLean.Proof` brings every tactic and lemma of the proof layer, `import MiniRustLean.Library` every summary of `std`
(or one topic, such as `MiniRustLean.Library.Vec`). A finished proof should import only what it uses: it loads faster. Each tactic's
docstring has the details. The shortest complete example is `vg-tests/CL0159/Proof.lean`.

## The shape of a proof

A function is proved by a **summary**: from the machine right after its call, every run reaches the machine after its return
(`docs/LIBRARY.md`, "What the names mean").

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

## Before the first step

| Tactic | What it does |
| --- | --- |
| `minirust_open hb hp` | turns a bundle's `Body` and `Ptrs` into the facts the execution reads; keeps each used bundle `X` as `h_X`, `p_X` for its summary |
| `minirust_facts` | derives the bounds and lookups from `LocalAddr`, `BoxAddr` and `pre[k]? = some …` |
| `minirust_only [f, …]` | forgets where all other functions are: shorter context, faster steps |

## Executing

| Tactic | Executes |
| --- | --- |
| `minirust_step` | one step, on every branch |
| `minirust_run` | as many steps as it can, with a checkpoint every 24 (`minirust_run k`: every `k`); `minirust_run k then t` closes the ends with `t` |
| `minirust_steps_to [f, …]` | up to the next call of one of `f, …` |
| `minirust_steps_to_rec [f, …]` | the same from inside `f` (a recursive call) |
| `minirust_steps_to_block b s` | up to statement `s` of block `b`: a loop's head |
| `minirust_walk_to`, `minirust_walk_to_block` | as `minirust_steps_to_rec` and `minirust_steps_to_block`, and clear the facts nobody needs after each step (`minirust_tidy`). Prefer these in long functions |

## Calling a proved function

All apply a summary `h` at a call; `entering k` is the number of local variables the callee allocates at its entry (its return place and
its arguments). The conditions of the summary are proved automatically where the context has the facts; what is left becomes a goal.

| Tactic | Use it when |
| --- | --- |
| `minirust_walk_at [f] h entering k` | the usual case: walk to the call of `f`, apply `h`, go on after it |
| `minirust_call_at [f] h entering k` | the same without clearing facts on the way |
| `minirust_call_rec [f] h entering k` | `f` calls itself: `h` is the induction hypothesis |
| `minirust_call' h entering k` | the machine is already at the call; also for drops, whose summaries end in `CallExitZ` |
| `minirust_call2 h entering k` | as `minirust_call'`, when a condition mentions a value that another condition fixes (a `Vec`'s buffer) |
| `minirust_call_h h entering k`, `minirust_call_h_at` | the callee leaves new heap memory (`CallExitH`): the exit is left as the hypothesis `hexit`, to take apart with `obtain` |

After `minirust_call_h`: `minirust_split_new` makes the new block one of the caller's allocations, `minirust_fresh h` states that it is
new for the caller too.

## Returning

| Tactic | Use it when |
| --- | --- |
| `minirust_return_any` | the usual case: after any number of calls |
| `minirust_return` | no call, or one whose dead allocations come last |
| `minirust_return_h` | the function leaves heap memory (`CallExitH`): the exit is left as a goal for `refine` |
| `minirust_exit` | the goal is too large for `minirust_return` |

## Memory

| Tactic | What it does |
| --- | --- |
| `minirust_lookup` | finds which part of a list of allocations holds index `i` |
| `minirust_store` | the same for a write |
| `minirust_junk_dead`, `minirust_junk_parts`, `minirust_junk_split` | prove that all that a function left behind is dead (the leak condition) |
| `minirust_typed_bytes [d, …]` | proves that bytes are a valid value of a type |

## When a proof is stuck or too large

- A step fails without a message inside `repeat`: put one plain `minirust_step` there to see why.
- A lemma is missing from the simp set: `-Dweak.minirust.collectSimp=true` and `fullSimp` (`docs/PERFORMANCE.md`, "Measuring").
- The kernel needs too much memory for a finished proof: `minirust_sealed (tacs)` splits it into auxiliary theorems.
- The program is large and only matched against bundles: `minirust_program_defs` instead of `minirust_program`.
- A condition of a summary is not proved automatically: prove it before the call with `have`, or add a rule for the whole file with
  `macro_rules | `(tactic| minirust_call_side_ext) => …`.
