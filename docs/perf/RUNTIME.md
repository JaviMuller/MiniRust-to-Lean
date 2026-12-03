# Interpreter run time at scale (plan step 4.0/4.4)

Measured 2026-12-01 on x86_64 (16 cores, other jobs running), `interp` = `minirust-lean run-one`
(import + run, fuel 2·10^8), `minirun` = process wall time. Programs in `tests/bench/src`.

## Benchmark programs (10-minute cap)

| Program | minirun | interp | output |
| --- | --- | --- | --- |
| `loop_1e6` (10^6-iteration counting loop) | > 600 s | > 600 s | — |
| `alloc_1e4` (10^4 allocate/deallocate) | 165 s | 106 s | 49995000 (both) |
| `recursion_1e4` (10^4-deep recursion) | > 600 s | 135 s | 50005000 |
| `array_1e4` (1024-element array, 10^4 updates) | 65 s | 35 s | 49995000 (both) |
| `fib_iter_1e5` (10^5 Fibonacci iterations) | > 600 s | > 600 s | — |

## Scaling: the counting loop at n iterations

| n | minirun | interp |
| --- | --- | --- |
| 1000 | 2.0 s | 0.74 s |
| 2000 | 6.5 s | 3.0 s |
| 4000 | 24.0 s | 13.7 s |
| 8000 | 103.8 s | 65.0 s |

Doubling n multiplies the time by ~4 in **both** interpreters: the cost is quadratic in the length
of the run. `interp` is 1.6–2.7× faster than `minirun` but has the same asymptotics, which come
from the spec's memory model as both interpreters implement it:

- every `StorageLive` adds an allocation; dead allocations are never removed (`AllocId` is the
  index into `allocations`), so the list grows linearly with the run;
- allocation (`BasicMemory.allocate`) picks an address whose validity predicate checks overlap with
  **all** allocations (`allocations.any`), and the test oracle's hint (the bump allocator) is
  computed from them too: O(N) per allocation, O(N²) per run.

Confirmed in the code (`Mem/Basic.lean`): `allocHint` (the test oracle's bump-allocator hint, not
part of the spec) is a `foldl` over all allocations, and `allocPred` (the spec's validity
predicate of the address `pick`) is `allocations.any … overlaps`, dead allocations included. A
third candidate, to be checked with a profiler: `Array.push`/`set!` copy the array when it is not
uniquely referenced, which would make every step that touches memory O(N) as well.

## Diagnosis without a profiler (2026-12-02)

`perf` is not available under WSL and `ptrace_scope = 1` blocks stack sampling, so the hot spots
were found by removing one cost at a time (throwaway builds; 8000-iteration counting loop):

| Variant | Time |
| --- | --- |
| spec as written | 65 s |
| memory uniquely owned during updates (B1) | 43.5 s |
| B1 + O(1) allocation hint (B2) | 10.5 s |
| B1 + B2 + no overlap scan (B3, unsound, measurement only) | 0.78 s, linear |

Three O(N) costs per step, each needed for linear time:
1. **B1, copies of the allocation array.** `withMem`/`memAllocate` read the machine, compute the
   new memory, write it back; meanwhile the old state still references the memory, so every
   `Array.push`/`set!` copies the whole allocation list.
2. **B2, `allocHint`** (our test-oracle hint) folded over all allocations.
3. **B3, `allocPred`** (spec) scans all allocations for overlap on every allocation.

## Done (2026-12-02)

- B1: `memStoreFast`/`memAllocateFast`/`memDeallocateFast`/`memDeinitFast` (`Lang/Machine.lean`):
  the same checks on the memory as it is, then the memory is taken out of the state and updated
  in place. Each is proved equal to the spec-shaped definition (including the state a failing
  operation leaves) and registered `@[csimp]`.
- B2: `allocHint` is the end of the most recent allocation (same value with the test oracle).
- Result: 8000 iterations 65 s → 9.6 s; gate unchanged. Symbolic execution also got cheaper
  (the hint was a fold over the symbolic allocation list): factorial 749 → 666 s, fibonacci
  1936 → 1272 s of `lake build`.

Superseded on 2026-12-03 by the generic memory (`Mem/Memory.lean`): memory operations run in
`MemM` (state passing, `ExceptT Outcome (StateM M)`), and the machine takes its memory out of its
state while one runs (`withMem`, `memAllocate`, `ConcurrentMemory.onMemory`). The spec-shaped
definitions update in place themselves, so the `…Fast` versions and their `@[csimp]` proofs are
gone. Suites: rustc-mir-opt 341 → 216 s, rustc-ui 54 → 37 s of `interp` time, same agreement.

## Done: B3 (2026-12-02)

`BasicMemory.allocations` is an `AllocList`: the array, the highest end address, and a proof that
the cached value equals the fold over the array. The cache is determined by the array, so every
`AllocList` is `AllocList.ofArray l.arr`; proofs only ever see `ofArray arr` (`push`/`set` are
defined through `ofArray` and unfolded to it; `ofArray` itself stays folded, so the cache is never
computed in a proof). The O(1) `push`/`set` and the fast overlap check (an address above the
cached top overlaps nothing) are proved `@[csimp]` replacements. The only change to proofs: loop
invariants write `allocations := AllocList.ofArray (…)`.

Result (`interp` import + run): the counting loop is **linear** (8000 iterations 0.64 s, from 65 s),
and every benchmark finishes: `loop_1e6` 85 s, `fib_iter_1e5` 10.0 s, `alloc_1e4` 0.96 s,
`recursion_1e4` 0.73 s, `array_1e4` 1.0 s. Proof times unchanged within noise (B3 cannot simplify
what a proof knows about a fresh address: the oracle may choose any valid address). Gate
unchanged; `check_trusted.sh` ok.

## Plan (4.4)

1. Confirm the hot spots with `perf` (needs `linux-tools`; the measurements above are consistent
   with the allocation path, not proof of it).
2. A refinement of `BasicMemory` that keeps the spec's behaviour but answers "does `[a, a+n)`
   overlap a live allocation" and "where does the bump allocator continue" in O(log N) or O(1)
   (e.g. a sorted index of live intervals and a running maximum), proved equivalent to the
   list-based definitions; `interp` and the proofs then use the refined structure through the
   equivalence (rule 1 of `docs/PERFORMANCE.md`: no `@[implemented_by]`).
3. Target: `loop_1e6` and `fib_iter_1e5` within a few seconds, every program at least as fast as
   `minirun`, and the per-test gate unchanged.
