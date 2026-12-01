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
