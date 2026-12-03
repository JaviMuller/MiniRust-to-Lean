import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Bytes
import Examples.Programs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring

/-!
# `fibonacci_spec`: the constant-space Fibonacci is correct and safe for every `n ≤ 93`

`rust/fibonacci.rs`: `fn fibonacci(n: u64) -> u64 { if n == 0 { return 0; } let mut a = 0;
let mut b = 1; let mut i = 1; while i < n { let t = a + b; a = b; b = t; i += 1; } b }` (dynamic
programming keeping only the last two values), and `main` prints `fibonacci(n)`.
`fibonacciProg n` is that program with `main` passing `n` (`fibonacciProg 50` is the file's).

For every `0 ≤ n ≤ 93`, i.e. exactly the `n` for which `fib n` fits in a `u64`, the program stops
normally and prints `fib n`: no UB, no overflow panic, for all fuel and all oracles. (For `n = 94`
the addition overflows and the program aborts, as `minirun` and `interp` agree.)

Structure as in `Examples.Triples.Factorial`: the case `n = 0` (early return, straight-line);
otherwise the prefix to the loop header (30 machine steps), the loop lemma `fib_loop` (one
iteration is 34 steps; the exit 25), and the loop rule `Exec.of_cycle`. The invariant after `j`
iterations: `a = fib j`, `b = fib (j + 1)`, `i = j + 1`, `j + 1 ≤ n`.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `fib 93` is the largest Fibonacci number that fits in a `u64`. -/
theorem fib_le_u64 {j : Nat} (h : j ≤ 93) : Nat.fib j < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (Nat.fib_mono h) (by decide)

/-- Loop invariant of `fibonacci` at the loop header (block 3, statement 0), after `j`
iterations: `a = fib j` (local 6), `b = fib (j + 1)` (local 7), `i = j + 1` (local 8), `n`
(local 1) unchanged, `j + 1 ≤ n`. Locals 17 and 20 hold the last checked sums (any bytes); `tail`
collects the dead allocations of the loop's temporaries; `c` counts the oracle choices. -/
def FibInv (n : Int) (a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_25 a_28
    a_30 a_32 a_41 a_44 a_47 a_50 : Int) (m : Machine BasicMemory) : Prop :=
  ∃ (j : Nat) (nb ab bb ib : Array (AbstractByte BasicProvenance))
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : AbstractByte BasicProvenance)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : AbstractByte BasicProvenance)
    (tail : List Allocation) (c : Nat),
    (j : Int) + 1 ≤ n ∧ nb = u64Bytes n ∧ ab = u64Bytes (Nat.fib j : Int) ∧
    bb = u64Bytes (Nat.fib (j + 1) : Int) ∧ ib = u64Bytes ((j : Int) + 1) ∧
    (∀ a ∈ tail, a.kind = AllocationKind.Stack) ∧ m =
    { prog := fibonacciProg n,
      mem :=
        { memory :=
            { allocations :=
                AllocList.ofArray (List.toArray ([{ data := #[], addr := a_0, align := 1, kind := AllocationKind.Function, live := true, extra := () },
                  { data := #[], addr := a_1, align := 1, kind := AllocationKind.Function, live := true, extra := () },
                  { data := #[], addr := a_2, align := 1, kind := AllocationKind.Function, live := true, extra := () },
                  { data := #[], addr := a_3, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_5, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_8, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                      AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                    addr := a_10, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                      AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                    addr := a_12, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := nb, addr := a_13, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_15, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_17, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15],
                    addr := a_19, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15],
                    addr := a_21, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_23, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_25, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_28, align := 1, kind := AllocationKind.Stack, live := false, extra := () },
                  { data := #[AbstractByte.Init 0 none], addr := a_30, align := 1,
                    kind := AllocationKind.Stack, live := false, extra := () },
                  { data := #[AbstractByte.Init (UInt8.ofNat n.toNat) none, AbstractByte.Init 0 none,
                      AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                      AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none],
                    addr := a_32, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                  { data := ab, addr := a_41, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := bb, addr := a_44, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := ib, addr := a_47, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_50, align := 1, kind := AllocationKind.Stack, live := true, extra := () }] ++ tail)) },
          accesses := [] },
      intptrcast := { exposed := [] },
      threads :=
        [{ stack :=
              [{ func := fibonacciProg.fn_1,
                  locals :=
                    [({ id := 0 }, { addr := a_12, provenance := some ({ id := 7 }, ()) }),
                      ({ id := 1 }, { addr := a_13, provenance := some ({ id := 8 }, ()) }),
                      ({ id := 5 }, { addr := a_15, provenance := some ({ id := 9 }, ()) }),
                      ({ id := 10 }, { addr := a_17, provenance := some ({ id := 10 }, ()) }),
                      ({ id := 17 }, { addr := a_19, provenance := some ({ id := 11 }, ()) }),
                      ({ id := 20 }, { addr := a_21, provenance := some ({ id := 12 }, ()) }),
                      ({ id := 21 }, { addr := a_23, provenance := some ({ id := 13 }, ()) }),
                      ({ id := 23 }, { addr := a_25, provenance := some ({ id := 14 }, ()) }),
                      ({ id := 6 }, { addr := a_41, provenance := some ({ id := 18 }, ()) }),
                      ({ id := 7 }, { addr := a_44, provenance := some ({ id := 19 }, ()) }),
                      ({ id := 8 }, { addr := a_47, provenance := some ({ id := 20 }, ()) }),
                      ({ id := 9 }, { addr := a_50, provenance := some ({ id := 21 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 4 })
                      { addr := a_10, provenance := some ({ id := 6 }, ()) },
                  next_block := { id := 3 }, next_stmt := 0, extra := () },
                { func := fibonacciProg.fn_0 n,
                  locals :=
                    [({ id := 0 }, { addr := a_5, provenance := some ({ id := 4 }, ()) }),
                      ({ id := 1 }, { addr := a_8, provenance := some ({ id := 5 }, ()) }),
                      ({ id := 2 }, { addr := a_10, provenance := some ({ id := 6 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 2 })
                      { addr := 1, provenance := none },
                  next_block := { id := 0 }, next_stmt := 2, extra := () },
                { func := fibonacciProg.fn_2,
                  locals := [({ id := 0 }, { addr := a_3, provenance := some ({ id := 3 }, ()) })],
                  stack_pop_action := StackPopAction.BottomOfStack, next_block := { id := 0 }, next_stmt := 0, extra := () }],
            state := ThreadState.Enabled, unwind_payloads := [] }],
      active_thread := 0, synchronized_threads := [], locks := [], global_ptrs := [],
      fn_ptrs :=
        [({ id := 2 }, { addr := a_0, provenance := some ({ id := 0 }, ()) }),
          ({ id := 1 }, { addr := a_1, provenance := some ({ id := 1 }, ()) }),
          ({ id := 0 }, { addr := a_2, provenance := some ({ id := 2 }, ()) })],
      vtable_ptrs := [], stdout := "", stderr := "", choices := c }

/-- `Q` holds when the program stops after printing `fib n`. Irreducible on purpose: symbolic
execution passes every hypothesis to `simp`, which would otherwise try this one as a conditional
rewrite on every outcome of every step, and evaluate `toString (Nat.fib n.toNat)` for a
symbolic `n` until the recursion limit. Unfolded only once the program has stopped. -/
@[irreducible] def PrintsFib (n : Int) (Q : Outcome → Machine BasicMemory → Prop) : Prop :=
  ∀ m : Machine BasicMemory, m.stdout = s!"{Nat.fib n.toNat}\n" → Q (.term .MachineStop) m

/-- The loop of `fibonacci`, in the form of the loop rule `Exec.of_cycle`: from the invariant,
after at least one step, either one iteration leads back to it (`j + 1 < n`), or the run ends
with `fib n` printed (`j + 1 = n`). `Q` is any postcondition that holds when `fib n` is printed. -/
theorem fib_loop (o : Oracle) (n : Int) (hn1 : 1 ≤ n) (hn : n ≤ 93)
    (a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_25 a_28 a_30 a_32 a_41 a_44
      a_47 a_50 : Int)
    (h10 : a_10 % 8 = 0) (h12 : a_12 % 8 = 0) (h13 : a_13 % 8 = 0) (h19 : a_19 % 8 = 0)
    (h21 : a_21 % 8 = 0) (h41 : a_41 % 8 = 0) (h44 : a_44 % 8 = 0) (h47 : a_47 % 8 = 0)
    (h10' : 0 < a_10) (h12' : 0 < a_12) (h13' : 0 < a_13) (h19' : 0 < a_19) (h21' : 0 < a_21)
    (h41' : 0 < a_41) (h44' : 0 < a_44) (h47' : 0 < a_47)
    (h10'' : a_10 + 8 < 18446744073709551616) (h12'' : a_12 + 8 < 18446744073709551616)
    (h13'' : a_13 + 8 < 18446744073709551616)
    (h19'' : a_19 + 16 < 18446744073709551616) (h21'' : a_21 + 16 < 18446744073709551616)
    (h41'' : a_41 + 8 < 18446744073709551616) (h44'' : a_44 + 8 < 18446744073709551616)
    (h47'' : a_47 + 8 < 18446744073709551616)
    (Q : Outcome → Machine BasicMemory → Prop)
    (hQ : PrintsFib n Q)
    (m : Machine BasicMemory)
    (hm : FibInv n a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_25 a_28 a_30 a_32
      a_41 a_44 a_47 a_50 m) :
    AfterStep
      (Leads o (FibInv n a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_25 a_28 a_30
        a_32 a_41 a_44 a_47 a_50) Q)
      Q (Machine.step.run' o m) := by
  obtain ⟨j, nb, ab, bb, ib, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, tail, c,
    hj, rfl, rfl, rfl, rfl, htail, rfl⟩ := hm
  have hfa : ((Nat.fib j : Nat) : Int) < 18446744073709551616 := by
    have := fib_le_u64 (show j ≤ 93 by omega)
    omega
  have hfb : ((Nat.fib (j + 1) : Nat) : Int) < 18446744073709551616 := by
    have := fib_le_u64 (show j + 1 ≤ 93 by omega)
    omega
  by_cases hjn : (j : Int) + 1 < n
  · -- One iteration: `t = a + b = fib (j + 2)` cannot overflow because `j + 2 ≤ n ≤ 93`.
    clear hQ
    have hfs : ((Nat.fib j : Nat) : Int) + ((Nat.fib (j + 1) : Nat) : Int) < 18446744073709551616 := by
      have := fib_le_u64 (show j + 2 ≤ 93 by omega)
      rw [Nat.fib_add_two] at this
      omega
    generalize hx : ((Nat.fib j : Nat) : Int) = x at *
    generalize hy : ((Nat.fib (j + 1) : Nat) : Int) = y at *
    have hx0 : 0 ≤ x := by rw [← hx]; omega
    have hy0 : 0 ≤ y := by rw [← hy]; omega
    simp only [u64Bytes]
    minirust_exec
    minirust_branches
    all_goals (repeat minirust_intro1)
    iterate 33 minirust_step
    -- Back at the loop header, after `j + 1` iterations: `a = fib (j + 1)`, `b = fib (j + 2)`.
    refine Leads.here ⟨j + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · push_cast; omega
    · exact (u64Bytes_small (by omega) (by omega)).symm
    · rw [hy]; rfl
    · have : ((Nat.fib (j + 1 + 1) : Nat) : Int) = x + y := by
        rw [← hx, ← hy, Nat.fib_add_two]; push_cast; ring
      rw [this]; rfl
    · rw [u64Bytes_small (by omega) (by omega)]; push_cast; rfl
    · exact List.forall_mem_append.mpr ⟨htail, by simp⟩
  · -- The exit: `i = n`; `fibonacci` returns `b = fib n`, `main` prints it.
    obtain rfl : n = (j : Int) + 1 := by omega
    have htn : ((j : Int) + 1).toNat = j + 1 := by omega
    -- The leak check at the end of the program: the loop's dead allocations are stack allocations.
    have hnoheap : ∀ x ∈ tail, x.live = true → ¬x.kind = AllocationKind.Heap := by
      intro x hx _; rw [htail x hx]; decide
    simp only [u64Bytes]
    minirust_exec
    minirust_branches
    all_goals (repeat minirust_intro1)
    repeat minirust_step
    -- The leak check split the end of the run in two: no live heap allocation (the program
    -- stops after printing `fib n`), or a leak, which contradicts `hnoheap`.
    all_goals first
      | (intro _; unfold PrintsFib at hQ; apply hQ; simp [htn])
      | (unfold PrintsFib at hQ; apply hQ; simp [htn])
      | (exfalso; exact hnoheap _ (by assumption) (by assumption) (by assumption))
      | (exfalso; contradiction)

/-- **The constant-space Fibonacci is correct and safe**: for every `n` with `0 ≤ n ≤ 93`
(exactly the `n` for which `fib n` fits in a `u64`), `print(fibonacci(n))` stops normally and
prints `fib n`, for all fuel and all oracles. -/
theorem fibonacci_spec (fuel : Nat) (o : Oracle) (n : Int) (hn0 : 0 ≤ n) (hn : n ≤ 93) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{Nat.fib n.toNat}\n")
      (interp BasicMemory () fuel (fibonacciProg n) o) := by
  by_cases hz : n = 0
  · -- `fibonacci(0)` returns `0` before the loop.
    subst hz
    refine partialCorrect_of_init ?_ fuel
    minirust_init
    repeat minirust_step
  have hn1 : 1 ≤ n := by omega
  refine partialCorrect_of_init ?_ fuel
  minirust_init_exec
  iterate 30 minirust_xstep
  refine Exec.of_leads (I := FibInv n a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21
    a_23 a_25 a_28 a_30 a_32 a_41 a_44 a_47 a_50) ?_ ?_
  · refine Exec.of_cycle ?_
    intro m hm
    exact fib_loop o n hn1 hn a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_25
      a_28 a_30 a_32 a_41 a_44 a_47 a_50 (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      _ (by unfold PrintsFib; exact fun m h => ⟨rfl, h⟩) m hm
  · -- Loop entry: `j = 0`, `a = fib 0 = 0`, `b = fib 1 = 1`, `i = 1`.
    intro m hm
    subst hm
    exact Leads.here ⟨0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, [], _, by omega,
      (u64Bytes_small hn0 (by omega)).symm, by rfl, by rfl, by rfl, by simp, rfl⟩

end MiniRust.Examples
