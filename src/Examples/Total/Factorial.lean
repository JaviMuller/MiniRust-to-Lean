import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Bytes
import Examples.Triples.Factorial

/-!
# `factorial_total`: total correctness of a loop, by a variant

`factorial` of `Examples.Triples.Factorial`, for total correctness. The loop invariant is
`∃ j, FactInvP … j m` (`FactInvP` is `FactInv` with the iteration count `j` as a parameter), and
the variant is `n - j`: each iteration goes from `FactInvP j` to `FactInvP (j + 1)` while `j < n`
(`Reaches.cycleEx`). The steps are the same symbolic execution as `fact_loop`.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `FactInv` after exactly `j` iterations. -/
def FactInvP (n : Int) (a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_26 a_29 a_32 : Int)
    (j : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (nb rb ib : Array (AbstractByte BasicProvenance))
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : AbstractByte BasicProvenance)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : AbstractByte BasicProvenance)
    (tail : List Allocation) (c : Nat),
    (j : Int) ≤ n ∧ nb = u64Bytes n ∧ rb = u64Bytes (Nat.factorial j : Int) ∧
    ib = u64Bytes ((j : Int) + 1) ∧ (∀ a ∈ tail, a.kind = AllocationKind.Stack) ∧ m =
    { prog := factorialProg n,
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
                  { data := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15],
                    addr := a_17, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15],
                    addr := a_19, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_21, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_23, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := rb, addr := a_26, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := ib, addr := a_29, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_32, align := 1, kind := AllocationKind.Stack, live := true, extra := () }] ++ tail)) },
          accesses := [] },
      intptrcast := { exposed := [] },
      threads :=
        [{ stack :=
              [{ func := factorialProg.fn_1,
                  locals :=
                    [({ id := 0 }, { addr := a_12, provenance := some ({ id := 7 }, ()) }),
                      ({ id := 1 }, { addr := a_13, provenance := some ({ id := 8 }, ()) }),
                      ({ id := 5 }, { addr := a_15, provenance := some ({ id := 9 }, ()) }),
                      ({ id := 10 }, { addr := a_17, provenance := some ({ id := 10 }, ()) }),
                      ({ id := 11 }, { addr := a_19, provenance := some ({ id := 11 }, ()) }),
                      ({ id := 12 }, { addr := a_21, provenance := some ({ id := 12 }, ()) }),
                      ({ id := 14 }, { addr := a_23, provenance := some ({ id := 13 }, ()) }),
                      ({ id := 2 }, { addr := a_26, provenance := some ({ id := 14 }, ()) }),
                      ({ id := 3 }, { addr := a_29, provenance := some ({ id := 15 }, ()) }),
                      ({ id := 4 }, { addr := a_32, provenance := some ({ id := 16 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 4 })
                      { addr := a_10, provenance := some ({ id := 6 }, ()) },
                  next_block := { id := 1 }, next_stmt := 0, extra := () },
                { func := factorialProg.fn_0 n,
                  locals :=
                    [({ id := 0 }, { addr := a_5, provenance := some ({ id := 4 }, ()) }),
                      ({ id := 1 }, { addr := a_8, provenance := some ({ id := 5 }, ()) }),
                      ({ id := 2 }, { addr := a_10, provenance := some ({ id := 6 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 2 })
                      { addr := 1, provenance := none },
                  next_block := { id := 0 }, next_stmt := 2, extra := () },
                { func := factorialProg.fn_2,
                  locals := [({ id := 0 }, { addr := a_3, provenance := some ({ id := 3 }, ()) })],
                  stack_pop_action := StackPopAction.BottomOfStack, next_block := { id := 0 }, next_stmt := 0, extra := () }],
            state := ThreadState.Enabled, unwind_payloads := [] }],
      active_thread := 0, synchronized_threads := [], locks := [], global_ptrs := [],
      fn_ptrs :=
        [({ id := 0 }, { addr := a_0, provenance := some ({ id := 0 }, ()) }),
          ({ id := 2 }, { addr := a_1, provenance := some ({ id := 1 }, ()) }),
          ({ id := 1 }, { addr := a_2, provenance := some ({ id := 2 }, ()) })],
      vtable_ptrs := [], stdout := "", stderr := "", choices := c }

/-- One round of the loop for total correctness: from `FactInvP j`, every run reaches
`FactInvP (j + 1)` (when `j < n`: the variant `n - j` decreases) or ends with `n!` printed. -/
theorem fact_loop_total (o : Oracle) (n : Int) (hn0 : 0 ≤ n) (hn : n ≤ 20)
    (a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_26 a_29 a_32 : Int)
    (h10 : a_10 % 8 = 0) (h12 : a_12 % 8 = 0) (h13 : a_13 % 8 = 0) (h17 : a_17 % 8 = 0)
    (h19 : a_19 % 8 = 0) (h26 : a_26 % 8 = 0) (h29 : a_29 % 8 = 0)
    (h10' : 0 < a_10) (h12' : 0 < a_12) (h13' : 0 < a_13) (h17' : 0 < a_17) (h19' : 0 < a_19)
    (h26' : 0 < a_26) (h29' : 0 < a_29)
    (h10'' : a_10 + 8 < 18446744073709551616) (h12'' : a_12 + 8 < 18446744073709551616)
    (h13'' : a_13 + 8 < 18446744073709551616)
    (h17'' : a_17 + 16 < 18446744073709551616) (h19'' : a_19 + 16 < 18446744073709551616)
    (h26'' : a_26 + 8 < 18446744073709551616) (h29'' : a_29 + 8 < 18446744073709551616)
    (Q : Outcome → Machine BasicMemory → Prop)
    (hQ : PrintsFactorial n Q) (j : Nat)
    (m : Machine BasicMemory)
    (hm : FactInvP n a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_26 a_29 a_32 j m) :
    Reaches o (fun m' => ∃ j', FactInvP n a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_26 a_29 a_32 j' m' ∧ n.toNat - j' < n.toNat - j) Q m := by
  obtain ⟨nb, rb, ib, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, tail, c,
    hj, rfl, rfl, rfl, htail, rfl⟩ := hm
  have hf : ((Nat.factorial j : Nat) : Int) < 18446744073709551616 := by
    have := factorial_le_u64 (show j ≤ 20 by omega)
    omega
  refine Reaches.step ?_
  by_cases hjn : (j : Int) < n
  · clear hQ
    have hf1 : ((Nat.factorial j : Nat) : Int) * ((j : Int) + 1) < 18446744073709551616 := by
      have h1 : (j + 1) * Nat.factorial j < 18446744073709551616 := by
        have := factorial_le_u64 (show j + 1 ≤ 20 by omega)
        rwa [Nat.factorial_succ] at this
      have : ((Nat.factorial j : Nat) : Int) * ((j : Int) + 1) =
          (((j + 1) * Nat.factorial j : Nat) : Int) := by
        push_cast; ring
      rw [this]; exact_mod_cast h1
    have hf2 : 0 ≤ ((Nat.factorial j : Nat) : Int) * ((j : Int) + 1) := by positivity
    generalize hr : ((Nat.factorial j : Nat) : Int) = r at *
    simp only [u64Bytes]
    minirust_exec
    minirust_branches
    all_goals (repeat minirust_intro1)
    iterate 20 minirust_step
    -- Back at the loop header after `j + 1` iterations: the variant `n - j` decreased.
    refine Reaches.here ⟨j + 1, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, rfl⟩, by omega⟩
    · push_cast; omega
    · exact (u64Bytes_small hn0 (by omega)).symm
    · have : ((Nat.factorial (j + 1) : Nat) : Int) = r * ((j : Int) + 1) := by
        rw [← hr, Nat.factorial_succ]; push_cast; ring
      rw [this]; rfl
    · rw [u64Bytes_small (by omega) (by omega)]; push_cast; rfl
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact htail a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> rfl
  · obtain rfl : n = (j : Int) := by omega
    have hnoheap : ∀ x ∈ tail, x.live = true → ¬x.kind = AllocationKind.Heap := by
      intro x hx _; rw [htail x hx]; decide
    simp only [u64Bytes]
    minirust_exec
    minirust_branches
    all_goals (repeat minirust_intro1)
    repeat minirust_step
    all_goals first
      | (intro _; unfold PrintsFactorial at hQ; apply hQ; simp)
      | (unfold PrintsFactorial at hQ; apply hQ; simp)
      | (exfalso; exact hnoheap _ (by assumption) (by assumption) (by assumption))
      | (exfalso; contradiction)

/-- **The iterative factorial is totally correct**: for every `0 ≤ n ≤ 20`, every run of
`print(factorial(n))` ends (the loop terminates), printing `n!`. -/
theorem factorial_total (n : Int) (hn0 : 0 ≤ n) (hn : n ≤ 20) :
    TotallyCorrect BasicMemory () (factorialProg n)
      (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{Nat.factorial n.toNat}\n") := by
  refine TotallyCorrect.of_init fun o => ?_
  minirust_init_total
  iterate 17 minirust_step
  refine Ends.cycleEx (FactInvP n a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_26 a_29 a_32)
    (fun j => n.toNat - j) ?_ 0 _ ?_
  · intro j m hm
    exact fact_loop_total o n hn0 hn a_0 a_1 a_2 a_3 a_5 a_8 a_10 a_12 a_13 a_15 a_17 a_19 a_21 a_23 a_26 a_29 a_32 (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) _
      (by unfold PrintsFactorial; exact fun m h => ⟨rfl, h⟩) j m hm
  · -- Loop entry: `j = 0`, `r = 0! = 1`, `i = 1`.
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, [], _, by omega,
      (u64Bytes_small hn0 (by omega)).symm, by rfl, by rfl, by simp, rfl⟩

end MiniRust.Examples
