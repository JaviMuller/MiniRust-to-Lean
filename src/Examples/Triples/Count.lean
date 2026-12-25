import MiniRustCore.Step.Run
import MiniRustTools.Speed.Engine
import Examples.Programs

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The loop invariant of `count_spec`, at the loop header (block 1, statement 0): `i = k` with
`0 ≤ k ≤ 10`. The parameters are the addresses allocated before the loop (oracle answers). What
changes between iterations is abstracted: the 8 bytes of local 6 (the overflow-checked sum), the
dead allocations of locals 4 and 5 appended to the allocation list (`tail`, all stack
allocations), and the number of oracle choices `c`. A definition, so that `simp` leaves it
alone during symbolic execution. -/
def CountInv (a_0 a_1 a_2 a_4 a_6 a_8 a_10 a_12 a_15 a_18 : Int) (m : Machine BasicMemory) : Prop :=
  ∃ (k : Int) (b0 b1 b2 b3 b4 b5 b6 b7 : AbstractByte BasicProvenance)
      (tail : List Allocation) (c : Nat), 0 ≤ k ∧ k ≤ 10 ∧
      (∀ a ∈ tail, a.kind = AllocationKind.Stack) ∧ m =
    { prog := count,
      mem :=
        { memory :=
            { allocations :=
                AllocList.ofArray (List.toArray ([{ data := #[], addr := a_0, align := 1, kind := AllocationKind.Function, live := true, extra := () },
                  { data := #[], addr := a_1, align := 1, kind := AllocationKind.Function, live := true, extra := () },
                  { data := #[], addr := a_2, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_4, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_6, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[b0, b1, b2, b3, b4, b5, b6, b7], addr := a_8, align := 4,
                    kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_10, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_12, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[AbstractByte.Init (UInt8.ofNat k.toNat) none, AbstractByte.Init 0 none,
                      AbstractByte.Init 0 none, AbstractByte.Init 0 none],
                    addr := a_15, align := 4, kind := AllocationKind.Stack, live := true, extra := () },
                  { data := #[], addr := a_18, align := 1, kind := AllocationKind.Stack, live := true, extra := () }] ++ tail)) },
          accesses := [] },
      intptrcast := { exposed := [] },
      threads :=
        [{ stack :=
              [{ func := count.fn_0,
                  locals :=
                    [({ id := 0 }, { addr := a_4, provenance := some ({ id := 3 }, ()) }),
                      ({ id := 3 }, { addr := a_6, provenance := some ({ id := 4 }, ()) }),
                      ({ id := 6 }, { addr := a_8, provenance := some ({ id := 5 }, ()) }),
                      ({ id := 7 }, { addr := a_10, provenance := some ({ id := 6 }, ()) }),
                      ({ id := 9 }, { addr := a_12, provenance := some ({ id := 7 }, ()) }),
                      ({ id := 1 }, { addr := a_15, provenance := some ({ id := 8 }, ()) }),
                      ({ id := 2 }, { addr := a_18, provenance := some ({ id := 9 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 2 }) { addr := 1, provenance := none },
                  next_block := { id := 1 }, next_stmt := 0, extra := () },
                { func := count.fn_1, locals := [({ id := 0 }, { addr := a_2, provenance := some ({ id := 2 }, ()) })],
                  stack_pop_action := StackPopAction.BottomOfStack, next_block := { id := 0 }, next_stmt := 0, extra := () }],
            state := ThreadState.Enabled, unwind_payloads := [] }],
      active_thread := 0, synchronized_threads := [], locks := [], global_ptrs := [],
      fn_ptrs :=
        [({ id := 0 }, { addr := a_0, provenance := some ({ id := 0 }, ()) }),
          ({ id := 1 }, { addr := a_1, provenance := some ({ id := 1 }, ()) })],
      vtable_ptrs := [], stdout := "", stderr := "", choices := c }

/-- `rust/count.rs`: `let mut i = 0u32; while i < 10 { i += 1; } print(i)` stops normally and
prints `10`. The loop is proved with the back-edge rule `Exec.of_cycle`: the invariant says the
machine is at the loop header (block 1) with `i = k`, `0 ≤ k ≤ 10`; it abstracts what changes
between iterations (the bytes of the overflow-checked sum in local 6, the dead allocations of
locals 4 and 5 appended to the allocation list, the number of oracle choices). -/
theorem count_spec (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = "10\n")
      (interp BasicMemory () fuel count o) := by
  refine partialCorrect_of_init ?_ fuel
  minirust_init_exec
  iterate 10 minirust_xstep
  refine Exec.of_leads (I := CountInv a_0 a_1 a_2 a_4 a_6 a_8 a_10 a_12 a_15 a_18) ?_ ?_
  · refine Exec.of_cycle ?_
    rintro m ⟨k, b0, b1, b2, b3, b4, b5, b6, b7, tail, c, hk0, hk10, htail, rfl⟩
    by_cases hlt : k < 10
    · minirust_exec
      minirust_branches
      iterate 11 minirust_step
      -- Back at the loop header with `k + 1`: the invariant again.
      refine Leads.here ⟨k + 1, _, _, _, _, _, _, _, _, _, _, ?_, ?_, ?_, rfl⟩
      · omega
      · omega
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact htail a ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · rfl
          · rcases List.mem_cons.mp ha with rfl | ha
            · rfl
            · exact absurd ha List.not_mem_nil
    · obtain rfl : k = 10 := by omega
      minirust_exec
      minirust_branches
      repeat minirust_step
  · intro m hm
    subst hm
    exact Leads.here ⟨0, _, _, _, _, _, _, _, _, [], 20, by omega, by omega, by simp, rfl⟩

end MiniRust.Examples
