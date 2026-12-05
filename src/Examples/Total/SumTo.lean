import MiniRustLean.Proof.Call
import Examples.Triples.SumTo

/-!
# `sumTo_total`: total correctness of a recursive function

`sum_to` of `Examples.Triples.SumTo`. The total summary `sumTo_summary_total` is a `Reaches`
(every run of the call returns, in finitely many steps), proved by induction on the argument:
the induction hypothesis is the total summary of the recursive call (`Reaches.call`). The
recursion terminates because the argument decreases, which is the induction.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **Total summary of `sum_to`**: called with `v` from any caller, every run returns `sumTo v`
to the caller (the call terminates). -/
theorem sumTo_summary_total (o : Oracle) (N a_0 a_1 a_2 : Int) (v : Nat)
    (hv : sumTo v < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      Reaches o (CallExit (sumToProg N) [] (sumFnPtrs a_0 a_1 a_2) [] pre r raddr 8 (u64Bytes (sumTo v))
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine (sumToProg N) [] (sumFnPtrs a_0 a_1 a_2) []
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨u64Bytes v, x1, 8, .Stack, true, ()⟩])
          acc (sumToFrame k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  induction v with
  | zero =>
    intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' hx0 hx0' hx0'' hx1 hx1' hx1''
    subst hk
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
    simp only [soloMachine, sumToFrame, sumFnPtrs, u64Bytes]
    repeat minirust_step
    minirust_return
  | succ v ih =>
    intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' hx0 hx0' hx0'' hx1 hx1' hx1''
    subst hk
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
    have hv' : sumTo v < 18446744073709551616 := by simp only [sumTo] at hv; omega
    have hsum : (v : Int) + 1 + (sumTo v : Int) < 18446744073709551616 := by simp only [sumTo] at hv; omega
    simp only [soloMachine, sumToFrame, sumFnPtrs, u64Bytes, Nat.cast_succ]
    iterate 20 minirust_step
    minirust_call (ih hv') entering 2
    simp only [soloMachine, u64Bytes]
    repeat minirust_step
    minirust_return

/-- **`sum_to` is totally correct**: for every `n` with `n (n + 1) / 2 < 2^64`, every run ends,
printing `n (n + 1) / 2`. -/
theorem sumTo_total (n : Nat) (hn : n * (n + 1) / 2 < 18446744073709551616) :
    TotallyCorrect BasicMemory () (sumToProg n)
      (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{n * (n + 1) / 2}\n") := by
  rw [← sumTo_eq] at hn ⊢
  have hn' : (n : Int) < 18446744073709551616 := by
    have : n ≤ sumTo n := by cases n <;> simp [sumTo]
    omega
  refine TotallyCorrect.of_init fun o => ?_
  minirust_init_total
  iterate 5 minirust_step
  minirust_call (sumTo_summary_total o n _ _ _ n hn) entering 2
  simp only [soloMachine, u64Bytes]
  repeat minirust_step

end MiniRust.Examples
