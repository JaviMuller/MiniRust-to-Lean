import MiniRustLean.Proof.Call
import MiniRustLean.Proof.Bytes
import Mathlib.Tactic.Ring
import Examples.Programs

/-!
# `sumTo_spec`: a recursive function, by a summary proved by induction

`rust/sum_to.rs`: `fn sum_to(n: u64) -> u64 { if n == 0 { 0 } else { n + sum_to(n - 1) } }`,
and `main` prints `sum_to(n)`. `sumToProg n` is that program with `n` abstracted.

`sumTo_summary` is the function summary of `sum_to` (`MiniRustLean.Proof.Call`): called with `v`
from any caller in any context, it returns `0 + 1 + … + v`. It is proved by induction on `v`:
symbolic execution of the body up to the recursive call `sum_to(v - 1)`, the induction
hypothesis there (`minirust_call`: the hypothesis is the summary of the inner call, whose caller
is `sum_to` itself), then the rest of the body up to the return. `sumTo_spec` uses the summary
at the call in `main`.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `0 + 1 + … + v`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | v + 1 => (v + 1) + sumTo v

/-- The function pointers of `sumToProg` (`sum_to`, the start function, `main`), at the
addresses the oracle chose. -/
def sumFnPtrs (a_0 a_1 a_2 : Int) : Map FnName (ThinPointer BasicProvenance) :=
  [(⟨1⟩, ⟨a_0, some (⟨0⟩, ())⟩), (⟨2⟩, ⟨a_1, some (⟨1⟩, ())⟩), (⟨0⟩, ⟨a_2, some (⟨2⟩, ())⟩)]

/-- The frame of a call of `sum_to` right after the `Call` step: its return local (allocation
`k`, at `x0`) and argument (allocation `k + 1`, at `x1`); it returns to block `nb` of the
caller, storing the result at `raddr` (allocation `r`). -/
def sumToFrame (k : Nat) (x0 x1 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := sumToProg.fn_1
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨7⟩
    next_stmt := 0
    extra := () }

/-- **Summary of `sum_to`**: called with `v` (whose sum fits in a `u64`) from any caller, in any
context, `sum_to` returns `sumTo v` without stopping the program. -/
theorem sumTo_summary (o : Oracle) (N a_0 a_1 a_2 : Int) (v : Nat) (hv : sumTo v < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      Leads o (CallExit (sumToProg N) [] (sumFnPtrs a_0 a_1 a_2) [] pre r raddr 8 (u64Bytes (sumTo v))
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
    -- up to the recursive call `sum_to(v)`
    iterate 20 minirust_step
    minirust_call (ih hv') entering 2
    simp only [soloMachine, u64Bytes]
    repeat minirust_step
    minirust_return

/-- Gauss: `0 + 1 + … + n = n (n + 1) / 2`. -/
theorem sumTo_eq (n : Nat) : sumTo n = n * (n + 1) / 2 := by
  have h : 2 * sumTo n = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ v ih => simp only [sumTo, Nat.mul_add, ih]; ring
  omega

/-- **`sum_to` is correct**: for every `n` with `n (n + 1) / 2 < 2^64` (no overflow), the program
prints `n (n + 1) / 2` and stops, for all fuel and all oracles. -/
theorem sumTo_spec (fuel : Nat) (o : Oracle) (n : Nat) (hn : n * (n + 1) / 2 < 18446744073709551616) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{n * (n + 1) / 2}\n")
      (interp BasicMemory () fuel (sumToProg n) o) := by
  rw [← sumTo_eq] at hn ⊢
  have hn' : (n : Int) < 18446744073709551616 := by
    have : n ≤ sumTo n := by cases n <;> simp [sumTo]
    omega
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  iterate 5 minirust_step
  minirust_call (sumTo_summary o n _ _ _ n hn) entering 2
  simp only [soloMachine, u64Bytes]
  repeat minirust_step

end MiniRust.Examples
