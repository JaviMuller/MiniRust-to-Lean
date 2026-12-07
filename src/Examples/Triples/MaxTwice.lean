import MiniRustLean.Proof.Call
import MiniRustLean.Proof.Bytes
import Examples.Programs
import MiniRustLean.Proof.IntRange

/-!
# `maxTwice_spec`: one function summary, used at two calls

`rust/max_twice.rs`: `#[inline(never)] fn max(a: i32, b: i32) -> i32 { if a >= b { a } else { b } }`,
and `main` prints `max(max(a, b), c)`. `maxTwiceProg a b c` is that program with the three
constants abstracted.

`max_summary` is proved once, by symbolic execution of `max` with its caller's context symbolic
(both outcomes of the comparison). `main` uses it at both calls (`minirust_call`); the second call
receives the first call's result as its argument, and its context contains the first call's
dead allocations.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The function pointers of `maxTwiceProg` (`max`, the start function, `main`), at the addresses
the oracle chose. -/
def maxFnPtrs (a_0 a_1 a_2 : Int) : Map FnName (ThinPointer BasicProvenance) :=
  [(⟨1⟩, ⟨a_0, some (⟨0⟩, ())⟩), (⟨2⟩, ⟨a_1, some (⟨1⟩, ())⟩), (⟨0⟩, ⟨a_2, some (⟨2⟩, ())⟩)]

/-- The frame of a call of `max` right after the `Call` step: its return local (allocation `k`,
at `x0`) and arguments (allocations `k + 1`, `k + 2`); it returns to block `nb` of the caller,
storing the result at `raddr` (allocation `r`). -/
def maxFrame (k : Nat) (x0 x1 x2 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := maxTwiceProg.fn_1
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **Summary of `max`**: called with `i32` values `x`, `y` from any caller, in any context, `max`
returns `max x y` without stopping the program. -/
theorem max_summary (o : Oracle) (A B C a_0 a_1 a_2 : Int) (x y : Int)
    (hx : I32 x) (hy : I32 y) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 4 4 →
      raddr % 4 = 0 → 0 < raddr → raddr + 4 < 18446744073709551616 →
      x0 % 4 = 0 → 0 < x0 → x0 + 4 < 18446744073709551616 →
      x1 % 4 = 0 → 0 < x1 → x1 + 4 < 18446744073709551616 →
      x2 % 4 = 0 → 0 < x2 → x2 + 4 < 18446744073709551616 →
      Leads o (CallExit (maxTwiceProg A B C) [] (maxFnPtrs a_0 a_1 a_2) [] pre r raddr 4 (i32Bytes (max x y))
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine (maxTwiceProg A B C) [] (maxFnPtrs a_0 a_1 a_2) []
          (pre ++ [⟨Array.replicate 4 .Uninit, x0, 4, .Stack, true, ()⟩, ⟨i32Bytes x, x1, 4, .Stack, true, ()⟩,
            ⟨i32Bytes y, x2, 4, .Stack, true, ()⟩])
          acc (maxFrame k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hx0, hx⟩ := I32.bounds hx
  obtain ⟨hy0, hy⟩ := I32.bounds hy
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  obtain ⟨b0, b1, b2, b3, hrl, hR, hR'⟩ := hslot.elim4
  simp only [soloMachine, maxFrame, maxFnPtrs, i32Bytes]
  repeat' minirust_step
  all_goals minirust_return

/-- **`max(max(a, b), c)` is the greatest of the three**: for all `i32` values, the program prints
`max (max a b) c` and stops, for all fuel and all oracles. One summary, used at both calls. -/
theorem maxTwice_spec (fuel : Nat) (o : Oracle) (a b c : Int)
    (ha : I32 a) (hb : I32 b)
    (hc : I32 c) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{max (max a b) c}\n")
      (interp BasicMemory () fuel (maxTwiceProg a b c) o) := by
  obtain ⟨ha0, ha1⟩ := I32.bounds ha
  obtain ⟨hb0, hb1⟩ := I32.bounds hb
  obtain ⟨hc0, hc1⟩ := I32.bounds hc
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  -- up to the call `max(a, b)`
  iterate 6 minirust_step
  minirust_call (max_summary o a b c _ _ _ a b ha hb) entering 3
  simp only [soloMachine, maxFnPtrs, i32Bytes]
  -- the call `max(max(a, b), c)`
  iterate 1 minirust_step
  minirust_call (max_summary o a b c _ _ _ (max a b) c (by simp only [I32_iff] at ha hb ⊢; omega) hc) entering 3
  simp only [soloMachine, maxFnPtrs, i32Bytes]
  repeat minirust_step
  minirust_no_leak

end MiniRust.Examples
