import Examples.Programs
import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Slice
import MiniRustLean.Proof.Call
import MiniRustLean.Proof.IntRange

/-!
# Kadane's algorithm (AV-0046): the program and the summary of `max`

`rust/kadane.rs` is AV-0046 `maximum_subarray_sum` as its algorithm, on `static INPUT: &[i64]`.
`kadaneProg xs` is that program with its globals rebuilt from any list `xs`.

`kadMax_summary` is the total summary of `std::cmp::max::<i64>` (fn 2, which calls `max_by` and
`Ord::cmp`): from any caller, with `i64` arguments `x`, `y`, it returns `max x y`. The loop proof
applies it at both calls of `max` (`minirust_call`) instead of stepping through `max` each time,
which would split into a case per comparison outcome.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The globals of `kadane.rs` for the input `xs`: global 0 is the `&[i64]` (a pointer to global 1,
then the length), global 1 the elements, global 2 the message of `usize::unchecked_add`'s
precondition check. -/
def kadaneGlobals (xs : List Int) : Map GlobalName Global :=
  [(⟨0⟩, { bytes := [0, 0, 0, 0, 0, 0, 0, 0].map some ++ (i64LE xs.length).map some,
           relocations := [(0, ⟨⟨1⟩, 0⟩)], align := 8 }),
   (⟨2⟩, { bytes := ([117, 110, 115, 97, 102, 101, 32, 112, 114, 101, 99, 111, 110, 100, 105, 116, 105, 111, 110, 40, 115, 41, 32, 118, 105, 111, 108, 97, 116, 101, 100, 58, 32, 117, 115, 105, 122, 101, 58, 58, 117, 110, 99, 104, 101, 99, 107, 101, 100, 95, 97, 100, 100, 32, 99, 97, 110, 110, 111, 116, 32, 111, 118, 101, 114, 102, 108, 111, 119, 10, 10, 84, 104, 105, 115, 32, 105, 110, 100, 105, 99, 97, 116, 101, 115, 32, 97, 32, 98, 117, 103, 32, 105, 110, 32, 116, 104, 101, 32, 112, 114, 111, 103, 114, 97, 109, 46, 32, 84, 104, 105, 115, 32, 85, 110, 100, 101, 102, 105, 110, 101, 100, 32, 66, 101, 104, 97, 118, 105, 111, 114, 32, 99, 104, 101, 99, 107, 32, 105, 115, 32, 111, 112, 116, 105, 111, 110, 97, 108, 44, 32, 97, 110, 100, 32, 99, 97, 110, 110, 111, 116, 32, 98, 101, 32, 114, 101, 108, 105, 101, 100, 32, 111, 110, 32, 102, 111, 114, 32, 115, 97, 102, 101, 116, 121, 46]).map some, relocations := [], align := 1 }),
   (⟨1⟩, { bytes := (xs.flatMap i64LE).map some, relocations := [], align := 8 })]

/-- `kadane.rs` with the input slice `xs`. -/
def kadaneProg (xs : List Int) : Program := { kadane0 with globals := kadaneGlobals xs }

/-- The global pointers of `kadaneProg` after `Machine.init`, at the addresses the oracle chose. -/
def kadGlobalPtrs (a_0 a_1 a_2 : Int) : Map GlobalName (ThinPointer BasicProvenance) :=
  [(⟨0⟩, ⟨a_0, some (⟨0⟩, ())⟩), (⟨2⟩, ⟨a_1, some (⟨1⟩, ())⟩), (⟨1⟩, ⟨a_2, some (⟨2⟩, ())⟩)]

/-- The function pointers of `kadaneProg` after `Machine.init`. -/
def kadFnPtrs (a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 : Int) : Map FnName (ThinPointer BasicProvenance) :=
  [(⟨18⟩, ⟨a_3, some (⟨3⟩, ())⟩),
   (⟨10⟩, ⟨a_4, some (⟨4⟩, ())⟩),
   (⟨12⟩, ⟨a_5, some (⟨5⟩, ())⟩),
   (⟨14⟩, ⟨a_6, some (⟨6⟩, ())⟩),
   (⟨22⟩, ⟨a_7, some (⟨7⟩, ())⟩),
   (⟨23⟩, ⟨a_8, some (⟨8⟩, ())⟩),
   (⟨15⟩, ⟨a_9, some (⟨9⟩, ())⟩),
   (⟨0⟩, ⟨a_10, some (⟨10⟩, ())⟩),
   (⟨17⟩, ⟨a_11, some (⟨11⟩, ())⟩),
   (⟨4⟩, ⟨a_12, some (⟨12⟩, ())⟩),
   (⟨3⟩, ⟨a_13, some (⟨13⟩, ())⟩),
   (⟨2⟩, ⟨a_14, some (⟨14⟩, ())⟩),
   (⟨11⟩, ⟨a_15, some (⟨15⟩, ())⟩),
   (⟨16⟩, ⟨a_16, some (⟨16⟩, ())⟩),
   (⟨5⟩, ⟨a_17, some (⟨17⟩, ())⟩),
   (⟨8⟩, ⟨a_18, some (⟨18⟩, ())⟩),
   (⟨21⟩, ⟨a_19, some (⟨19⟩, ())⟩),
   (⟨20⟩, ⟨a_20, some (⟨20⟩, ())⟩),
   (⟨1⟩, ⟨a_21, some (⟨21⟩, ())⟩),
   (⟨19⟩, ⟨a_22, some (⟨22⟩, ())⟩),
   (⟨6⟩, ⟨a_23, some (⟨23⟩, ())⟩),
   (⟨13⟩, ⟨a_24, some (⟨24⟩, ())⟩),
   (⟨7⟩, ⟨a_25, some (⟨25⟩, ())⟩),
   (⟨9⟩, ⟨a_26, some (⟨26⟩, ())⟩)]

/-- The frame of a call of `max::<i64>` (fn 2) right after the `Call` step: its return local
(allocation `k`, at `x0`) and arguments (allocations `k + 1`, `k + 2`); it returns to block `nb`
of the caller, storing the result at `raddr` (allocation `r`). -/
def kadMaxFrame (k : Nat) (x0 x1 x2 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := kadane0.fn_2
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **Total summary of `std::cmp::max::<i64>`**: called with `i64` values `x`, `y` from any caller,
every run returns `max x y` to the caller. -/
theorem kadMax_summary (o : Oracle) (xs : List Int) (a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 : Int) (x y : Int)
    (hx : I64 x) (hy : I64 y) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit (kadaneProg xs) (kadGlobalPtrs a_0 a_1 a_2) (kadFnPtrs a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26) [] pre r raddr 8 (i64Arr (max x y))
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine (kadaneProg xs) (kadGlobalPtrs a_0 a_1 a_2) (kadFnPtrs a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26) []
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨i64Arr x, x1, 8, .Stack, true, ()⟩,
            ⟨i64Arr y, x2, 8, .Stack, true, ()⟩])
          acc (kadMaxFrame k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨hy0, hy1⟩ := I64.bounds hy
  have hg : (kadaneProg xs).globals = kadaneGlobals xs := rfl
  have hf : (kadaneProg xs).functions = kadane0.functions := rfl
  have hs : (kadaneProg xs).start = kadane0.start := rfl
  have hv : (kadaneProg xs).vtables = kadane0.vtables := rfl
  have ht : (kadaneProg xs).traits = kadane0.traits := rfl
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [soloMachine, kadMaxFrame, kadFnPtrs, kadGlobalPtrs, i64Arr, i64LE, List.map_cons, List.map_nil]
  repeat' minirust_step
  all_goals minirust_return

end MiniRust.Examples
