import Examples.Slice.KadaneMax

/-!
# `kadane_total`: Kadane's algorithm (AV-0046) on a slice of any length

`rust/kadane.rs` is AV-0046 `maximum_subarray_sum` as its algorithm: `cur = max(a[i], cur + a[i])`,
`best = max(best, cur)` over `for i in 1..n`, then `print(best)`. `kadaneProg xs` is that program
with the input slice rebuilt from any list `xs` (`Slice/KadaneMax.lean`).

* Specification: `spec_sum` is AV-0046's; `kad` runs Kadane's recurrence over a list, and
  `kadane_correct` proves that its `best` meets AV-0046's postcondition (no non-empty contiguous
  subarray has a larger sum, and one has exactly that sum), via the invariant `KadInv`.
* Loop: `KadLoopInv … i` (generated from the machine at the loop header, fn 1, block 5) says
  that `cur` and `best` hold `kad xs[1..i)` and the iterator holds `i`; the variant is
  `xs.length - i` (`Ends.cycleEx`). `kad_loop_step` is one iteration: both calls of `max` are
  applied through its summary `kadMax_summary` (`minirust_call`, expanded to name each call's dead
  allocations); `kad_loop_exit` is the exit, up to the print and the end of `main`. They are
  separate theorems so that each proof term stays small enough to check.
* `kadane_run`: initialisation, the 79 steps to the loop header, then the loop rule; the program
  prints `best`. `kadane_total` combines it with `kadane_correct`.

The precondition is the program's: `i64` elements, a slice that fits in memory, and subarray sums
that fit in `i64` (`cur + a[i]` is checked addition: an overflow would panic).
-/

namespace MiniRust.Examples.Kadane
open MiniRust MiniRust.Examples

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- AV-0046's `spec_sum`: the sum of `seq[i..j)`. -/
def spec_sum (seq : List Int) (i j : Nat) : Int :=
  ((seq.drop i).take (j - i)).foldl (fun acc x => acc + x) 0

/-- One iteration of Kadane's loop on the element `x`: `(cur, best)`. -/
def kadStep (p : Int × Int) (x : Int) : Int × Int :=
  (max x (p.1 + x), max p.2 (max x (p.1 + x)))

/-- Kadane's loop over `l`, from `cur = best = x0`. -/
def kad (l : List Int) (x0 : Int) : Int × Int := l.foldl kadStep (x0, x0)

theorem foldl_add_init (l : List Int) (a : Int) :
    l.foldl (fun acc x => acc + x) a = a + l.foldl (fun acc x => acc + x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; rw [ih (a + x), ih (0 + x)]; omega

theorem spec_sum_self (xs : List Int) (i : Nat) : spec_sum xs i i = 0 := by
  simp [spec_sum]

/-- Extending the subarray by one element on the right. -/
theorem spec_sum_succ (xs : List Int) (i j : Nat) (hij : i ≤ j) (hj : j < xs.length) :
    spec_sum xs i (j + 1) = spec_sum xs i j + xs[j] := by
  unfold spec_sum
  rw [show j + 1 - i = (j - i) + 1 by omega, List.take_add_one, List.foldl_append]
  have h : (xs.drop i)[j - i]? = some xs[j] := by
    rw [List.getElem?_drop, show i + (j - i) = j by omega, List.getElem?_eq_getElem hj]
  rw [h]
  simp

/-- The state after the prefix `xs[0..k)`, `1 ≤ k ≤ xs.length`: `cur` is the best sum of a
subarray ending at `k`, `best` the best sum of a subarray within the prefix. -/
def KadInv (xs : List Int) (k : Nat) (p : Int × Int) : Prop :=
  (∀ i, i < k → spec_sum xs i k ≤ p.1) ∧ (∃ i, i < k ∧ spec_sum xs i k = p.1) ∧
  (∀ i j, i < j → j ≤ k → spec_sum xs i j ≤ p.2) ∧ (∃ i j, i < j ∧ j ≤ k ∧ spec_sum xs i j = p.2)

theorem KadInv.one (xs : List Int) (h : 0 < xs.length) : KadInv xs 1 (xs[0], xs[0]) := by
  have h1 : spec_sum xs 0 1 = xs[0] := by
    rw [spec_sum_succ xs 0 0 (Nat.le_refl 0) h, spec_sum_self]; omega
  refine ⟨fun i hi => ?_, ⟨0, by omega, h1⟩, fun i j hij hj => ?_, ⟨0, 1, by omega, by omega, h1⟩⟩
  · obtain rfl : i = 0 := by omega
    rw [h1]
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    rw [h1]

theorem KadInv.step (xs : List Int) (k : Nat) (hk : k < xs.length) (p : Int × Int)
    (h : KadInv xs k p) : KadInv xs (k + 1) (kadStep p xs[k]) := by
  obtain ⟨hc, ⟨ic, hic, hce⟩, hb, ⟨ib, jb, hijb, hjb, hbe⟩⟩ := h
  have hext : ∀ i, i ≤ k → spec_sum xs i (k + 1) = spec_sum xs i k + xs[k] :=
    fun i hi => spec_sum_succ xs i k hi hk
  -- the subarrays ending at `k + 1`: `xs[k]` alone, or one ending at `k` extended
  have hcur_ub : ∀ i, i < k + 1 → spec_sum xs i (k + 1) ≤ max xs[k] (p.1 + xs[k]) := by
    intro i hi
    rw [hext i (by omega)]
    by_cases hik : i = k
    · subst hik; rw [spec_sum_self]; omega
    · have := hc i (by omega); omega
  have hcur_ex : ∃ i, i < k + 1 ∧ spec_sum xs i (k + 1) = max xs[k] (p.1 + xs[k]) := by
    by_cases hm : xs[k] ≥ p.1 + xs[k]
    · refine ⟨k, by omega, ?_⟩
      rw [hext k (Nat.le_refl k), spec_sum_self]; omega
    · refine ⟨ic, by omega, ?_⟩
      rw [hext ic (by omega), hce]; omega
  refine ⟨hcur_ub, hcur_ex, fun i j hij hj => ?_, ?_⟩
  · show spec_sum xs i j ≤ max p.2 (max xs[k] (p.1 + xs[k]))
    by_cases hjk : j = k + 1
    · subst hjk; have := hcur_ub i hij; omega
    · have := hb i j hij (by omega); omega
  · show ∃ i j, i < j ∧ j ≤ k + 1 ∧ spec_sum xs i j = max p.2 (max xs[k] (p.1 + xs[k]))
    by_cases hm : p.2 ≥ max xs[k] (p.1 + xs[k])
    · exact ⟨ib, jb, hijb, by omega, by rw [hbe]; omega⟩
    · obtain ⟨i, hi, he⟩ := hcur_ex
      exact ⟨i, k + 1, hi, Nat.le_refl _, by rw [he]; omega⟩

/-- The loop's state after the prefix `xs[0..k)`. -/
theorem kad_take (xs : List Int) (h : 0 < xs.length) (d : Nat) (hk : d + 1 ≤ xs.length) :
    KadInv xs (d + 1) (kad ((xs.take (d + 1)).drop 1) xs[0]) := by
  induction d with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x r => simpa [kad, List.take_one] using KadInv.one (x :: r) h
  | succ d ih =>
    have ih := ih (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : d + 1 < xs.length),
      Option.toList_some, List.drop_append_of_le_length (by simp; omega), kad, List.foldl_append]
    exact KadInv.step xs (d + 1) (by omega) _ ih

/-- **Kadane is correct**: for a non-empty list, the result is the greatest sum of a non-empty
contiguous subarray, and some such subarray attains it. -/
theorem kadane_correct (xs : List Int) (h : 0 < xs.length) :
    (∀ i j, i < j → j ≤ xs.length → spec_sum xs i j ≤ (kad (xs.drop 1) xs[0]).2) ∧
    (∃ i j, i < j ∧ j ≤ xs.length ∧ spec_sum xs i j = (kad (xs.drop 1) xs[0]).2) := by
  have := kad_take xs h (xs.length - 1) (by omega)
  rw [show xs.length - 1 + 1 = xs.length by omega, List.take_length] at this
  exact ⟨this.2.2.1, this.2.2.2⟩


/-- The iterator's 16 bytes: `start` (the next index) and `end`, both `usize`. -/
def rangeArr (i n : Nat) : Array (AbstractByte BasicProvenance) :=
  #[.Init (UInt8.ofNat (i % 256)) none, .Init (UInt8.ofNat (i / 256 % 256)) none,
    .Init (UInt8.ofNat (i / 65536 % 256)) none, .Init (UInt8.ofNat (i / 16777216 % 256)) none,
    .Init (UInt8.ofNat (i / 4294967296 % 256)) none, .Init (UInt8.ofNat (i / 1099511627776 % 256)) none,
    .Init (UInt8.ofNat (i / 281474976710656 % 256)) none, .Init (UInt8.ofNat (i / 72057594037927936)) none,
    .Init (UInt8.ofNat (n % 256)) none, .Init (UInt8.ofNat (n / 256 % 256)) none,
    .Init (UInt8.ofNat (n / 65536 % 256)) none, .Init (UInt8.ofNat (n / 16777216 % 256)) none,
    .Init (UInt8.ofNat (n / 4294967296 % 256)) none, .Init (UInt8.ofNat (n / 1099511627776 % 256)) none,
    .Init (UInt8.ofNat (n / 281474976710656 % 256)) none, .Init (UInt8.ofNat (n / 72057594037927936)) none]

/-- Loop invariant of `max_subarray_sum` at its loop header (fn 1, block 5, statement 0), with the
iterator's `start` at `i` (`1 ≤ i ≤ n`): `cur` (local 4) and `best` (local 8) hold Kadane's state
after `xs[1..i)`; the temporaries (locals 22, 28, 29, 34, 35, 36) hold anything; `tail` collects
the dead allocations of the iterations' calls; `c` counts the oracle's choices. -/
def KadLoopInv (xs : List Int) (a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 a_27 a_29 a_31 a_34 a_36 a_38 a_40 a_46 a_47 a_49 a_51 a_53 a_55 a_57 a_59 a_61 a_63 a_65 a_67 a_69 a_71 a_75 a_77 a_80 a_81 a_85 a_88 a_89 a_92 a_102 a_104 a_112 a_114 a_122 a_124 a_126 a_128 a_133 a_134 a_143 : Int) (i : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (cb bb ib : Array (AbstractByte BasicProvenance))
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 q38 q39 q40 q41 : AbstractByte BasicProvenance) (tail : List Allocation) (c : Nat),
    1 ≤ i ∧ i ≤ xs.length ∧
    cb = i64Arr (kad ((xs.take i).drop 1) (xs[0]?.getD 0)).1 ∧
    bb = i64Arr (kad ((xs.take i).drop 1) (xs[0]?.getD 0)).2 ∧
    ib = rangeArr i xs.length ∧
    (∀ a ∈ tail, a.kind = AllocationKind.Stack) ∧ m =
    { prog := kadaneProg xs,
      mem :=
        {
          memory :=
            {
              allocations :=
                AllocList.ofArray (List.toArray (
                  [{
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_2.toNat % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 256 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 65536 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 72057594037927936))
                            (some { provenance := ({ id := 2 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_0, align := 8, kind := AllocationKind.Global, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init 117 none, AbstractByte.Init 110 none, AbstractByte.Init 115 none,
                          AbstractByte.Init 97 none, AbstractByte.Init 102 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 32 none, AbstractByte.Init 112 none, AbstractByte.Init 114 none,
                          AbstractByte.Init 101 none, AbstractByte.Init 99 none, AbstractByte.Init 111 none,
                          AbstractByte.Init 110 none, AbstractByte.Init 100 none, AbstractByte.Init 105 none,
                          AbstractByte.Init 116 none, AbstractByte.Init 105 none, AbstractByte.Init 111 none,
                          AbstractByte.Init 110 none, AbstractByte.Init 40 none, AbstractByte.Init 115 none,
                          AbstractByte.Init 41 none, AbstractByte.Init 32 none, AbstractByte.Init 118 none,
                          AbstractByte.Init 105 none, AbstractByte.Init 111 none, AbstractByte.Init 108 none,
                          AbstractByte.Init 97 none, AbstractByte.Init 116 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 100 none, AbstractByte.Init 58 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 117 none, AbstractByte.Init 115 none, AbstractByte.Init 105 none,
                          AbstractByte.Init 122 none, AbstractByte.Init 101 none, AbstractByte.Init 58 none,
                          AbstractByte.Init 58 none, AbstractByte.Init 117 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 99 none, AbstractByte.Init 104 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 99 none, AbstractByte.Init 107 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 100 none, AbstractByte.Init 95 none, AbstractByte.Init 97 none,
                          AbstractByte.Init 100 none, AbstractByte.Init 100 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 99 none, AbstractByte.Init 97 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 110 none, AbstractByte.Init 111 none, AbstractByte.Init 116 none,
                          AbstractByte.Init 32 none, AbstractByte.Init 111 none, AbstractByte.Init 118 none,
                          AbstractByte.Init 101 none, AbstractByte.Init 114 none, AbstractByte.Init 102 none,
                          AbstractByte.Init 108 none, AbstractByte.Init 111 none, AbstractByte.Init 119 none,
                          AbstractByte.Init 10 none, AbstractByte.Init 10 none, AbstractByte.Init 84 none,
                          AbstractByte.Init 104 none, AbstractByte.Init 105 none, AbstractByte.Init 115 none,
                          AbstractByte.Init 32 none, AbstractByte.Init 105 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 100 none, AbstractByte.Init 105 none, AbstractByte.Init 99 none,
                          AbstractByte.Init 97 none, AbstractByte.Init 116 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 115 none, AbstractByte.Init 32 none, AbstractByte.Init 97 none,
                          AbstractByte.Init 32 none, AbstractByte.Init 98 none, AbstractByte.Init 117 none,
                          AbstractByte.Init 103 none, AbstractByte.Init 32 none, AbstractByte.Init 105 none,
                          AbstractByte.Init 110 none, AbstractByte.Init 32 none, AbstractByte.Init 116 none,
                          AbstractByte.Init 104 none, AbstractByte.Init 101 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 112 none, AbstractByte.Init 114 none, AbstractByte.Init 111 none,
                          AbstractByte.Init 103 none, AbstractByte.Init 114 none, AbstractByte.Init 97 none,
                          AbstractByte.Init 109 none, AbstractByte.Init 46 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 84 none, AbstractByte.Init 104 none, AbstractByte.Init 105 none,
                          AbstractByte.Init 115 none, AbstractByte.Init 32 none, AbstractByte.Init 85 none,
                          AbstractByte.Init 110 none, AbstractByte.Init 100 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 102 none, AbstractByte.Init 105 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 101 none, AbstractByte.Init 100 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 66 none, AbstractByte.Init 101 none, AbstractByte.Init 104 none,
                          AbstractByte.Init 97 none, AbstractByte.Init 118 none, AbstractByte.Init 105 none,
                          AbstractByte.Init 111 none, AbstractByte.Init 114 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 99 none, AbstractByte.Init 104 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 99 none, AbstractByte.Init 107 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 105 none, AbstractByte.Init 115 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 111 none, AbstractByte.Init 112 none, AbstractByte.Init 116 none,
                          AbstractByte.Init 105 none, AbstractByte.Init 111 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 97 none, AbstractByte.Init 108 none, AbstractByte.Init 44 none,
                          AbstractByte.Init 32 none, AbstractByte.Init 97 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 100 none, AbstractByte.Init 32 none, AbstractByte.Init 99 none,
                          AbstractByte.Init 97 none, AbstractByte.Init 110 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 111 none, AbstractByte.Init 116 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 98 none, AbstractByte.Init 101 none, AbstractByte.Init 32 none,
                          AbstractByte.Init 114 none, AbstractByte.Init 101 none, AbstractByte.Init 108 none,
                          AbstractByte.Init 105 none, AbstractByte.Init 101 none, AbstractByte.Init 100 none,
                          AbstractByte.Init 32 none, AbstractByte.Init 111 none, AbstractByte.Init 110 none,
                          AbstractByte.Init 32 none, AbstractByte.Init 102 none, AbstractByte.Init 111 none,
                          AbstractByte.Init 114 none, AbstractByte.Init 32 none, AbstractByte.Init 115 none,
                          AbstractByte.Init 97 none, AbstractByte.Init 102 none, AbstractByte.Init 101 none,
                          AbstractByte.Init 116 none, AbstractByte.Init 121 none, AbstractByte.Init 46 none],
                      addr := a_1, align := 1, kind := AllocationKind.Global, live := true, extra := () },
                   {
                      data :=
                        (List.map
                            (fun x =>
                              match x with
                              | some x => AbstractByte.Init x none
                              | none => AbstractByte.Uninit)
                            (List.map some (List.flatMap i64LE xs))).toArray,
                      addr := a_2, align := 8, kind := AllocationKind.Global, live := true, extra := () },
                   { data := #[], addr := a_3, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_4, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_5, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_6, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_7, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_8, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_9, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_10, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_11, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_12, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_13, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_14, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_15, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_16, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_17, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_18, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_19, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_20, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_21, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_22, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_23, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_24, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_25, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_26, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
                   { data := #[], addr := a_27, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                   { data := #[], addr := a_29, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_2.toNat % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 256 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 65536 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 72057594037927936))
                            (some { provenance := ({ id := 2 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_31, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   { data := #[], addr := a_34, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_36, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_38, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_0.toNat % 256))
                            (some { provenance := ({ id := 0 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_0.toNat / 256 % 256))
                            (some { provenance := ({ id := 0 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_0.toNat / 65536 % 256))
                            (some { provenance := ({ id := 0 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_0.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 0 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_0.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 0 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_0.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 0 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_0.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 0 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_0.toNat / 72057594037927936))
                            (some { provenance := ({ id := 0 }, ()), position := 7 })],
                      addr := a_40, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_46, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_2.toNat % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 256 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 65536 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 72057594037927936))
                            (some { provenance := ({ id := 2 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_47, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_49, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   { data := #[AbstractByte.Init 1 none], addr := a_51, align := 1, kind := AllocationKind.Stack,
                      live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_53, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   { data := #[AbstractByte.Init 1 none], addr := a_55, align := 1, kind := AllocationKind.Stack,
                      live := true, extra := () },
                   { data := #[], addr := a_57, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data := #[q0, q1, q2, q3, q4, q5, q6, q7],
                      addr := a_59, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   { data := #[], addr := a_61, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data := #[q8, q9, q10, q11, q12, q13, q14, q15],
                      addr := a_63, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   { data := #[q16], addr := a_65, align := 1, kind := AllocationKind.Stack,
                      live := true, extra := () },
                   {
                      data := #[q17, q18, q19, q20, q21, q22, q23, q24],
                      addr := a_67, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   { data := #[q25], addr := a_69, align := 1, kind := AllocationKind.Stack,
                      live := true, extra := () },
                   {
                      data := #[q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41],
                      addr := a_71, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_75, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_77, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_80, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_2.toNat % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 256 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 65536 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 72057594037927936))
                            (some { provenance := ({ id := 2 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_81, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_85, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_88, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_2.toNat % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 256 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 65536 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 72057594037927936))
                            (some { provenance := ({ id := 2 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_89, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_2.toNat % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 256 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 65536 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 2 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_2.toNat / 72057594037927936))
                            (some { provenance := ({ id := 2 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_92, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data := cb,
                      addr := a_102, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none],
                      addr := a_104, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data := bb,
                      addr := a_112, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none],
                      addr := a_114, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   { data := #[], addr := a_122, align := 1, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init 1 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_124, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                   {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_126, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_128, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init 1 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_133, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data :=
                        #[AbstractByte.Init 1 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init 0 none, AbstractByte.Init 0 none,
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_134, align := 8, kind := AllocationKind.Stack, live := false, extra := () },
                   {
                      data := ib,
                      addr := a_143, align := 8, kind := AllocationKind.Stack, live := true, extra := () }] ++ tail)) },
          accesses := [] },
      intptrcast := { exposed := [] },
      threads :=
        [{
            stack :=
              [{ func := kadane0.fn_1,
                  locals :=
                    [({ id := 0 }, { addr := a_46, provenance := some ({ id := 34 }, ()) }),
                      ({ id := 1 }, { addr := a_47, provenance := some ({ id := 35 }, ()) }),
                      ({ id := 6 }, { addr := a_49, provenance := some ({ id := 36 }, ()) }),
                      ({ id := 7 }, { addr := a_51, provenance := some ({ id := 37 }, ()) }),
                      ({ id := 10 }, { addr := a_53, provenance := some ({ id := 38 }, ()) }),
                      ({ id := 11 }, { addr := a_55, provenance := some ({ id := 39 }, ()) }),
                      ({ id := 17 }, { addr := a_57, provenance := some ({ id := 40 }, ()) }),
                      ({ id := 22 }, { addr := a_59, provenance := some ({ id := 41 }, ()) }),
                      ({ id := 23 }, { addr := a_61, provenance := some ({ id := 42 }, ()) }),
                      ({ id := 28 }, { addr := a_63, provenance := some ({ id := 43 }, ()) }),
                      ({ id := 29 }, { addr := a_65, provenance := some ({ id := 44 }, ()) }),
                      ({ id := 34 }, { addr := a_67, provenance := some ({ id := 45 }, ()) }),
                      ({ id := 35 }, { addr := a_69, provenance := some ({ id := 46 }, ()) }),
                      ({ id := 36 }, { addr := a_71, provenance := some ({ id := 47 }, ()) }),
                      ({ id := 2 }, { addr := a_75, provenance := some ({ id := 48 }, ()) }),
                      ({ id := 4 }, { addr := a_102, provenance := some ({ id := 56 }, ()) }),
                      ({ id := 8 }, { addr := a_112, provenance := some ({ id := 58 }, ()) }),
                      ({ id := 12 }, { addr := a_122, provenance := some ({ id := 60 }, ()) }),
                      ({ id := 13 }, { addr := a_124, provenance := some ({ id := 61 }, ()) }),
                      ({ id := 16 }, { addr := a_143, provenance := some ({ id := 66 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 4 })
                      { addr := a_36, provenance := some ({ id := 31 }, ()) },
                  next_block := { id := 5 }, next_stmt := 0, extra := () },
                { func := kadane0.fn_0,
                  locals :=
                    [({ id := 0 }, { addr := a_29, provenance := some ({ id := 28 }, ()) }),
                      ({ id := 5 }, { addr := a_31, provenance := some ({ id := 29 }, ()) }),
                      ({ id := 1 }, { addr := a_34, provenance := some ({ id := 30 }, ()) }),
                      ({ id := 2 }, { addr := a_36, provenance := some ({ id := 31 }, ()) }),
                      ({ id := 3 }, { addr := a_38, provenance := some ({ id := 32 }, ()) }),
                      ({ id := 4 }, { addr := a_40, provenance := some ({ id := 33 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 2 }) { addr := 1, provenance := none },
                  next_block := { id := 0 }, next_stmt := 8, extra := () },
                { func := kadane0.fn_23,
                  locals := [({ id := 0 }, { addr := a_27, provenance := some ({ id := 27 }, ()) })],
                  stack_pop_action := StackPopAction.BottomOfStack, next_block := { id := 0 }, next_stmt := 0,
                  extra := () }],
            state := ThreadState.Enabled, unwind_payloads := [] }],
      active_thread := 0, synchronized_threads := [], locks := [],
      global_ptrs :=
        [({ id := 0 }, { addr := a_0, provenance := some ({ id := 0 }, ()) }),
          ({ id := 2 }, { addr := a_1, provenance := some ({ id := 1 }, ()) }),
          ({ id := 1 }, { addr := a_2, provenance := some ({ id := 2 }, ()) })],
      fn_ptrs :=
        [({ id := 18 }, { addr := a_3, provenance := some ({ id := 3 }, ()) }),
          ({ id := 10 }, { addr := a_4, provenance := some ({ id := 4 }, ()) }),
          ({ id := 12 }, { addr := a_5, provenance := some ({ id := 5 }, ()) }),
          ({ id := 14 }, { addr := a_6, provenance := some ({ id := 6 }, ()) }),
          ({ id := 22 }, { addr := a_7, provenance := some ({ id := 7 }, ()) }),
          ({ id := 23 }, { addr := a_8, provenance := some ({ id := 8 }, ()) }),
          ({ id := 15 }, { addr := a_9, provenance := some ({ id := 9 }, ()) }),
          ({ id := 0 }, { addr := a_10, provenance := some ({ id := 10 }, ()) }),
          ({ id := 17 }, { addr := a_11, provenance := some ({ id := 11 }, ()) }),
          ({ id := 4 }, { addr := a_12, provenance := some ({ id := 12 }, ()) }),
          ({ id := 3 }, { addr := a_13, provenance := some ({ id := 13 }, ()) }),
          ({ id := 2 }, { addr := a_14, provenance := some ({ id := 14 }, ()) }),
          ({ id := 11 }, { addr := a_15, provenance := some ({ id := 15 }, ()) }),
          ({ id := 16 }, { addr := a_16, provenance := some ({ id := 16 }, ()) }),
          ({ id := 5 }, { addr := a_17, provenance := some ({ id := 17 }, ()) }),
          ({ id := 8 }, { addr := a_18, provenance := some ({ id := 18 }, ()) }),
          ({ id := 21 }, { addr := a_19, provenance := some ({ id := 19 }, ()) }),
          ({ id := 20 }, { addr := a_20, provenance := some ({ id := 20 }, ()) }),
          ({ id := 1 }, { addr := a_21, provenance := some ({ id := 21 }, ()) }),
          ({ id := 19 }, { addr := a_22, provenance := some ({ id := 22 }, ()) }),
          ({ id := 6 }, { addr := a_23, provenance := some ({ id := 23 }, ()) }),
          ({ id := 13 }, { addr := a_24, provenance := some ({ id := 24 }, ()) }),
          ({ id := 7 }, { addr := a_25, provenance := some ({ id := 25 }, ()) }),
          ({ id := 9 }, { addr := a_26, provenance := some ({ id := 26 }, ()) })],
      vtable_ptrs := [], stdout := "", stderr := "", choices := c }

open Lean Meta Elab Tactic in
/-- Fails once `max_subarray_sum` (fn 1) is back at the loop header (block 5, statement 0), where
`KadLoopInv` describes the machine: `repeat (kad_not_at_header; minirust_step)`. -/
elab (name := kadNotAtHeader) "kad_not_at_header" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  let some f := t.find? (fun e => e.isAppOf ``MiniRust.StackFrame.mk &&
      e.getAppArgs.any (fun a => a.constName?.map (·.toString.endsWith "kadane0.fn_1") == some true))
    | return
  let args := f.getAppArgs
  let some i := args.findIdx? (fun a => a.constName?.map (·.toString.endsWith "kadane0.fn_1") == some true)
    | return
  let nb := args[i + 3]!
  let ns := args[i + 4]!
  let some b ← (evalNat (nb.getArg! 0)).run | return
  let some st ← (evalNat ns).run | return
  if b == 5 && st == 0 then throwError "at the loop header"

open Lean Meta Elab Tactic in
/-- Fails once the goal is small (the program has stopped: only the postcondition is left). -/
elab (name := kadStillRunning) "kad_still_running" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if MiniRust.Tactic.dagSize t < 200 then throwError "stopped"

/-- Fails once the frame of `max` (fn 2) is in the goal: `repeat (kad_not_in_max; minirust_step)`
steps up to the call of `max`. A tactic, not `run_tac`: `run_tac` compiles its code at every use. -/
elab (name := kadNotInMax) "kad_not_in_max" : tactic => do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  if t.foldConsts false (fun c b => b || c.toString.endsWith "kadane0.fn_2") then
    throwError "in max"

-- The three guards above never change the goal: they only stop a `repeat`.
local allow_unused_tactic kadNotAtHeader kadStillRunning kadNotInMax

/-- The loop exit (`i = xs.length`, `Range::next` returns `None`): from the loop header, the run
ends, printing `best`. The hypotheses are the facts of the context at the loop header
(`kadane_run`) that the proof uses. -/
theorem kad_loop_exit (xs : List ℤ)
    (hxs : 8 * List.length xs < 9223372036854775808)
    (hsum :
    ∀ (i j : ℕ),
      i < j → j ≤ List.length xs → -9223372036854775808 ≤ spec_sum xs i j ∧ spec_sum xs i j < 9223372036854775808)
    (hf : Program.functions (kadaneProg xs) = Program.functions kadane0)
    (hlen0 : 0 < List.length xs)
    (x0 : ℤ)
    (hx0v : xs[0] = x0)
    (o : Oracle)
    (a_0 : ℤ)
    (a_1 : ℤ)
    (a_2 : ℤ)
    (a_3 : ℤ)
    (a_4 : ℤ)
    (a_5 : ℤ)
    (a_6 : ℤ)
    (a_7 : ℤ)
    (a_8 : ℤ)
    (a_9 : ℤ)
    (a_10 : ℤ)
    (a_11 : ℤ)
    (a_12 : ℤ)
    (a_13 : ℤ)
    (a_14 : ℤ)
    (a_15 : ℤ)
    (a_16 : ℤ)
    (a_17 : ℤ)
    (a_18 : ℤ)
    (a_19 : ℤ)
    (a_20 : ℤ)
    (a_21 : ℤ)
    (a_22 : ℤ)
    (a_23 : ℤ)
    (a_24 : ℤ)
    (a_25 : ℤ)
    (a_26 : ℤ)
    (a_27 : ℤ)
    (a_29 : ℤ)
    (a_31 : ℤ)
    (a_34 : ℤ)
    (a_36 : ℤ)
    (a_262 : a_36 % 8 = 0)
    (a_38 : ℤ)
    (a_40 : ℤ)
    (a_46 : ℤ)
    (a_286 : a_46 % 8 = 0)
    (a_47 : ℤ)
    (a_49 : ℤ)
    (a_51 : ℤ)
    (a_53 : ℤ)
    (a_55 : ℤ)
    (a_57 : ℤ)
    (a_59 : ℤ)
    (a_61 : ℤ)
    (a_63 : ℤ)
    (a_65 : ℤ)
    (a_67 : ℤ)
    (a_69 : ℤ)
    (a_71 : ℤ)
    (a_75 : ℤ)
    (a_77 : ℤ)
    (a_80 : ℤ)
    (a_81 : ℤ)
    (a_85 : ℤ)
    (a_88 : ℤ)
    (a_89 : ℤ)
    (a_92 : ℤ)
    (a_102 : ℤ)
    (a_104 : ℤ)
    (a_112 : ℤ)
    (a_114 : ℤ)
    (a_122 : ℤ)
    (a_124 : ℤ)
    (a_126 : ℤ)
    (a_128 : ℤ)
    (a_133 : ℤ)
    (a_134 : ℤ)
    (a_143 : ℤ)
    (a_530 : 1 ≤ a_143)
    (a_531 : a_143 < 18446744073709551616)
    (a_532 : a_143 % 8 = 0)
    (a_536 : a_143 + 16 < 18446744073709551616)
    (i : ℕ)
    (m : Machine BasicMemory)
    (hm :
    KadLoopInv xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21
      a_22 a_23 a_24 a_25 a_26 a_27 a_29 a_31 a_34 a_36 a_38 a_40 a_46 a_47 a_49 a_51 a_53 a_55 a_57 a_59 a_61 a_63 a_65
      a_67 a_69 a_71 a_75 a_77 a_80 a_81 a_85 a_88 a_89 a_92 a_102 a_104 a_112 a_114 a_122 a_124 a_126 a_128 a_133 a_134
      a_143 i m)
    (hil : ¬ i < List.length xs) :
  Reaches o
    (fun (m' : Machine BasicMemory) =>
      ∃ (y : ℕ),
        KadLoopInv xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20
            a_21 a_22 a_23 a_24 a_25 a_26 a_27 a_29 a_31 a_34 a_36 a_38 a_40 a_46 a_47 a_49 a_51 a_53 a_55 a_57 a_59
            a_61 a_63 a_65 a_67 a_69 a_71 a_75 a_77 a_80 a_81 a_85 a_88 a_89 a_92 a_102 a_104 a_112 a_114 a_122 a_124
            a_126 a_128 a_133 a_134 a_143 y m' ∧
          List.length xs - y < List.length xs - i)
    (fun (r : Outcome) (x : Machine BasicMemory) => r = Outcome.term TerminationInfo.MachineStop ∧
      x.stdout = s!"{(kad (xs.drop 1) (xs[0]?.getD 0)).2}\n") m := by
  have hlm : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).length = l.length :=
    fun f l => List.length_map f
  have hl8 := i64LE_length
  have hst : ∀ (L : List (AbstractByte BasicProvenance)) (x : AbstractByte BasicProvenance) (n m : Nat),
      L.length = n → m = n → List.foldl (fun d i => d.setIfInBounds i (L[i]?.getD default))
        (Array.replicate n x) (List.range m) = L.toArray :=
    fun L x n m h1 h2 => h2 ▸ foldl_setIfInBounds_range L x n h1
  have hi64 : ∀ x, i64LE x = [UInt8.ofNat ((x % 18446744073709551616).toNat % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 256 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 65536 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 16777216 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 4294967296 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 1099511627776 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 281474976710656 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 72057594037927936)] := fun _ => rfl
  obtain ⟨cb, bb, ib, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, tail, c, hi1, hin, rfl, rfl, rfl, htail, rfl⟩ := hm
  have hx0' : xs[0]?.getD 0 = x0 := by rw [List.getElem?_eq_getElem hlen0, Option.getD_some, hx0v]
  rw [hx0']
  refine Reaches.step ?_
  -- loop exit: `i = xs.length`, `Range::next` returns `None`
  obtain rfl : i = xs.length := by omega
  have hK : KadInv xs xs.length (kad ((xs.take xs.length).drop 1) x0) := by
    have := kad_take xs hlen0 (xs.length - 1) (by omega)
    rwa [show xs.length - 1 + 1 = xs.length by omega, hx0v] at this
  rw [List.take_length] at hK ⊢
  generalize hp : kad (xs.drop 1) x0 = p at *
  obtain ⟨cur, best⟩ := p
  obtain ⟨_, ⟨ic, hic, hce⟩, _, ⟨ib0, jb0, hijb, hjb, hbe⟩⟩ := hK
  have hcur := hsum ic xs.length hic (by omega)
  have hbest := hsum ib0 jb0 hijb (by omega)
  rw [hce] at hcur; rw [hbe] at hbest
  have hnoheap : ∀ a ∈ tail, a.live = true → ¬a.kind = AllocationKind.Heap := by
    intro a ha _; rw [htail a ha]; decide
  simp only [i64Arr, i64LE, rangeArr, List.map_cons, List.map_nil]
  minirust_exec
  minirust_branches
  repeat (kad_still_running; minirust_step)

-- The unused-tactic linter misjudges the `<;> first | rfl | …` below, which runs on several goals:
-- it reports `try simp; done` as having no goals left, but the `RetSlot` goals need it.
set_option linter.unusedTactic false in
/-- One step of the loop rule from the header: an iteration (`i < xs.length`: both calls of `max`
through `kadMax_summary`) reaches the header again with `KadLoopInv … (i + 1)`; at
`i = xs.length` the run ends (`kad_loop_exit`). -/
theorem kad_loop_step (xs : List ℤ)
    (hxs : 8 * List.length xs < 9223372036854775808)
    (hb : ∀ (x : ℤ), x ∈ xs → -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hsum :
    ∀ (i j : ℕ),
      i < j → j ≤ List.length xs → -9223372036854775808 ≤ spec_sum xs i j ∧ spec_sum xs i j < 9223372036854775808)
    (hf : Program.functions (kadaneProg xs) = Program.functions kadane0)
    (hfl : List.length (List.flatMap i64LE xs) = 8 * List.length xs)
    (hlen0 : 0 < List.length xs)
    (x0 : ℤ)
    (hx0v : xs[0] = x0)
    (o : Oracle)
    (a_0 : ℤ)
    (a_1 : ℤ)
    (a_2 : ℤ)
    (a_52 : 1 ≤ a_2)
    (a_54 : a_2 < 18446744073709551616)
    (a_56 : a_2 % 8 = 0)
    (a_62 : 0 ≤ a_2 + ↑(List.length (List.flatMap i64LE xs)))
    (a_64 : a_2 + ↑(List.length (List.flatMap i64LE xs)) < 18446744073709551616)
    (a_3 : ℤ)
    (a_4 : ℤ)
    (a_5 : ℤ)
    (a_6 : ℤ)
    (a_7 : ℤ)
    (a_8 : ℤ)
    (a_9 : ℤ)
    (a_10 : ℤ)
    (a_11 : ℤ)
    (a_12 : ℤ)
    (a_13 : ℤ)
    (a_14 : ℤ)
    (a_15 : ℤ)
    (a_16 : ℤ)
    (a_17 : ℤ)
    (a_18 : ℤ)
    (a_19 : ℤ)
    (a_20 : ℤ)
    (a_21 : ℤ)
    (a_22 : ℤ)
    (a_23 : ℤ)
    (a_24 : ℤ)
    (a_25 : ℤ)
    (a_26 : ℤ)
    (a_27 : ℤ)
    (a_29 : ℤ)
    (a_31 : ℤ)
    (a_34 : ℤ)
    (a_36 : ℤ)
    (a_262 : a_36 % 8 = 0)
    (a_38 : ℤ)
    (a_40 : ℤ)
    (a_46 : ℤ)
    (a_286 : a_46 % 8 = 0)
    (a_47 : ℤ)
    (a_49 : ℤ)
    (a_51 : ℤ)
    (a_53 : ℤ)
    (a_55 : ℤ)
    (a_57 : ℤ)
    (a_59 : ℤ)
    (a_61 : ℤ)
    (a_63 : ℤ)
    (a_65 : ℤ)
    (a_67 : ℤ)
    (a_69 : ℤ)
    (a_71 : ℤ)
    (a_377 : 1 ≤ a_71)
    (a_378 : a_71 < 18446744073709551616)
    (a_379 : a_71 % 8 = 0)
    (a_383 : a_71 + 16 < 18446744073709551616)
    (a_75 : ℤ)
    (a_77 : ℤ)
    (a_80 : ℤ)
    (a_81 : ℤ)
    (a_85 : ℤ)
    (a_88 : ℤ)
    (a_89 : ℤ)
    (a_92 : ℤ)
    (a_102 : ℤ)
    (a_104 : ℤ)
    (a_112 : ℤ)
    (a_114 : ℤ)
    (a_122 : ℤ)
    (a_124 : ℤ)
    (a_126 : ℤ)
    (a_128 : ℤ)
    (a_133 : ℤ)
    (a_134 : ℤ)
    (a_143 : ℤ)
    (a_530 : 1 ≤ a_143)
    (a_531 : a_143 < 18446744073709551616)
    (a_532 : a_143 % 8 = 0)
    (a_536 : a_143 + 16 < 18446744073709551616)
    (i : ℕ)
    (m : Machine BasicMemory)
    (hm :
    KadLoopInv xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21
      a_22 a_23 a_24 a_25 a_26 a_27 a_29 a_31 a_34 a_36 a_38 a_40 a_46 a_47 a_49 a_51 a_53 a_55 a_57 a_59 a_61 a_63 a_65
      a_67 a_69 a_71 a_75 a_77 a_80 a_81 a_85 a_88 a_89 a_92 a_102 a_104 a_112 a_114 a_122 a_124 a_126 a_128 a_133 a_134
      a_143 i m) :
  Reaches o
    (fun (m' : Machine BasicMemory) =>
      ∃ (y : ℕ),
        KadLoopInv xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20
            a_21 a_22 a_23 a_24 a_25 a_26 a_27 a_29 a_31 a_34 a_36 a_38 a_40 a_46 a_47 a_49 a_51 a_53 a_55 a_57 a_59
            a_61 a_63 a_65 a_67 a_69 a_71 a_75 a_77 a_80 a_81 a_85 a_88 a_89 a_92 a_102 a_104 a_112 a_114 a_122 a_124
            a_126 a_128 a_133 a_134 a_143 y m' ∧
          List.length xs - y < List.length xs - i)
    (fun (r : Outcome) (x : Machine BasicMemory) => r = Outcome.term TerminationInfo.MachineStop ∧
      x.stdout = s!"{(kad (xs.drop 1) (xs[0]?.getD 0)).2}\n") m := by
  by_cases hil0 : i < xs.length
  swap
  · exact kad_loop_exit xs hxs hsum hf hlen0 x0 hx0v o a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 a_27 a_29 a_31 a_34 a_36 a_262 a_38 a_40 a_46 a_286 a_47 a_49 a_51 a_53 a_55 a_57 a_59 a_61 a_63 a_65 a_67 a_69 a_71 a_75 a_77 a_80 a_81 a_85 a_88 a_89 a_92 a_102 a_104 a_112 a_114 a_122 a_124 a_126 a_128 a_133 a_134 a_143 a_530 a_531 a_532 a_536 i m hm hil0
  have hlm : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).length = l.length :=
    fun f l => List.length_map f
  have hl8 := i64LE_length
  have hst : ∀ (L : List (AbstractByte BasicProvenance)) (x : AbstractByte BasicProvenance) (n m : Nat),
      L.length = n → m = n → List.foldl (fun d i => d.setIfInBounds i (L[i]?.getD default))
        (Array.replicate n x) (List.range m) = L.toArray :=
    fun L x n m h1 h2 => h2 ▸ foldl_setIfInBounds_range L x n h1
  have hi64 : ∀ x, i64LE x = [UInt8.ofNat ((x % 18446744073709551616).toNat % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 256 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 65536 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 16777216 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 4294967296 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 1099511627776 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 281474976710656 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 72057594037927936)] := fun _ => rfl
  obtain ⟨cb, bb, ib, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, tail, c, hi1, hin, rfl, rfl, rfl, htail, rfl⟩ := hm
  have hx0' : xs[0]?.getD 0 = x0 := by rw [List.getElem?_eq_getElem hlen0, Option.getD_some, hx0v]
  rw [hx0']
  refine Reaches.step ?_
  by_cases hil : i < xs.length
  · -- one iteration: `i` is the index `Range::next` returns
    have hK : KadInv xs i (kad ((xs.take i).drop 1) x0) := by
      have := kad_take xs hlen0 (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega, hx0v] at this
    have hnext : kad ((xs.take (i + 1)).drop 1) x0 = kadStep (kad ((xs.take i).drop 1) x0) xs[i] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some,
        List.drop_append_of_le_length (by simp; omega), kad, List.foldl_append]
      rfl
    have hxi := hb _ (List.getElem_mem hil)
    have hext := flatMap_i64LE_load (β := AbstractByte BasicProvenance) xs i hil
    generalize hp : kad ((xs.take i).drop 1) x0 = p at *
    obtain ⟨cur, best⟩ := p
    obtain ⟨_, ⟨ic, hic, hce⟩, _, ⟨ib0, jb0, hijb, hjb, hbe⟩⟩ := hK
    have hcur := hsum ic i hic (by omega)
    have hbest := hsum ib0 jb0 hijb (by omega)
    have hsucc := spec_sum_succ xs ic i (by omega) hil
    have hadd := hsum ic (i + 1) (by omega) (by omega)
    rw [hce] at hcur hsucc; rw [hbe] at hbest; rw [hsucc] at hadd
    generalize hxv : xs[i] = x at *
    simp only [i64Arr, i64LE, rangeArr, List.map_cons, List.map_nil]
    minirust_exec
    minirust_branches
    iterate 16 minirust_step
    iterate 16 minirust_step
    iterate 16 minirust_step
    iterate 16 minirust_step
    iterate 16 minirust_step
    iterate 16 minirust_step
    iterate 15 minirust_step
    minirust_step
    --PROBE
    repeat (kad_not_in_max; minirust_step)
    minirust_split_allocs 3
    apply Reaches.call
    case summary =>
      apply kadMax_summary o xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 x (cur + x)
        (by simp only [I64_iff]; omega) (by simp only [I64_iff]; omega) <;> first
        | rfl
        | (simp only [RetSlot, List.length_append, List.length_cons, List.length_nil]; try simp; done)
        | assumption
    intro _ hexit
    unfold CallExit at hexit
    obtain ⟨junk1, _, _, hjunk1, hm1⟩ := hexit
    subst hm1
    have hnoheap1 := CallExit.junk_noHeap hjunk1
    simp only [soloMachine, kadFnPtrs, kadGlobalPtrs, i64Arr, i64LE, List.map_cons, List.map_nil]
    -- bounds of the returned `max` (an atom for the `omega` simprocs): the load of the result
    -- decodes it back to `max x (cur + x)`
    have hmx0 : -9223372036854775808 ≤ max x (cur + x) := by
      omega
    have hmx1 : max x (cur + x) < 9223372036854775808 := by
      omega
    repeat (kad_not_in_max; minirust_step)
    minirust_split_allocs 3
    apply Reaches.call
    case summary =>
      apply kadMax_summary o xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 best (max x (cur + x))
        (by simp only [I64_iff]; omega) (by simp only [I64_iff]; omega) <;> first
        | rfl
        | (simp only [RetSlot, List.length_append, List.length_cons, List.length_nil]; try simp; done)
        | assumption
    intro _ hexit
    unfold CallExit at hexit
    obtain ⟨junk2, _, _, hjunk2, hm2⟩ := hexit
    subst hm2
    have hnoheap2 := CallExit.junk_noHeap hjunk2
    simp only [soloMachine, kadFnPtrs, kadGlobalPtrs, i64Arr, i64LE, List.map_cons, List.map_nil]
    have hmb0 : -9223372036854775808 ≤ max best (max x (cur + x)) := by
      omega
    have hmb1 : max best (max x (cur + x)) < 9223372036854775808 := by
      omega
    repeat (kad_not_at_header; minirust_step)
    refine Reaches.here ⟨i + 1, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, by omega⟩
    · omega
    · omega
    · rw [hx0', hnext]; rfl
    · rw [hx0', hnext]; rfl
    · rfl
    · intro a ha
      simp only [List.append_eq, List.mem_append, List.mem_cons] at ha
      repeat' (obtain ha | ha := (ha : _ ∨ _))
      all_goals first | (subst ha; rfl) | exact htail _ ha | exact (hjunk1 _ ha).2 | exact (hjunk2 _ ha).2
  · exact absurd hil0 hil

/-- Every run of `kadane.rs` on `xs` ends and prints Kadane's `best` over `xs` (`kad`). -/
theorem kadane_run (xs : List Int) (hxs : 8 * xs.length < 9223372036854775808) (hne : xs ≠ [])
    (hb : ∀ x ∈ xs, -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hsum : ∀ i j, i < j → j ≤ xs.length →
      -9223372036854775808 ≤ spec_sum xs i j ∧ spec_sum xs i j < 9223372036854775808) :
    TotallyCorrect BasicMemory () (kadaneProg xs) (fun r m => r = .term .MachineStop ∧
      m.stdout = s!"{(kad (xs.drop 1) (xs[0]?.getD 0)).2}\n") := by
  have hwf : (kadaneProg xs).check_wf = .ok () := by rfl
  have hg : (kadaneProg xs).globals = kadaneGlobals xs := rfl
  simp only [kadaneGlobals, List.map_cons, List.map_nil] at hg
  have hf : (kadaneProg xs).functions = kadane0.functions := rfl
  have hs : (kadaneProg xs).start = kadane0.start := rfl
  have hv : (kadaneProg xs).vtables = kadane0.vtables := rfl
  have ht : (kadaneProg xs).traits = kadane0.traits := rfl
  have hlm : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).length = l.length :=
    fun f l => List.length_map f
  have hl8 := i64LE_length
  have hfl := flatMap_i64LE_length xs
  have hflI : ((xs.flatMap i64LE).length : Int) = 8 * (xs.length : Int) := by rw [hfl]; push_cast; ring
  have hst : ∀ (L : List (AbstractByte BasicProvenance)) (x : AbstractByte BasicProvenance) (n m : Nat),
      L.length = n → m = n → List.foldl (fun d i => d.setIfInBounds i (L[i]?.getD default))
        (Array.replicate n x) (List.range m) = L.toArray :=
    fun L x n m h1 h2 => h2 ▸ foldl_setIfInBounds_range L x n h1
  have hflne : (xs.flatMap i64LE = []) = False := propext ⟨fun h => hne ((flatMap_i64LE_eq_nil xs).mp h), False.elim⟩
  have hi64 : ∀ x, i64LE x = [UInt8.ofNat ((x % 18446744073709551616).toNat % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 256 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 65536 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 16777216 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 4294967296 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 1099511627776 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 281474976710656 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 72057594037927936)] := fun _ => rfl
  have hlen0 : 0 < xs.length := List.length_pos_iff.mpr hne
  have hext0 := flatMap_i64LE_load (β := AbstractByte BasicProvenance) xs 0 hlen0
  have hext0' : ∀ f : Option UInt8 → AbstractByte BasicProvenance,
      List.take 8 (List.map f (List.map some (xs.flatMap i64LE))) = List.map f (List.map some (i64LE xs[0])) := by
    intro f; rw [← hext0 f]; simp
  have hx0 := hb _ (List.getElem_mem hlen0)
  generalize hx0v : xs[0] = x0 at *
  refine TotallyCorrect.of_init fun o => ?_
  minirust_init_total
  iterate 79 minirust_step
  refine Ends.cycleEx (KadLoopInv xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 a_27 a_29 a_31 a_34 a_36 a_38 a_40 a_46 a_47 a_49 a_51 a_53 a_55 a_57 a_59 a_61 a_63 a_65 a_67 a_69 a_71 a_75 a_77 a_80 a_81 a_85 a_88 a_89 a_92 a_102 a_104 a_112 a_114 a_122 a_124 a_126 a_128 a_133 a_134 a_143)
    (fun i => xs.length - i) ?_ 1 _ ?_
  · intro i m hm
    have hx0' : xs[0]?.getD 0 = x0 := by rw [List.getElem?_eq_getElem hlen0, Option.getD_some, hx0v]
    rw [← hx0']
    apply kad_loop_step <;> assumption
  · -- loop entry: `i = 1`
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, [], _, by omega, by omega, ?_, ?_, ?_, by simp, rfl⟩
    · have hk : kad ((xs.take 1).drop 1) (xs[0]?.getD 0) = (x0, x0) := by
        rw [List.getElem?_eq_getElem hlen0, Option.getD_some, hx0v]
        cases xs with
        | nil => simp at hlen0
        | cons y r => simp [kad]
      rw [hk]; rfl
    · have hk : kad ((xs.take 1).drop 1) (xs[0]?.getD 0) = (x0, x0) := by
        rw [List.getElem?_eq_getElem hlen0, Option.getD_some, hx0v]
        cases xs with
        | nil => simp at hlen0
        | cons y r => simp [kad]
      rw [hk]; rfl
    · rfl

/-- **AV-0046 (`maximum_subarray_sum`, Kadane) is totally correct**: for every non-empty list
`xs` of `i64` values whose subarray sums fit in `i64` (so that `cur + a[i]` does not overflow) and
whose slice fits in memory, every run of `kadane.rs` with `INPUT = xs` ends and prints a value
`res` that satisfies AV-0046's postcondition: no non-empty contiguous subarray has a larger sum,
and one has exactly `res`. -/
theorem kadane_total (xs : List Int) (hxs : 8 * xs.length < 9223372036854775808) (hne : xs ≠ [])
    (hb : ∀ x ∈ xs, -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hsum : ∀ i j, i < j → j ≤ xs.length →
      -9223372036854775808 ≤ spec_sum xs i j ∧ spec_sum xs i j < 9223372036854775808) :
    TotallyCorrect BasicMemory () (kadaneProg xs) (fun r m => r = .term .MachineStop ∧
      ∃ res : Int, m.stdout = s!"{res}\n" ∧
        (∀ i j, i < j → j ≤ xs.length → spec_sum xs i j ≤ res) ∧
        (∃ i j, i < j ∧ j ≤ xs.length ∧ spec_sum xs i j = res)) := by
  have h0 : 0 < xs.length := List.length_pos_iff.mpr hne
  have hc := kadane_correct xs h0
  have hx : xs[0]?.getD 0 = xs[0] := by rw [List.getElem?_eq_getElem h0, Option.getD_some]
  rw [← hx] at hc
  exact TotallyCorrect.weaken (kadane_run xs hxs hne hb hsum) fun r m ⟨hr, hm⟩ => ⟨hr, _, hm, hc⟩

end MiniRust.Examples.Kadane
