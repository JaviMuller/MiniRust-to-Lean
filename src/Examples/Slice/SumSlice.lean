import Examples.Programs
import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Slice
import MiniRustLean.Proof.IntRange

/-!
# `sumSlice_total`: a loop over a slice of any length

`rust/sum_slice.rs` sums `static INPUT: &[i64]` with an index loop (`s = s.wrapping_add(v[i])`)
and prints the sum. `sumSliceProg xs` is that program with its two globals (the slice reference
and the elements) rebuilt from any list `xs`: the theorem is about every input slice, not one
constant (`docs/PLAN-VG-SUPPORT.md`, part C).

* Initialisation: `check_wf` holds by `rfl` with `xs` symbolic; storing the elements' global
  (`foldl_setIfInBounds_range`) gives `(xs.flatMap i64LE)` as bytes.
* Loads of `v[i]` read `i64LE xs[i]` (`flatMap_i64LE_load`) and decode in one rewrite
  (`Proof/SignedDecode.lean`).
* Loop: the invariant `SumInv … j` (generated from the machine at the loop header) says that
  `s` holds the wrapping sum of the first `j` elements and `i` holds `j`; the variant is
  `xs.length - j` (`Ends.cycleEx`).
* `sumSlice_partial` follows (`TotallyCorrect.partialCorrect`).
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The globals of `sum_slice.rs` for the input `xs`: global 0 is the `&[i64]` (a pointer to
global 1, then the length), global 1 the elements. -/
def sliceGlobals (xs : List Int) : Map GlobalName Global :=
  [(⟨0⟩, { bytes := [0, 0, 0, 0, 0, 0, 0, 0].map some ++ (i64LE xs.length).map some,
           relocations := [(0, ⟨⟨1⟩, 0⟩)], align := 8 }),
   (⟨1⟩, { bytes := (xs.flatMap i64LE).map some, relocations := [], align := 8 })]

/-- `sum_slice.rs` with the input slice `xs`. -/
def sumSliceProg (xs : List Int) : Program := { sumSlice0 with globals := sliceGlobals xs }

/-- The wrapping sum of `xs`, as `sum` computes it. -/
def wsum (l : List Int) : Int := l.foldl (fun s x => toI64 (s + x)) 0

theorem foldl_toI64_bounds (l : List Int) : ∀ s0, -9223372036854775808 ≤ s0 → s0 < 9223372036854775808 →
    -9223372036854775808 ≤ l.foldl (fun s x => toI64 (s + x)) s0 ∧
      l.foldl (fun s x => toI64 (s + x)) s0 < 9223372036854775808 := by
  induction l with
  | nil => intro s0 h0 h1; exact ⟨h0, h1⟩
  | cons x l ih =>
    intro s0 _ _
    exact ih _ (toI64_bounds _).1 (toI64_bounds _).2

theorem wsum_bounds (l : List Int) : -9223372036854775808 ≤ wsum l ∧ wsum l < 9223372036854775808 :=
  foldl_toI64_bounds l 0 (by decide) (by decide)

theorem wsum_take_succ (xs : List Int) (j : Nat) (h : j < xs.length) :
    wsum (xs.take (j + 1)) = toI64 (wsum (xs.take j) + xs[j]) := by
  simp only [wsum, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

def SumInv (xs : List Int) (a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_10 a_12 a_15 a_17 a_19 a_21 a_27 a_28 a_30 a_32 a_34 a_36 a_38 a_40 a_44 a_47 a_50 : Int) (j : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (sb ib : Array (AbstractByte BasicProvenance))
    (p0 p1 p2 p3 p4 p5 p6 p7 q0 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 :
      AbstractByte BasicProvenance) (tail : List Allocation) (c : Nat),
    j ≤ xs.length ∧ sb = i64Arr (wsum (xs.take j)) ∧ ib = u64Bytes (j : Int) ∧
    (∀ a ∈ tail, a.kind = AllocationKind.Stack) ∧ m =
    { prog := sumSliceProg xs,
      mem :=
        {
          memory :=
            {
              allocations :=
                AllocList.ofArray (List.toArray (
                  [{
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_1.toNat % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 256 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 65536 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 72057594037927936))
                            (some { provenance := ({ id := 1 }, ()), position := 7 }),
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
                        (List.map
                            (fun x =>
                              match x with
                              | some x => AbstractByte.Init x none
                              | none => AbstractByte.Uninit)
                            (List.map some (List.flatMap i64LE xs))).toArray,
                      addr := a_1, align := 8, kind := AllocationKind.Global, live := true, extra := () },
                    { data := #[], addr := a_2, align := 1, kind := AllocationKind.Function, live := true,
                      extra := () },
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
                    { data := #[], addr := a_8, align := 1, kind := AllocationKind.Stack, live := true,
                      extra := () },
                    { data := #[], addr := a_10, align := 1, kind := AllocationKind.Stack, live := true,
                      extra := () },
                    {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_1.toNat % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 256 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 65536 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 72057594037927936))
                            (some { provenance := ({ id := 1 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_12, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    { data := #[], addr := a_15, align := 1, kind := AllocationKind.Stack, live := true,
                      extra := () },
                    {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_17, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_19, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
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
                      addr := a_21, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    {
                      data :=
                        #[AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit,
                          AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit, AbstractByte.Uninit],
                      addr := a_27, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    {
                      data :=
                        #[AbstractByte.Init (UInt8.ofNat (a_1.toNat % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 0 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 256 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 1 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 65536 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 2 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 16777216 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 3 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 4294967296 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 4 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 1099511627776 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 5 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 281474976710656 % 256))
                            (some { provenance := ({ id := 1 }, ()), position := 6 }),
                          AbstractByte.Init (UInt8.ofNat (a_1.toNat / 72057594037927936))
                            (some { provenance := ({ id := 1 }, ()), position := 7 }),
                          AbstractByte.Init (UInt8.ofNat (xs.length % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 256 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 65536 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 16777216 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 4294967296 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 1099511627776 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 281474976710656 % 256)) none,
                          AbstractByte.Init (UInt8.ofNat (xs.length / 72057594037927936)) none],
                      addr := a_28, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    { data := #[], addr := a_30, align := 1, kind := AllocationKind.Stack, live := true,
                      extra := () },
                    {
                      data := #[p0, p1, p2, p3, p4, p5, p6, p7], addr := a_32, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    { data := #[q0], addr := a_34, align := 1, kind := AllocationKind.Stack,
                      live := true, extra := () },
                    {
                      data := #[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15], addr := a_36, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    { data := #[], addr := a_38, align := 1, kind := AllocationKind.Stack, live := true,
                      extra := () },
                    { data := #[], addr := a_40, align := 1, kind := AllocationKind.Stack, live := true,
                      extra := () },
                    {
                      data := sb, addr := a_44, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    {
                      data := ib, addr := a_47, align := 8, kind := AllocationKind.Stack, live := true, extra := () },
                    { data := #[], addr := a_50, align := 1, kind := AllocationKind.Stack, live := true,
                      extra := () }] ++ tail)) },
          accesses := [] },
      intptrcast := { exposed := [] },
      threads :=
        [{
            stack :=
              [{ func := sumSlice0.fn_1,
                  locals :=
                    [({ id := 0 }, { addr := a_27, provenance := some ({ id := 15 }, ()) }),
                      ({ id := 1 }, { addr := a_28, provenance := some ({ id := 16 }, ()) }),
                      ({ id := 5 }, { addr := a_30, provenance := some ({ id := 17 }, ()) }),
                      ({ id := 14 }, { addr := a_32, provenance := some ({ id := 18 }, ()) }),
                      ({ id := 15 }, { addr := a_34, provenance := some ({ id := 19 }, ()) }),
                      ({ id := 16 }, { addr := a_36, provenance := some ({ id := 20 }, ()) }),
                      ({ id := 17 }, { addr := a_38, provenance := some ({ id := 21 }, ()) }),
                      ({ id := 19 }, { addr := a_40, provenance := some ({ id := 22 }, ()) }),
                      ({ id := 2 }, { addr := a_44, provenance := some ({ id := 23 }, ()) }),
                      ({ id := 3 }, { addr := a_47, provenance := some ({ id := 24 }, ()) }),
                      ({ id := 4 }, { addr := a_50, provenance := some ({ id := 25 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 4 })
                      { addr := a_17, provenance := some ({ id := 12 }, ()) },
                  next_block := { id := 1 }, next_stmt := 0, extra := () },
                { func := sumSlice0.fn_0,
                  locals :=
                    [({ id := 0 }, { addr := a_10, provenance := some ({ id := 9 }, ()) }),
                      ({ id := 5 }, { addr := a_12, provenance := some ({ id := 10 }, ()) }),
                      ({ id := 1 }, { addr := a_15, provenance := some ({ id := 11 }, ()) }),
                      ({ id := 2 }, { addr := a_17, provenance := some ({ id := 12 }, ()) }),
                      ({ id := 3 }, { addr := a_19, provenance := some ({ id := 13 }, ()) }),
                      ({ id := 4 }, { addr := a_21, provenance := some ({ id := 14 }, ()) })],
                  stack_pop_action :=
                    StackPopAction.BackToCaller (some { id := 1 }) (some { id := 2 })
                      { addr := 1, provenance := none },
                  next_block := { id := 0 }, next_stmt := 8, extra := () },
                { func := sumSlice0.fn_5,
                  locals := [({ id := 0 }, { addr := a_8, provenance := some ({ id := 8 }, ()) })],
                  stack_pop_action := StackPopAction.BottomOfStack, next_block := { id := 0 }, next_stmt := 0,
                  extra := () }],
            state := ThreadState.Enabled, unwind_payloads := [] }],
      active_thread := 0, synchronized_threads := [], locks := [],
      global_ptrs :=
        [({ id := 0 }, { addr := a_0, provenance := some ({ id := 0 }, ()) }),
          ({ id := 1 }, { addr := a_1, provenance := some ({ id := 1 }, ()) })],
      fn_ptrs :=
        [({ id := 2 }, { addr := a_2, provenance := some ({ id := 2 }, ()) }),
          ({ id := 1 }, { addr := a_3, provenance := some ({ id := 3 }, ()) }),
          ({ id := 0 }, { addr := a_4, provenance := some ({ id := 4 }, ()) }),
          ({ id := 3 }, { addr := a_5, provenance := some ({ id := 5 }, ()) }),
          ({ id := 5 }, { addr := a_6, provenance := some ({ id := 6 }, ()) }),
          ({ id := 4 }, { addr := a_7, provenance := some ({ id := 7 }, ()) })],
      vtable_ptrs := [], stdout := "", stderr := "", choices := c }

/-- **`sum` over any slice is totally correct**: for every list `xs` of `i64` values (with
`8 * len < 2^63`, so that the slice fits in memory), every run of `sum_slice.rs` with `INPUT = xs`
ends, printing the wrapping sum of `xs`. -/
theorem sumSlice_total (xs : List Int) (hxs : 8 * xs.length < 9223372036854775808)
    (hb : ∀ x ∈ xs, I64 x) :
    TotallyCorrect BasicMemory () (sumSliceProg xs)
      (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{wsum xs}\n") := by
  replace hb : ∀ x ∈ xs, -9223372036854775808 ≤ x ∧ x < 9223372036854775808 :=
    fun x h => I64.bounds (hb x h)
  refine TotallyCorrect.of_init fun o => ?_
  have hwf : (sumSliceProg xs).check_wf = .ok () := by rfl
  have hg : (sumSliceProg xs).globals =
      [(⟨0⟩, { bytes := [0, 0, 0, 0, 0, 0, 0, 0].map some ++ (i64LE xs.length).map some,
               relocations := [(0, ⟨⟨1⟩, 0⟩)], align := 8 }),
       (⟨1⟩, { bytes := (xs.flatMap i64LE).map some, relocations := [], align := 8 })] := rfl
  have hf : (sumSliceProg xs).functions = sumSlice0.functions := rfl
  have hs : (sumSliceProg xs).start = sumSlice0.start := rfl
  have hv : (sumSliceProg xs).vtables = sumSlice0.vtables := rfl
  have ht : (sumSliceProg xs).traits = sumSlice0.traits := rfl
  have hlm : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).length = l.length :=
    fun f l => List.length_map f
  have hl8 := i64LE_length
  have hfl := flatMap_i64LE_length xs
  have hst : ∀ (L : List (AbstractByte BasicProvenance)) (x : AbstractByte BasicProvenance) (n : Nat),
      L.length = n → List.foldl (fun d i => d.setIfInBounds i (L[i]?.getD default))
        (Array.replicate n x) (List.range n) = L.toArray := foldl_setIfInBounds_range
  have hi64 : ∀ x, i64LE x = [UInt8.ofNat ((x % 18446744073709551616).toNat % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 256 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 65536 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 16777216 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 4294967296 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 1099511627776 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 281474976710656 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 72057594037927936)] := fun _ => rfl
  by_cases hne : xs = []
  · -- The empty slice: no iteration.
    subst hne
    minirust_init_total
    repeat minirust_step
  · have hflne : (xs.flatMap i64LE = []) = False := propext ⟨fun h => hne ((flatMap_i64LE_eq_nil xs).mp h), False.elim⟩
    minirust_init_total
    iterate 26 minirust_step
    refine Ends.cycleEx (SumInv xs a_0 a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_10 a_12 a_15 a_17 a_19 a_21 a_27 a_28 a_30 a_32 a_34 a_36 a_38 a_40 a_44 a_47 a_50)
      (fun j => xs.length - j) ?_ 0 _ ?_
    · intro j m hm
      obtain ⟨sb, ib, p0, p1, p2, p3, p4, p5, p6, p7, q0, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, tail, c, hj, rfl, rfl, htail, rfl⟩ := hm
      have hw := wsum_bounds (xs.take j)
      refine Reaches.step (by minirust_depth_le) ?_
      by_cases hjl : j < xs.length
      · have hxj := hb _ (List.getElem_mem hjl)
        have hext := flatMap_i64LE_load (β := AbstractByte BasicProvenance) xs j hjl
        have hsucc := wsum_take_succ xs j hjl
        generalize hwv : wsum (List.take j xs) = w at *
        generalize hxv : xs[j] = x at *
        simp only [i64Arr, i64LE, u64Bytes, List.map_cons, List.map_nil]
        minirust_exec
        minirust_branches
        iterate 56 minirust_step
        -- Back at the loop header after `j + 1` iterations: the variant decreased.
        refine Reaches.here ⟨j + 1, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, ?_, ?_, ?_, ?_, rfl⟩, by omega⟩
        · omega
        · rw [hsucc, toI64_eq_emod]
          rfl
        · simp [u64Bytes]
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact htail a ha
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            repeat' (rcases ha with rfl | ha)
            all_goals rfl
      · obtain rfl : j = xs.length := by omega
        have hnoheap : ∀ x ∈ tail, x.live = true → ¬x.kind = AllocationKind.Heap := by
          intro x hx _; rw [htail x hx]; decide
        rw [List.take_length] at hw ⊢
        generalize hwv : wsum xs = w at *
        simp only [i64Arr, i64LE, u64Bytes, List.map_cons, List.map_nil]
        minirust_exec
        minirust_branches
        repeat minirust_step
    · -- Loop entry: `j = 0`.
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, [], _,
        by omega, by simp [i64Arr, i64LE, wsum], by simp [u64Bytes], by simp, rfl⟩

/-- Partial correctness of `sum` over any slice, from `sumSlice_total`. -/
theorem sumSlice_partial (xs : List Int) (hxs : 8 * xs.length < 9223372036854775808)
    (hb : ∀ x ∈ xs, I64 x) (o : Oracle) (fuel : Nat) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧ m.stdout = s!"{wsum xs}\n")
      (interp BasicMemory () fuel (sumSliceProg xs) o) :=
  (sumSlice_total xs hxs hb).partialCorrect o fuel

end MiniRust.Examples
