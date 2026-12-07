import Examples.Programs
import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Slice
import MiniRustLean.Proof.IntRange

/-!
# `swapSlice_total`: VE-0185 `swap` over a slice of any length

`rust/swap_slice.rs` is VerificationGym's VE-0185 `swap` translated as its algorithm
(`arr.set! i arr[j]!`, then `.set! j arr[i]!` with the old `arr[i]`): both elements are read, then
both written. Its inputs are globals: the slice `INPUT: &mut [i64]` (global 0, a reference to the
elements in global 1) and the indices `I`, `J` (globals 2, 3). `swapSliceProg xs i j` is the
program with those globals rebuilt from any `xs`, `i`, `j`, so the theorem is about every input.

The result is delivered in place: the postcondition says what global 1 holds when the run stops
(`globalData`), the data of `(xs.set i xs[j]).set j xs[i]`, i.e. the specification's array.
* Loads of `arr[j]` and `arr[i]` read `i64Data_load`; the 8 single-byte stores of each write
  collapse into `i64Data (ys.set k v)` (`i64Data_set`), so `arr[j]`'s store sees the data of
  `xs.set i xs[j]`.
* No loop: the run is executed to its end (`minirust_step`).
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The globals of `swap_slice.rs` for the input slice `xs` and the indices `i`, `j`: global 1
holds the elements, global 0 the `&mut [i64]` (a pointer to global 1, then the length), globals
2 and 3 the indices `I` and `J`. -/
def swapGlobals (xs : List Int) (i j : Int) : Map GlobalName Global :=
  [(⟨1⟩, { bytes := (xs.flatMap i64LE).map some, relocations := [], align := 8 }),
   (⟨2⟩, { bytes := (i64LE i).map some, relocations := [], align := 8 }),
   (⟨3⟩, { bytes := (i64LE j).map some, relocations := [], align := 8 }),
   (⟨0⟩, { bytes := [0, 0, 0, 0, 0, 0, 0, 0].map some ++ (i64LE xs.length).map some,
           relocations := [(0, ⟨⟨1⟩, 0⟩)], align := 8 })]

/-- `swap_slice.rs` with the inputs `xs`, `i`, `j`. -/
def swapSliceProg (xs : List Int) (i j : Int) : Program := { swapSlice0 with globals := swapGlobals xs i j }

/-- **VE-0185 `swap` is totally correct for every slice**: for indices `0 ≤ i, j < xs.length`
(VE-0185's precondition) and `i64` elements, every run ends normally and the slice then holds
`(xs.set i xs[j]).set j xs[i]`. -/
theorem swapSlice_total (xs : List Int) (i j : Int)
    (hxs : 8 * xs.length < 9223372036854775808)
    (hi0 : 0 ≤ i) (hi : i < xs.length) (hj0 : 0 ≤ j) (hj : j < xs.length)
    (hb : ∀ x ∈ xs, I64 x) :
    TotallyCorrect BasicMemory () (swapSliceProg xs i j) (fun r m => r = .term .MachineStop ∧
      globalData m ⟨1⟩ = some (i64Data ((xs.set i.toNat xs[j.toNat]!).set j.toNat xs[i.toNat]!)).toArray) := by
  replace hb : ∀ x ∈ xs, -9223372036854775808 ≤ x ∧ x < 9223372036854775808 :=
    fun x h => I64.bounds (hb x h)
  have hwf : (swapSliceProg xs i j).check_wf = .ok () := by rfl
  have hg : (swapSliceProg xs i j).globals = swapGlobals xs i j := rfl
  simp only [swapGlobals, List.map_cons, List.map_nil] at hg
  have hf : (swapSliceProg xs i j).functions = swapSlice0.functions := rfl
  have hs : (swapSliceProg xs i j).start = swapSlice0.start := rfl
  have hv : (swapSliceProg xs i j).vtables = swapSlice0.vtables := rfl
  have ht : (swapSliceProg xs i j).traits = swapSlice0.traits := rfl
  have hlm : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).length = l.length :=
    fun f l => List.length_map f
  have hl8 := i64LE_length
  have hfl := flatMap_i64LE_length xs
  have hst : ∀ (L : List (AbstractByte BasicProvenance)) (x : AbstractByte BasicProvenance) (n m : Nat),
      L.length = n → m = n → List.foldl (fun d i => d.setIfInBounds i (L[i]?.getD default))
        (Array.replicate n x) (List.range m) = L.toArray :=
    fun L x n m h1 h2 => h2 ▸ foldl_setIfInBounds_range L x n h1
  have hflne : (xs.flatMap i64LE = []) = False := propext ⟨fun h => by rw [flatMap_i64LE_eq_nil] at h; subst h; simp at hi; omega, False.elim⟩
  have hi64 : ∀ x, i64LE x = [UInt8.ofNat ((x % 18446744073709551616).toNat % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 256 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 65536 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 16777216 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 4294967296 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 1099511627776 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 281474976710656 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 72057594037927936)] := fun _ => rfl
  have hiN : (i % 18446744073709551616) = i := Int.emod_eq_of_lt hi0 (by omega)
  have hjN : (j % 18446744073709551616) = j := Int.emod_eq_of_lt hj0 (by omega)
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  have hi' : i < xs.length := by omega
  have hj' : j < xs.length := by omega
  have hD := map_some_flatMap_i64LE xs
  have hLi := i64Data_load xs i hi'
  have hLj := i64Data_load xs j hj'
  have hSi := i64Data_set xs i hi' xs[j]
  have hSj := i64Data_set (xs.set i xs[j]) j (by simp; omega) xs[i]
  have hlen := i64Data_length
  have hls : ∀ {α : Type} (l : List α) (k : Nat) (a : α), (l.set k a).length = l.length :=
    fun l k a => List.length_set
  have hxi := hb _ (List.getElem_mem hi')
  have hxj := hb _ (List.getElem_mem hj')
  generalize hxiv : xs[i] = xi at *
  generalize hxjv : xs[j] = xj at *
  simp only [Int.toNat_natCast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.getD_some]
  refine TotallyCorrect.of_init fun o => ?_
  minirust_init_total
  repeat minirust_step
  -- the final machine: global 1's allocation holds the swapped data
  rfl

/-- Partial correctness of `swap`, from `swapSlice_total`. -/
theorem swapSlice_partial (xs : List Int) (i j : Int)
    (hxs : 8 * xs.length < 9223372036854775808)
    (hi0 : 0 ≤ i) (hi : i < xs.length) (hj0 : 0 ≤ j) (hj : j < xs.length)
    (hb : ∀ x ∈ xs, I64 x) (o : Oracle) (fuel : Nat) :
    PartialCorrect (fun r m => r = .term .MachineStop ∧
      globalData m ⟨1⟩ = some (i64Data ((xs.set i.toNat xs[j.toNat]!).set j.toNat xs[i.toNat]!)).toArray)
      (interp BasicMemory () fuel (swapSliceProg xs i j) o) :=
  (swapSlice_total xs i j hxs hi0 hi hj0 hj hb).partialCorrect o fuel

end MiniRust.Examples
