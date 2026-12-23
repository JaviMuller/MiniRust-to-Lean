import Problems.ACSL0036.Problem
import Problems.ACSL0036.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Proof.IntRange
import MiniRustLean.Library.BundlesBox
import MiniRustLean.Library.RcWeakCounts
import MiniRustLean.Library.Slices
import MiniRustLean.Library.RangeIntoIter
import MiniRustLean.Library.RangeNextInt
import MiniRustLean.Library.RangeNext
import MiniRustLean.Library.SliceIndexRangeTo
import MiniRustLean.Library.SliceIndexRangeFrom
import MiniRustLean.Proof.Compose
import MiniRustLean.Frontend.Elab
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Proof.VecLayout
import MiniRustLean.Proof.SliceRef
import MiniRustLean.Proof.SliceI32

/-! ACSL-0036's `Impl.Correct` for `rust/rotate.rs` (plan A8, a test of the proof tools, as `vg-tests/CL0159/Proof.lean`, which says how
to check it): `rotate(a, p)` on `a: &mut [i32]` by three reversals. `swap`, `reverse` (its loop from the state `revHead`: a round, the
exit, the induction) and `rotate` have summaries for any program with their bodies; on lists, `rotL_get` says where each element goes. -/

namespace MiniRust.VGTest.ACSL0036
open MiniRust MiniRust.Library
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Swap from "program.json" fn 12
minirust_generic_library Reverse from "program.json" fn 6 uses SliceLen, IterIntoIter, RangeNext, Swap
/-- `xs` with the elements `i` and `j` exchanged. -/
def swapAt (xs : List Int) (i j : Nat) : List Int := (xs.set i xs[j]!).set j xs[i]!

/-! ## Reversing in place, on lists -/

theorem swapAt_length (xs : List Int) (i j : Nat) : (swapAt xs i j).length = xs.length := by simp [swapAt]

theorem swapAt_get (xs : List Int) (i j k : Nat) (hi : i < xs.length) (hj : j < xs.length) :
    (swapAt xs i j)[k]! = if k = j then xs[i]! else if k = i then xs[j]! else xs[k]! := by
  simp only [swapAt, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : j = k
  · subst h1; simp [hj]
  · by_cases h2 : i = k
    · subst h2; simp [h1, Ne.symm h1, hi]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem getElem!_mem {xs : List Int} {i : Nat} (h : i < xs.length) : xs[i]! ∈ xs := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem swapAt_i32 {xs : List Int} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (h : ∀ x ∈ xs, I32 x) :
    ∀ x ∈ swapAt xs i j, I32 x := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h _ hx
    · exact h _ (getElem!_mem hj)
  · exact h _ (getElem!_mem hi)

/-- `m` rounds of `reverse`'s loop from round `i` on: the elements `i` and `n - 1 - i` of the `n` from `lo` on are exchanged. -/
def revFrom (lo n : Nat) : Nat → Nat → List Int → List Int
  | _, 0, ys => ys
  | i, m + 1, ys => revFrom lo n (i + 1) m (swapAt ys (lo + i) (lo + (n - 1 - i)))

theorem revFrom_length (lo n : Nat) : ∀ m i ys, (revFrom lo n i m ys).length = ys.length
  | 0, _, _ => rfl
  | m + 1, i, ys => by rw [revFrom, revFrom_length lo n m, swapAt_length]

theorem revFrom_i32 (lo n : Nat) : ∀ m i ys, 2 * (i + m) ≤ n → lo + n ≤ ys.length → (∀ x ∈ ys, I32 x) →
    ∀ x ∈ revFrom lo n i m ys, I32 x
  | 0, _, _, _, _, h => h
  | m + 1, i, ys, h1, h2, h => by
    rw [revFrom]
    exact revFrom_i32 lo n m _ _ (by omega) (by rw [swapAt_length]; exact h2) (swapAt_i32 (by omega) (by omega) h)

theorem revFrom_get (lo n : Nat) : ∀ m i ys, 2 * (i + m) ≤ n → lo + n ≤ ys.length → ∀ k,
    (revFrom lo n i m ys)[k]! =
      if (lo + i ≤ k ∧ k < lo + i + m) ∨ (lo + n ≤ k + i + m ∧ k + i < lo + n) then ys[2 * lo + n - 1 - k]! else ys[k]!
  | 0, i, ys, _, _, k => by rw [revFrom, ite_eq_right (by omega)]
  | m + 1, i, ys, h1, h2, k => by
    rw [revFrom, revFrom_get lo n m _ _ (by omega) (by rw [swapAt_length]; exact h2) k]
    simp only [swapAt_get ys (lo + i) (lo + (n - 1 - i)) _ (by omega) (by omega)]
    by_cases c1 : k = lo + i
    · subst c1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]; congr 1; omega
    · by_cases c2 : k = lo + (n - 1 - i)
      · subst c2
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right c2, ite_eq_right c1]
        by_cases c3 : (lo + (i + 1) ≤ k ∧ k < lo + (i + 1) + m) ∨ (lo + n ≤ k + (i + 1) + m ∧ k + (i + 1) < lo + n)
        · rw [ite_eq_left c3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right c3, ite_eq_right (by omega)]

/-- `xs` with the `n` elements from `lo` on in reverse order: what `reverse` leaves. -/
def revAt (xs : List Int) (lo n : Nat) : List Int := revFrom lo n 0 (n / 2) xs

theorem revAt_get (xs : List Int) (lo n k : Nat) (h : lo + n ≤ xs.length) :
    (revAt xs lo n)[k]! = if lo ≤ k ∧ k < lo + n then xs[2 * lo + n - 1 - k]! else xs[k]! := by
  rw [revAt, revFrom_get lo n _ _ _ (by omega) h]
  by_cases c : (lo + 0 ≤ k ∧ k < lo + 0 + n / 2) ∨ (lo + n ≤ k + 0 + n / 2 ∧ k + 0 < lo + n)
  · rw [ite_eq_left c, ite_eq_left (by omega)]
  · rw [ite_eq_right c]
    by_cases c2 : lo ≤ k ∧ k < lo + n
    · rw [ite_eq_left c2]; congr 1; omega
    · rw [ite_eq_right c2]

theorem revAt_length (xs : List Int) (lo n : Nat) : (revAt xs lo n).length = xs.length := revFrom_length ..

/-- What `rotate` leaves: the first `p` elements reversed, the others reversed, then all of them. -/
def rotL (xs : List Int) (p : Nat) : List Int := revAt (revAt (revAt xs 0 p) p (xs.length - p)) 0 xs.length

theorem rotL_length (xs : List Int) (p : Nat) : (rotL xs p).length = xs.length := by simp only [rotL, revAt_length]

theorem rotL_get (xs : List Int) (p k : Nat) (hp : p ≤ xs.length) (hk : k < xs.length) :
    (rotL xs p)[k]! = if k < xs.length - p then xs[p + k]! else xs[k - (xs.length - p)]! := by
  rw [rotL, revAt_get _ _ _ _ (by simp only [revAt_length]; omega), ite_eq_left (by omega),
    revAt_get _ _ _ _ (by simp only [revAt_length]; omega), revAt_get _ _ _ _ (by omega), revAt_get _ _ _ _ (by omega)]
  by_cases c : k < xs.length - p
  · rw [ite_eq_left c, ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
  · rw [ite_eq_right c, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega

/-- An array of `i32` in memory. -/
abbrev arrA (xs : List Int) (a : Int) (kd : AllocationKind) : Allocation := ⟨(i32Data xs).toArray, a, 4, kd, true, ()⟩

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **Summary of `swap(a, p, q)`**, `p < q < n`, `a` the `n` elements from `lo` on of the array `xs`. -/
theorem swap_summary (ns : Swap.Names) (hb : Swap.Body prog ns) (hp : Swap.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I32 x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (lo n p q : Nat),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 16 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[kx]? = some (arrA xs ax kd) → LocalAddr ax 4 (4 * xs.length) → 4 * xs.length ≤ 9223372036854775807 →
      lo + n ≤ xs.length → p < q → q < n →
      Reaches o (CallExit prog gp fp vp (pre.set kx (arrA (swapAt xs (lo + p) (lo + q)) ax kd)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + 4 * lo)).toArray ++ u64Bytes n, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes p, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes q, x3, 8, .Stack, true, ()⟩])
          acc ({ func := Swap.translation_swap ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd lo n p q hk hslot hr h0 h1 h2 h3 hX hax hsz hlo hpq hqn
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hrx : r ≠ kx := fun h => by
    rw [h, hX] at hR; have := congrArg (·.data.size) (Option.some.inj hR); simp [i32Data_length] at this; subst this; simp at hlo; omega
  obtain ⟨i, hi⟩ : ∃ i, i = lo + p := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = lo + q := ⟨_, rfl⟩
  have hil : i < xs.length := by omega
  have hjl : j < xs.length := by omega
  obtain ⟨hvi0, hvi1⟩ := (hxs _ (List.getElem_mem hil)).bounds
  obtain ⟨hvj0, hvj1⟩ := (hxs _ (List.getElem_mem hjl)).bounds
  have hlen := i32Data_length xs
  have Li := i32Data_load xs i hil
  have Lj := i32Data_load xs j hjl
  have S := fun (ys : List Int) (m : Nat) (h : m < ys.length) (v : Int) => i32Data_set ys m h v (4 * m) rfl
    (b0 := .Init (UInt8.ofNat ((v % 4294967296).toNat % 256)) none) (b1 := .Init (UInt8.ofNat ((v % 4294967296).toNat / 256 % 256)) none)
    (b2 := .Init (UInt8.ofNat ((v % 4294967296).toNat / 65536 % 256)) none) (b3 := .Init (UInt8.ofNat ((v % 4294967296).toNat / 16777216)) none) rfl
  have Si := S xs i hil xs[j]
  have Sj := S (xs.set i xs[j]) j (by simpa using hjl) xs[i]
  clear S
  have hres : swapAt xs (lo + p) (lo + q) = (xs.set i xs[j]).set j xs[i] := by
    simp only [swapAt, ← hi, ← hj, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hjl, Option.getD_some]
  rw [hres]
  simp only [i32Bytes] at Li Lj
  minirust_facts
  simp only [soloMachine, arrA, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at *
  minirust_walk_to []
  (try subst hi); (try subst hj)
  have o1 : (ax + 4 * (lo : Int) + p * 4 - ax).toNat = 4 * (lo + p) := by omega
  have o2 : (ax + 4 * (lo : Int) + q * 4 - ax).toNat = 4 * (lo + q) := by omega
  simp only [o1, o2, Si, Sj] at ⊢
  first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit ?_ ?_
  · rw [List.getElem?_set_ne (Ne.symm hrx)]; assumption
  · unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    first | minirust_junk_parts | minirust_junk_dead
end


/-! The constants of the bundle, as rewrite rules (`simp` cannot unfold a constant that the bundle command adds). -/
theorem rc0 : Reverse.c0 = .Int ⟨.Signed, 4⟩ := rfl
theorem rc1 : Reverse.c1 = 4 := rfl
theorem rc2 : Reverse.c2 = 4 := rfl
theorem rc3 : Reverse.c3 = [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })] := rfl
theorem rc4 : Reverse.c4 = 16 := rfl
theorem rc5 : Reverse.c5 = 8 := rfl

/-- A part of the array is a slice. -/
theorem sliceRef_arr {A : List Allocation} {xs : List Int} {kx : Nat} {ax : Int} {kd : AllocationKind} {lo n : Nat}
    (h : A[kx]? = some (arrA xs ax kd)) (ha : LocalAddr ax 4 (4 * xs.length)) (hs : 4 * xs.length ≤ 9223372036854775807) (hn : lo + n ≤ xs.length) :
    SliceRef 4 4 A n (some (kx, ax + 4 * lo)) := by
  obtain ⟨h1, h2, h3⟩ := ha
  have e : xs = xs.take lo ++ ((xs.drop lo).take n ++ (xs.drop lo).drop n) := by simp
  have l1 : (i32Data (xs.take lo)).length = 4 * lo := by rw [i32Data_length, List.length_take, Nat.min_eq_left (by omega)]
  have l2 : (i32Data ((xs.drop lo).take n)).length = 4 * n := by rw [i32Data_length, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have l3 : (i32Data ((xs.drop lo).drop n)).length = 4 * (xs.length - lo - n) := by rw [i32Data_length, List.length_drop, List.length_drop]
  refine ⟨ax, 4, kd, i32Data (xs.take lo), i32Data ((xs.drop lo).take n), i32Data ((xs.drop lo).drop n), ?_, l2, by rw [l1]; push_cast; rfl, by omega,
    ⟨by omega, h2, by rw [l1, l2, l3]; omega⟩, by omega⟩
  rw [h]
  conv => lhs; rw [e]
  simp only [arrA, i32Data, List.flatMap_append, List.append_assoc]


theorem eight {α : Type} {l : List α} (h : l.length = 8) : ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem sixteen {α : Type} {l : List α} (h : l.length = 16) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7, l = [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- Dead allocations of locals. -/
def Dead (J : List Allocation) : Prop := ∀ a ∈ J, a.live = false ∧ a.kind = .Stack

/-- The addresses of `reverse`'s locals at its loop head. -/
structure RevAddrs where
  (x0 x1 a6 a11 a16 a17 a25 a27 a2 a4 a7 a10 : Int)

structure RevAddrs.Ok (a : RevAddrs) : Prop where
  h0 : LocalAddr a.x0 1 0
  h1 : LocalAddr a.x1 8 16
  h6 : LocalAddr a.a6 1 1
  h11 : LocalAddr a.a11 1 0
  h16 : LocalAddr a.a16 8 8
  h17 : LocalAddr a.a17 1 0
  h25 : LocalAddr a.a25 8 16
  h27 : LocalAddr a.a27 8 16
  h2 : LocalAddr a.a2 8 8
  h4 : LocalAddr a.a4 8 8
  h7 : LocalAddr a.a7 8 16
  h10 : LocalAddr a.a10 8 16

/-- **`reverse` at its loop head** (block 4), before round `i` of `h`: the caller's allocations `P`, the locals, and the dead
allocations `J1` to `J4` between and after them. -/
def revHead (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Reverse.Names) (P : List Allocation) (a : RevAddrs)
    (kx : Nat) (ptr : Int) (n h i : Int) (B16 B25 B27 : List (AbstractByte BasicProvenance)) (J1 J2 J3 J4 : List Allocation)
    (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (r : Nat) (raddr : Int) (out : String) (c : Nat) : Machine BasicMemory :=
  soloMachine prog gp fp vp
    (P ++ ⟨#[], a.x0, 1, .Stack, true, ()⟩ :: ⟨(ptrBytes kx ptr).toArray ++ u64Bytes n, a.x1, 8, .Stack, true, ()⟩ ::
      ⟨#[.Init 0 none], a.a6, 1, .Stack, true, ()⟩ :: ⟨#[], a.a11, 1, .Stack, true, ()⟩ :: ⟨B16.toArray, a.a16, 8, .Stack, true, ()⟩ ::
      ⟨#[], a.a17, 1, .Stack, true, ()⟩ :: ⟨B25.toArray, a.a25, 8, .Stack, true, ()⟩ :: ⟨B27.toArray, a.a27, 8, .Stack, true, ()⟩ ::
      ⟨u64Bytes n, a.a2, 8, .Stack, true, ()⟩ ::
      (J1 ++ ⟨u64Bytes h, a.a4, 8, .Stack, true, ()⟩ ::
        (J2 ++ ⟨u64Bytes 0 ++ u64Bytes h, a.a7, 8, .Stack, true, ()⟩ ::
          (J3 ++ ⟨u64Bytes i ++ u64Bytes h, a.a10, 8, .Stack, true, ()⟩ :: J4))))
    acc
    ({ func := Reverse.translation_reverse ns
       locals := [(⟨0⟩, ⟨a.x0, some (⟨P.length⟩, ())⟩), (⟨1⟩, ⟨a.x1, some (⟨P.length + 1⟩, ())⟩), (⟨6⟩, ⟨a.a6, some (⟨P.length + 2⟩, ())⟩),
         (⟨11⟩, ⟨a.a11, some (⟨P.length + 3⟩, ())⟩), (⟨16⟩, ⟨a.a16, some (⟨P.length + 4⟩, ())⟩), (⟨17⟩, ⟨a.a17, some (⟨P.length + 5⟩, ())⟩),
         (⟨25⟩, ⟨a.a25, some (⟨P.length + 6⟩, ())⟩), (⟨27⟩, ⟨a.a27, some (⟨P.length + 7⟩, ())⟩), (⟨2⟩, ⟨a.a2, some (⟨P.length + 8⟩, ())⟩),
         (⟨4⟩, ⟨a.a4, some (⟨P.length + (J1.length + 9)⟩, ())⟩),
         (⟨7⟩, ⟨a.a7, some (⟨P.length + (J1.length + (J2.length + 1) + 9)⟩, ())⟩),
         (⟨10⟩, ⟨a.a10, some (⟨P.length + (J1.length + (J2.length + (J3.length + 1) + 1) + 9)⟩, ())⟩)]
       stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
       next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c


theorem getElem?_append_len0 {α : Type} (l m : List α) : (l ++ m)[l.length]? = m[0]? := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]

/-- A side condition of a call: the lookup of a local between dead allocations. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      with_reducible show (_ ++ _)[_]? = some _
      simp only [List.append_assoc, List.cons_append, List.nil_append, getElem?_append_length_add, getElem?_append_len0,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      first | done | with_reducible rfl))

/-- `revHead` before round `i` with the array `ys`, whatever the scratch locals and the dead allocations after the frame hold. (A
definition: the executor must not see the memory in a postcondition.) -/
def RevAt (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Reverse.Names) (P : List Allocation) (a : RevAddrs)
    (kx : Nat) (ptr : Int) (n h i : Int) (J1 J2 J3 : List Allocation) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (B16 B25 B27 : List (AbstractByte BasicProvenance)) (J4 : List Allocation) (acc : List Access) (c : Nat),
    B16.length = 8 ∧ B25.length = 16 ∧ B27.length = 16 ∧ Dead J4 ∧
      m = revHead prog gp fp vp ns P a kx ptr n h i B16 B25 B27 J1 J2 J3 J4 acc cf callers nb ub r raddr out c

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **One round of the loop**: the elements `i` and `n - 1 - i` are exchanged. -/
theorem rev_round (ns : Reverse.Names) (hb : Reverse.Body prog ns) (hp : Reverse.Ptrs fp ns)
    (P : List Allocation) (a : RevAddrs) (ha : a.Ok) (ys : List Int) (hys : ∀ x ∈ ys, I32 x) (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hX : P[kx]? = some (arrA ys ax kd)) (hax : LocalAddr ax 4 (4 * ys.length)) (hsz : 4 * ys.length ≤ 9223372036854775807)
    (lo n h i : Nat) (hh : 2 * h ≤ n) (hlo : lo + n ≤ ys.length) (B16 B25 B27 : List (AbstractByte BasicProvenance))
    (l16 : B16.length = 8) (l25 : B25.length = 16) (l27 : B27.length = 16)
    (J1 J2 J3 J4 : List Allocation) (d1 : Dead J1) (d2 : Dead J2) (d3 : Dead J3) (d4 : Dead J4)
    (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (r : Nat) (raddr : Int) (out : String) (c : Nat)
    (hi : i < h) :
    Reaches o (RevAt prog gp fp vp ns (P.set kx (arrA (swapAt ys (lo + i) (lo + (n - 1 - i))) ax kd)) a kx (ax + 4 * lo) n h (i + 1 : Nat)
        J1 J2 J3 cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (revHead prog gp fp vp ns P a kx (ax + 4 * lo) n h i B16 B25 B27 J1 J2 J3 J4 acc cf callers nb ub r raddr out c) := by
  obtain ⟨x0, x1, a6, a11, a16, a17, a25, a27, a2, a4, a7, a10⟩ := a
  obtain ⟨h0, h1, h6, h11, h16, h17, h25, h27, h2, h4, h7, h10⟩ := ha
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := eight l16
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := sixteen l25
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, z0, z1, z2, z3, z4, z5, z6, z7, rfl⟩ := sixteen l27
  clear l16 l25 l27
  minirust_open hb hp
  minirust_only [Reverse.translation_reverse]
  have hlen := i32Data_length ys
  have hkx := List.lt_length_of_getElem?_some hX
  unfold revHead
  have sR := rangeNext_some o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext (i : Int) (h : Int) (by omega) (by omega) (by omega)
  have sS := fun pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' =>
    swap_summary o prog gp fp vp ns.Swap h_Swap p_Swap ys hys pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kx ax kd lo n i (n - 1 - i)
  have eq1 : ((n - 1 - i : Nat) : Int) = (n : Int) - 1 - i := by omega
  simp only [eq1] at sS
  minirust_facts
  simp only [rangeNextFrame, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at sR sS
  simp only [soloMachine, arrA, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at *
  minirust_walk_at [RangeNext.range_next] sR entering 2
  minirust_walk_at [Swap.translation_swap] sS entering 4
  minirust_walk_to_block 4 0
  refine Reaches.here (M := BasicMemory) ?_
  unfold RevAt revHead
  simp only [soloMachine, arrA, List.length_set, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append]
  refine ⟨_, _, _, J4 ++ _, _, _, ?_, ?_, ?_, ?_, rfl⟩
  · rfl
  · rfl
  · rfl
  · unfold Dead
    minirust_junk_parts

end
section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The end of the loop**: `reverse` returns. -/
theorem rev_exit (ns : Reverse.Names) (hb : Reverse.Body prog ns) (hp : Reverse.Ptrs fp ns)
    (P : List Allocation) (a : RevAddrs) (ha : a.Ok) (ys : List Int) (hys : ∀ x ∈ ys, I32 x) (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hX : P[kx]? = some (arrA ys ax kd)) (hax : LocalAddr ax 4 (4 * ys.length)) (hsz : 4 * ys.length ≤ 9223372036854775807)
    (lo n h i : Nat) (hh : 2 * h ≤ n) (hlo : lo + n ≤ ys.length) (B16 B25 B27 : List (AbstractByte BasicProvenance))
    (l16 : B16.length = 8) (l25 : B25.length = 16) (l27 : B27.length = 16)
    (J1 J2 J3 J4 : List Allocation) (d1 : Dead J1) (d2 : Dead J2) (d3 : Dead J3) (d4 : Dead J4)
    (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (r : Nat) (raddr : Int) (out : String) (c : Nat)
    (hslot : RetSlot P r raddr 0 1) (hr : LocalAddr raddr 1 0) (hrx : r ≠ kx) (hi : i = h) :
    Reaches o (CallExit prog gp fp vp P r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (revHead prog gp fp vp ns P a kx (ax + 4 * lo) n h i B16 B25 B27 J1 J2 J3 J4 acc cf callers nb ub r raddr out c) := by
  obtain ⟨x0, x1, a6, a11, a16, a17, a25, a27, a2, a4, a7, a10⟩ := a
  obtain ⟨h0, h1, h6, h11, h16, h17, h25, h27, h2, h4, h7, h10⟩ := ha
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := eight l16
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := sixteen l25
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, z0, z1, z2, z3, z4, z5, z6, z7, rfl⟩ := sixteen l27
  clear l16 l25 l27
  minirust_open hb hp
  minirust_only [Reverse.translation_reverse]
  have hlen := i32Data_length ys
  have hkx := List.lt_length_of_getElem?_some hX
  unfold revHead
  obtain ⟨hrl, hR⟩ := hslot.elim0
  subst hi
  have sR := rangeNext_none o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext (i : Int) (i : Int) (by omega) (by omega) (by omega)
  minirust_facts
  have rep : (Array.replicate 8 (.Uninit : AbstractByte BasicProvenance)) = #[.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit] := rfl
  simp only [rangeNextFrame, rep, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at sR
  simp only [soloMachine, arrA, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at *
  minirust_walk_at [RangeNext.range_next] sR entering 2
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit hR ?_
  unfold CallExitZ
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

end
section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The loop** from round `i` on, `m` rounds before its end: `reverse` returns with the array `revFrom lo n i m ys`. -/
theorem rev_loop (ns : Reverse.Names) (hb : Reverse.Body prog ns) (hp : Reverse.Ptrs fp ns) (a : RevAddrs) (ha : a.Ok)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (lo n h : Nat) (hh : 2 * h ≤ n)
    (J1 J2 J3 : List Allocation) (d1 : Dead J1) (d2 : Dead J2) (d3 : Dead J3)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (r : Nat) (raddr : Int) (out : String) (hr : LocalAddr raddr 1 0) (hrx : r ≠ kx) :
    ∀ (m i : Nat) (P : List Allocation) (ys : List Int) (B16 B25 B27 : List (AbstractByte BasicProvenance)) (J4 : List Allocation)
      (acc : List Access) (c : Nat), i + m = h → (∀ x ∈ ys, I32 x) → P[kx]? = some (arrA ys ax kd) → LocalAddr ax 4 (4 * ys.length) →
      4 * ys.length ≤ 9223372036854775807 → lo + n ≤ ys.length → B16.length = 8 → B25.length = 16 → B27.length = 16 → Dead J4 →
      RetSlot P r raddr 0 1 →
      Reaches o (CallExit prog gp fp vp (P.set kx (arrA (revFrom lo n i m ys) ax kd)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (revHead prog gp fp vp ns P a kx (ax + 4 * lo) n h i B16 B25 B27 J1 J2 J3 J4 acc cf callers nb ub r raddr out c) := by
  intro m
  induction m with
  | zero =>
    intro i P ys B16 B25 B27 J4 acc c hi hys hX hax hsz hlo l16 l25 l27 d4 hslot
    rw [revFrom, List.set_of_getElem?_eq hX]
    exact rev_exit o prog gp fp vp ns hb hp P a ha ys hys kx ax kd hX hax hsz lo n h i hh hlo B16 B25 B27 l16 l25 l27 J1 J2 J3 J4 d1 d2 d3 d4
      acc cf callers nb ub r raddr out c hslot hr hrx (by omega)
  | succ m ih =>
    intro i P ys B16 B25 B27 J4 acc c hi hys hX hax hsz hlo l16 l25 l27 d4 hslot
    refine Reaches.bind (rev_round o prog gp fp vp ns hb hp P a ha ys hys kx ax kd hX hax hsz lo n h i hh hlo B16 B25 B27 l16 l25 l27
      J1 J2 J3 J4 d1 d2 d3 d4 acc cf callers nb ub r raddr out c (by omega)) ?_
    rintro m' ⟨B16', B25', B27', J4', acc', c', l16', l25', l27', d4', rfl⟩
    have hkx := List.lt_length_of_getElem?_some hX
    have := ih (i + 1) (P.set kx (arrA (swapAt ys (lo + i) (lo + (n - 1 - i))) ax kd)) (swapAt ys (lo + i) (lo + (n - 1 - i))) B16' B25' B27' J4' acc' c'
      (by omega) (swapAt_i32 (by omega) (by omega) hys) (by rw [List.getElem?_set_self hkx]) (by rw [swapAt_length]; exact hax)
      (by rw [swapAt_length]; exact hsz) (by rw [swapAt_length]; exact hlo) l16' l25' l27' d4' ?_
    · rw [List.set_set] at this
      exact this
    · unfold RetSlot at hslot ⊢
      rw [List.getElem?_set_ne (Ne.symm hrx)]
      exact hslot

theorem split_here {α : Type} (x : α) (l : List α) : x :: l = [] ++ x :: l := rfl
theorem split_cons {α : Type} {x y : α} {l m n : List α} (h : l = m ++ y :: n) : x :: l = (x :: m) ++ y :: n := by rw [h]; rfl
theorem split_app {α : Type} {y : α} {k l m n : List α} (h : l = m ++ y :: n) : k ++ l = (k ++ m) ++ y :: n := by rw [h, List.append_assoc]

/-- `rev_loop` at round 0, for the executor's state: `T` is what comes after the first nine locals, with the locals 4, 7 and 10 in it. -/
theorem rev_enter (ns : Reverse.Names) (hb : Reverse.Body prog ns) (hp : Reverse.Ptrs fp ns)
    {x0 x1 a6 a11 a16 a17 a25 a27 a2 a4 a7 a10 : Int} (ha : (RevAddrs.mk x0 x1 a6 a11 a16 a17 a25 a27 a2 a4 a7 a10).Ok)
    (P : List Allocation) (xs : List Int) (hxs : ∀ x ∈ xs, I32 x) (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hX : P[kx]? = some (arrA xs ax kd)) (hax : LocalAddr ax 4 (4 * xs.length)) (hsz : 4 * xs.length ≤ 9223372036854775807)
    (lo n : Nat) (hlo : lo + n ≤ xs.length)
    {T R1 R2 J1 J2 J3 J4 : List Allocation} {i4 i7 i10 : Nat}
    (e1 : T = J1 ++ ⟨u64Bytes (n / 2 : Nat), a4, 8, .Stack, true, ()⟩ :: R1)
    (e2 : R1 = J2 ++ ⟨u64Bytes 0 ++ u64Bytes (n / 2 : Nat), a7, 8, .Stack, true, ()⟩ :: R2)
    (e3 : R2 = J3 ++ ⟨u64Bytes 0 ++ u64Bytes (n / 2 : Nat), a10, 8, .Stack, true, ()⟩ :: J4)
    (d1 : Dead J1) (d2 : Dead J2) (d3 : Dead J3) (d4 : Dead J4)
    (f4 : i4 = P.length + (J1.length + 9)) (f7 : i7 = P.length + (J1.length + (J2.length + 1) + 9))
    (f10 : i10 = P.length + (J1.length + (J2.length + (J3.length + 1) + 1) + 9))
    (B16 B25 B27 : List (AbstractByte BasicProvenance)) (l16 : B16.length = 8) (l25 : B25.length = 16) (l27 : B27.length = 16)
    (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (r : Nat) (raddr : Int) (out : String) (c : Nat) (hr : LocalAddr raddr 1 0) (hrx : r ≠ kx) (hslot : RetSlot P r raddr 0 1) :
    Reaches o (CallExit prog gp fp vp (P.set kx (arrA (revAt xs lo n) ax kd)) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ ⟨#[], x0, 1, .Stack, true, ()⟩ :: ⟨(ptrBytes kx (ax + 4 * lo)).toArray ++ u64Bytes n, x1, 8, .Stack, true, ()⟩ ::
          ⟨#[.Init 0 none], a6, 1, .Stack, true, ()⟩ :: ⟨#[], a11, 1, .Stack, true, ()⟩ :: ⟨B16.toArray, a16, 8, .Stack, true, ()⟩ ::
          ⟨#[], a17, 1, .Stack, true, ()⟩ :: ⟨B25.toArray, a25, 8, .Stack, true, ()⟩ :: ⟨B27.toArray, a27, 8, .Stack, true, ()⟩ ::
          ⟨u64Bytes n, a2, 8, .Stack, true, ()⟩ :: T) acc
        ({ func := Reverse.translation_reverse ns
           locals := [(⟨0⟩, ⟨x0, some (⟨P.length⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨P.length + 1⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨P.length + 2⟩, ())⟩),
             (⟨11⟩, ⟨a11, some (⟨P.length + 3⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨P.length + 4⟩, ())⟩), (⟨17⟩, ⟨a17, some (⟨P.length + 5⟩, ())⟩),
             (⟨25⟩, ⟨a25, some (⟨P.length + 6⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨P.length + 7⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨P.length + 8⟩, ())⟩),
             (⟨4⟩, ⟨a4, some (⟨i4⟩, ())⟩), (⟨7⟩, ⟨a7, some (⟨i7⟩, ())⟩), (⟨10⟩, ⟨a10, some (⟨i10⟩, ())⟩)]
           stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
           next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  subst e3 e2 e1 f4 f7 f10
  exact rev_loop o prog gp fp vp ns hb hp _ ha kx ax kd lo n (n / 2) (by omega) J1 J2 J3 d1 d2 d3 cf callers nb ub r raddr out hr hrx
    (n / 2) 0 P xs B16 B25 B27 J4 acc c (by omega) hxs hX hax hsz hlo l16 l25 l27 d4 hslot
end

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **Summary of `reverse(a)`**, `a` the `n` elements from `lo` on of the array `xs`. -/
theorem reverse_summary (ns : Reverse.Names) (hb : Reverse.Body prog ns) (hp : Reverse.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I32 x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (lo n : Nat),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 16 →
      pre[kx]? = some (arrA xs ax kd) → LocalAddr ax 4 (4 * xs.length) → 4 * xs.length ≤ 9223372036854775807 →
      lo + n ≤ xs.length → r ≠ kx →
      Reaches o (CallExit prog gp fp vp (pre.set kx (arrA (revAt xs lo n) ax kd)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + 4 * lo)).toArray ++ u64Bytes n, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Reverse.translation_reverse ns) 12 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd lo n hk hslot hr h0 h1 hX hax hsz hlo hrx
  subst hk
  have hb0 := hb; have hp0 := hp
  minirust_open hb hp
  minirust_only [Reverse.translation_reverse]
  simp only [rc0, rc1, rc2, rc3, rc4, rc5] at *
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hS := sliceRef_arr hX hax hsz hlo
  have hlen := i32Data_length xs
  have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceLen_summary o prog gp fp vp ns.SliceLen _ _ _ h_SliceLen p_SliceLen rfl (by decide) (by unfold ElemAlign; decide)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (some (kx, ax + 4 * lo)) n n
  have sI := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' g1 g2 g3 g4 g5 =>
    rangeIntoIter_summary o prog gp fp vp ns.IterIntoIter h_IterIntoIter p_IterIntoIter
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' 0 ((n : Int) / 2) g1 g2 g3 g4 g5 (by omega) (by omega) (by omega) (by omega)
  minirust_facts
  simp only [vecPtr, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at sL sI
  simp only [soloMachine, callFrame1, arrA, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at *
  minirust_walk_at [SliceLen.slice_len] sL entering 2
  minirust_walk_at [IterIntoIter.Range_into_iter] sI entering 2
  minirust_walk_to_block 4 0
  have L := @rev_enter o prog gp fp vp ns hb0 hp0
  have q1 : ((n : Int) / 2).toNat = n / 2 := by omega
  simp only [soloMachine, arrA, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast, q1] at L ⊢
  apply L ?ha pre xs hxs kx ax kd hX hax hsz lo n hlo (hr := hr) (hrx := hrx) (hslot := hslot)
  case e1 => repeat first | exact split_here _ _ | apply split_cons | apply split_app
  case e2 => repeat first | exact split_here _ _ | apply split_cons | apply split_app
  case e3 => repeat first | exact split_here _ _ | apply split_cons | apply split_app
  case ha => constructor <;> first | assumption | (dsimp only; unfold LocalAddr; refine ⟨?_, ?_, ?_⟩ <;> omega)
  case l16 => rfl
  case l25 => rfl
  case l27 => rfl
  case d1 => unfold Dead; minirust_junk_parts
  case d2 => unfold Dead; minirust_junk_parts
  case d3 => unfold Dead; minirust_junk_parts
  case d4 => unfold Dead; minirust_junk_parts
  case f4 => simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  case f7 => simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  case f10 => simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
end
minirust_generic_library Rot from "program.json" fn 3 uses SliceLen, SliceIndexMutRangeTo, SliceIndexMutRangeFrom, Reverse

theorem tc0 : Rot.c0 = .Int ⟨.Signed, 4⟩ := rfl
theorem tc1 : Rot.c1 = 4 := rfl
theorem tc2 : Rot.c2 = 4 := rfl
theorem tc3 : Rot.c3 = .Int ⟨.Signed, 4⟩ := rfl
theorem tc4 : Rot.c4 = 4 := rfl
theorem tc5 : Rot.c5 = 4 := rfl
theorem tc6 : Rot.c6 = 4 := rfl
theorem tc7 : Rot.c7 = .Int ⟨.Signed, 4⟩ := rfl
theorem tc8 : Rot.c8 = 4 := rfl
theorem tc9 : Rot.c9 = 4 := rfl
theorem tc10 : Rot.c10 = 4 := rfl

/-- With nothing or everything to rotate, the array stays. -/
theorem rotL_id (xs : List Int) (p : Nat) (h : p = 0 ∨ p = xs.length) : rotL xs p = xs := by
  apply List.ext_getElem (rotL_length xs p)
  intro k h1 h2
  have g := rotL_get xs p k (by omega) h2
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at g
  rw [g]
  rcases h with rfl | rfl
  · rw [ite_eq_left (by omega), Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  · rw [ite_eq_right (by omega), Nat.sub_self, Nat.sub_zero, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- `rotate` with `p = 0`: only the length is read. -/
theorem rot_zero (ns : Rot.Names) (hb : Rot.Body prog ns) (hp : Rot.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I32 x)
    (pre : List Allocation) (r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Nat)
    (hslot : RetSlot pre r raddr 8 8) (hr : LocalAddr raddr 8 8) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 16) (h2 : LocalAddr x2 8 8)
    (hX : pre[kx]? = some (arrA xs ax kd)) (hax : LocalAddr ax 4 (4 * xs.length)) (hsz : 4 * xs.length ≤ 9223372036854775807)
    (hrx : r ≠ kx) (hp0 : p = 0) :
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes ((xs.length : Int) - p)) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx ax).toArray ++ u64Bytes xs.length, x1, 8, .Stack, true, ()⟩,
                 ⟨u64Bytes p, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Rot.translation_rotate ns) 14 pre.length x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  minirust_only [Rot.translation_rotate]
  simp only [tc0, tc1, tc2, tc3, tc4, tc5, tc6, tc7, tc8, tc9, tc10] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hkx := List.lt_length_of_getElem?_some hX
  have e0 : ax + 4 * ((0 : Nat) : Int) = ax := by omega
  have hS := sliceRef_arr (lo := 0) (n := xs.length) hX hax hsz (by omega)
  rw [e0] at hS
  have hlen := i32Data_length xs
  have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceLen_summary o prog gp fp vp ns.SliceLen _ _ _ h_SliceLen p_SliceLen rfl (by decide) (by unfold ElemAlign; decide)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (some (kx, ax)) xs.length xs.length
  minirust_facts
  simp only [vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast, Int.add_zero] at sL
  simp only [soloMachine, callFrame2, arrA, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at *
  minirust_walk_at [SliceLen.slice_len] sL entering 2
  minirust_walk_to []
  minirust_return_any

/-- `rotate` with `p = a.len()`. -/
theorem rot_full (ns : Rot.Names) (hb : Rot.Body prog ns) (hp : Rot.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I32 x)
    (pre : List Allocation) (r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Nat)
    (hslot : RetSlot pre r raddr 8 8) (hr : LocalAddr raddr 8 8) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 16) (h2 : LocalAddr x2 8 8)
    (hX : pre[kx]? = some (arrA xs ax kd)) (hax : LocalAddr ax 4 (4 * xs.length)) (hsz : 4 * xs.length ≤ 9223372036854775807)
    (hrx : r ≠ kx) (hp0 : p = xs.length) (hpos : 0 < xs.length) :
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes ((xs.length : Int) - p)) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx ax).toArray ++ u64Bytes xs.length, x1, 8, .Stack, true, ()⟩,
                 ⟨u64Bytes p, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Rot.translation_rotate ns) 14 pre.length x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  minirust_only [Rot.translation_rotate]
  simp only [tc0, tc1, tc2, tc3, tc4, tc5, tc6, tc7, tc8, tc9, tc10] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hkx := List.lt_length_of_getElem?_some hX
  have e0 : ax + 4 * ((0 : Nat) : Int) = ax := by omega
  have hS := sliceRef_arr (lo := 0) (n := xs.length) hX hax hsz (by omega)
  rw [e0] at hS
  have hlen := i32Data_length xs
  have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceLen_summary o prog gp fp vp ns.SliceLen _ _ _ h_SliceLen p_SliceLen rfl (by decide) (by unfold ElemAlign; decide)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (some (kx, ax)) xs.length xs.length
  minirust_facts
  simp only [vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast, Int.add_zero] at sL
  simp only [soloMachine, callFrame2, arrA, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at *
  minirust_walk_at [SliceLen.slice_len] sL entering 2
  minirust_walk_to []
  minirust_return_any

end
section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- `rotate` with `0 < p < a.len()`: three calls of `reverse`. -/
theorem rot_mid (ns : Rot.Names) (hb : Rot.Body prog ns) (hp : Rot.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I32 x)
    (pre : List Allocation) (r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Nat)
    (hslot : RetSlot pre r raddr 8 8) (hr : LocalAddr raddr 8 8) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 16) (h2 : LocalAddr x2 8 8)
    (hX : pre[kx]? = some (arrA xs ax kd)) (hax : LocalAddr ax 4 (4 * xs.length)) (hsz : 4 * xs.length ≤ 9223372036854775807)
    (hrx : r ≠ kx) (hp0 : 0 < p) (hpn : p < xs.length) :
    Reaches o (CallExit prog gp fp vp (pre.set kx (arrA (rotL xs p) ax kd)) r raddr 8 (u64Bytes ((xs.length : Int) - p)) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx ax).toArray ++ u64Bytes xs.length, x1, 8, .Stack, true, ()⟩,
                 ⟨u64Bytes p, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Rot.translation_rotate ns) 14 pre.length x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  minirust_only [Rot.translation_rotate]
  simp only [tc0, tc1, tc2, tc3, tc4, tc5, tc6, tc7, tc8, tc9, tc10] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hkx := List.lt_length_of_getElem?_some hX
  have e0 : ax + 4 * ((0 : Nat) : Int) = ax := by omega
  have hS := sliceRef_arr (lo := 0) (n := xs.length) hX hax hsz (by omega)
  rw [e0] at hS
  have hlen := i32Data_length xs
  have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceLen_summary o prog gp fp vp ns.SliceLen _ _ _ h_SliceLen p_SliceLen rfl (by decide) (by unfold ElemAlign; decide)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (some (kx, ax)) xs.length xs.length
  have la : (revAt xs 0 p).length = xs.length := revAt_length ..
  have lb : (revAt (revAt xs 0 p) p (xs.length - p)).length = xs.length := by rw [revAt_length, la]
  have ea : ((xs.length - p : Nat) : Int) = (xs.length : Int) - p := by omega
  have ia : ∀ x ∈ revAt xs 0 p, I32 x := revFrom_i32 _ _ _ _ _ (by omega) (by omega) hxs
  have ib : ∀ x ∈ revAt (revAt xs 0 p) p (xs.length - p), I32 x := revFrom_i32 _ _ _ _ _ (by omega) (by omega) ia
  -- `&mut a[..p]`
  have sA := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' g1 g2 g3 g4 g5 g6
      (hX' : pre'[kx]? = some (arrA xs ax kd)) (hr' : kx ≠ r'') =>
    sliceIndexMutRangeTo_summary o prog gp fp vp ns.SliceIndexMutRangeTo _ _ _ h_SliceIndexMutRangeTo p_SliceIndexMutRangeTo rfl (by decide) (by decide)
      (by unfold ElemAlign; decide) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (some (kx, ax)) xs.length xs.length p
      g1 g2 g3 g4 g5 g6 rfl (e0 ▸ sliceRef_arr (lo := 0) (n := xs.length) hX' hax hsz (by omega)) (fun _ _ h => by cases h; exact hr') (by omega) (by omega)
  have sV1 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' g1 g2 g3 g4 g5 g6 g7 =>
    reverse_summary o prog gp fp vp ns.Reverse h_Reverse p_Reverse xs hxs
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd 0 p g1 g2 g3 g4 g5 g6 hax hsz (by omega) g7
  -- `&mut a[p..]`
  have sB := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' g1 g2 g3 g4 g5 g6
      (hX' : pre'[kx]? = some (arrA (revAt xs 0 p) ax kd)) (hr' : kx ≠ r'') =>
    sliceIndexMutRangeFrom_summary o prog gp fp vp ns.SliceIndexMutRangeFrom _ _ _ h_SliceIndexMutRangeFrom p_SliceIndexMutRangeFrom rfl (by decide) (by decide)
      (by unfold ElemAlign; decide) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (some (kx, ax)) xs.length xs.length p
      g1 g2 g3 g4 g5 g6 rfl (e0 ▸ sliceRef_arr (lo := 0) (n := xs.length) hX' (by rw [la]; exact hax) (by rw [la]; exact hsz) (by omega))
      (fun _ _ h => by cases h; exact hr') (by omega) (by omega)
  have sV2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' g1 g2 g3 g4 g5 g6 g7 =>
    reverse_summary o prog gp fp vp ns.Reverse h_Reverse p_Reverse (revAt xs 0 p) ia
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd p (xs.length - p) g1 g2 g3 g4 g5 g6
      (by rw [la]; exact hax) (by rw [la]; exact hsz) (by omega) g7
  have sV3 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' g1 g2 g3 g4 g5 g6 g7 =>
    reverse_summary o prog gp fp vp ns.Reverse h_Reverse p_Reverse (revAt (revAt xs 0 p) p (xs.length - p)) ib
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd 0 xs.length g1 g2 g3 g4 g5 g6
      (by rw [lb]; exact hax) (by rw [lb]; exact hsz) (by omega) g7
  simp only [e0, ea] at sV1 sV2 sV3
  rw [rotL]
  generalize revAt (revAt (revAt xs 0 p) p (xs.length - p)) 0 xs.length = y3 at sV3 ⊢
  generalize revAt (revAt xs 0 p) p (xs.length - p) = y2 at sV2 sV3 lb ib
  generalize revAt xs 0 p = y1 at sV1 sB sV2 la ia
  have hlen1 := i32Data_length y1
  have hlen2 := i32Data_length y2
  have hlen3 := i32Data_length y3
  minirust_facts
  simp only [vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast, Int.add_zero] at sL sA sB sV1 sV2 sV3
  simp only [soloMachine, callFrame1, callFrame2, arrA, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at *
  minirust_walk_at [SliceLen.slice_len] sL entering 2
  minirust_walk_at [SliceIndexMutRangeTo.index_index_mut] sA entering 3
  minirust_walk_at [Reverse.translation_reverse] sV1 entering 2
  minirust_walk_at [SliceIndexMutRangeFrom.index_index_mut] sB entering 3
  minirust_walk_at [Reverse.translation_reverse] sV2 entering 2
  minirust_walk_at [Reverse.translation_reverse] sV3 entering 2
  minirust_walk_to []
  minirust_return_any

end
section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **Summary of `rotate(a, p)`**, `a` the whole array `xs`. -/
theorem rotate_summary (ns : Rot.Names) (hb : Rot.Body prog ns) (hp : Rot.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I32 x)
    (pre : List Allocation) (r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Nat)
    (hslot : RetSlot pre r raddr 8 8) (hr : LocalAddr raddr 8 8) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 16) (h2 : LocalAddr x2 8 8)
    (hX : pre[kx]? = some (arrA xs ax kd)) (hax : LocalAddr ax 4 (4 * xs.length)) (hsz : 4 * xs.length ≤ 9223372036854775807)
    (hrx : r ≠ kx) (hpn : p ≤ xs.length) :
    Reaches o (CallExit prog gp fp vp (pre.set kx (arrA (rotL xs p) ax kd)) r raddr 8 (u64Bytes ((xs.length : Int) - p)) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx ax).toArray ++ u64Bytes xs.length, x1, 8, .Stack, true, ()⟩,
                 ⟨u64Bytes p, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Rot.translation_rotate ns) 14 pre.length x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  by_cases hz : p = 0 ∨ p = xs.length
  · rw [rotL_id xs p hz, List.set_of_getElem?_eq hX]
    by_cases h : p = 0
    · exact rot_zero o prog gp fp vp ns hb hp xs hxs pre r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd p hslot hr h0 h1 h2 hX hax hsz hrx h
    · exact rot_full o prog gp fp vp ns hb hp xs hxs pre r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd p hslot hr h0 h1 h2 hX hax hsz hrx (by omega) (by omega)
  · exact rot_mid o prog gp fp vp ns hb hp xs hxs pre r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd p hslot hr h0 h1 h2 hX hax hsz hrx (by omega) (by omega)
end

/-! ## The entry function on the adapter's arguments -/

open MiniRust.Entry VG.Rust Problems.ACSL0036 Problems.ACSL0036.rust

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is Rot

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter Problems.ACSL0036.problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, Problems.ACSL0036.problem.sig⟩

abbrev i32T : Ty := .Int ⟨.Signed, 4⟩
abbrev usizeT : Ty := .Int ⟨.Unsigned, 8⟩
abbrev ptS : PointeeInfo := { layout := .Slice 4 4, inhabited := true, freeze := true, unpin := true, unsafe_cells := .Slice [] }
abbrev sliceT : Ty := .Ptr (.Ref .Mutable ptS)
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, sliceT), (⟨2⟩, usizeT)]
abbrev fe : Function := Rot.translation_rotate program.Rot_names

/-- The arguments as the adapter passes them. -/
abbrev es (xs : List Int) (p : Nat) : List SliceSpec := [.slice .i32 xs true, .scalar (.int p)]

theorem facts : EntryFacts program impl.prog.types.entry fe usizeT lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem setup (a : Array Int) (p : Nat) (hf : ∀ i ∈ a.toList, IntTy.i32.Fits i) (hp : IntTy.usize.Fits p) (hs : 4 * a.toList.length ≤ 9223372036854775807) :
    EntrySetup impl (a, p) (es a.toList p) fe usizeT lts { ty := usizeT } where
  facts := facts
  args_len := rfl
  tys_len := rfl
  es_len := rfl
  args_match := by
    intro j q v e s hq hv he hs
    match j with
    | 0 =>
      obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, rfl, rfl, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩
    | 1 =>
      obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩
    | j + 2 => simp [impl, binding] at hq
  locals := .cons (⟨_, _, rfl, rfl, rfl⟩) (.cons (Or.inl ⟨_, (p : Int), rfl, rfl, IntTy.fits_mr .usize p hp⟩) .nil)
  fits := by
    simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hf, trivial⟩
  size := by
    show (4 * (a.toList.map VG.Val.int).length + (0 + 0) : Nat) ≤ 2 ^ 63 - 1
    rw [List.length_map]; omega
  delivery := rfl
  ret_info := rfl
  ret_ty := rfl

theorem revAt_i32 (xs : List Int) (lo n : Nat) (h : lo + n ≤ xs.length) (hx : ∀ x ∈ xs, I32 x) : ∀ x ∈ revAt xs lo n, I32 x :=
  revFrom_i32 _ _ _ _ _ (by omega) h hx

theorem rotL_i32 (xs : List Int) (p : Nat) (hx : ∀ x ∈ xs, I32 x) (hp : p ≤ xs.length) : ∀ x ∈ rotL xs p, I32 x :=
  revAt_i32 _ _ _ (by simp only [revAt_length]; omega) (revAt_i32 _ _ _ (by simp only [revAt_length]; omega) (revAt_i32 _ _ _ (by omega) hx))

theorem encodeInt_i32 {x : Int} (h : I32 x) : encodeInt (P := BasicProvenance) ⟨.Signed, 4⟩ x = .ok (i32Bytes x).toList := by
  have hb : Int.inBounds x Signedness.Signed 4 = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]; rw [I32_iff] at h
    simp only [show (4 : Nat) ≠ 0 by decide, ite_false, Size.bits, Nat.reduceMul, Int.reducePow, Int.reduceDiv, Int.reduceNeg, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have e : ((x % 4294967296).toNat / 16777216) % 256 = (x % 4294967296).toNat / 16777216 := by omega
  simp only [encodeInt, Endianness.encode, T, x86_64, hb, Bool.not_true, Bool.false_eq_true, ite_false, unwrapOr, Size.bits, List.range_succ,
    List.range_zero, List.nil_append, List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, Nat.shiftRight_eq_div_pow]
  simp only [i32Bytes, UInt8.ofNat_mod256, Nat.reduceMul, Nat.reducePow, Nat.div_one, pure_bind]
  rfl

/-- The bytes of an array of `i32`. -/
theorem encode_i32s (ys : List Int) (h : ∀ y ∈ ys, I32 y) :
    (Ty.Array i32T ys.length).encode (P := BasicProvenance) (.Tuple (ys.map .Int)) = .ok (i32Data ys) := by
  rw [encode_intArray_eq]
  have e : (ys.map (Value.Int (Provenance := BasicProvenance))).mapM (fun value => do
      let bytes ← (i32T).encode value
      if (bytes.length != 4) = true then do
          specPanic "encode of Type::Array: wrong element size"
          pure bytes
        else pure bytes) = (.ok (ys.map fun y => (i32Bytes y).toList) : Result (List (List (AbstractByte BasicProvenance)))) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hy : (i32T).encode (P := BasicProvenance) (.Int y) = .ok (i32Bytes y).toList := by
        simpa only [Ty.encode] using encodeInt_i32 (h y List.mem_cons_self)
      rw [List.map_cons, List.mapM_cons, ih fun z hz => h z (List.mem_cons_of_mem _ hz), hy]
      rfl
  simp only at e ⊢
  rw [e]
  rfl

/-- What `rotate` leaves: the result, and the array in its cell. -/
def Post (xs : List Int) (p : Nat) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (_ : Nat)
    (junk : List Allocation) : Prop :=
  v = .Int ((xs.length : Int) - p) ∧ (∃ al, cells[0]? = some al ∧ IntsAt ⟨.Signed, 4⟩ (rotL xs p) (ps.getD 0 default) al) ∧ ∀ al ∈ junk, al.live = false

theorem rotate_entry (xs : List Int) (p : Nat) (hxs : ∀ x ∈ xs, I32 x) (hs : 4 * xs.length ≤ 9223372036854775807) (hp : p ≤ xs.length) :
    EntrySummaryH program fe usizeT lts (sliceImage (es xs p)) (Post xs p) := by
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xsl nb ub A hfn _ hcells hA hAl hret h0 hxsl
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xsl = [x1, x2] ∧ Init.AddrFit 16 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxsl with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  obtain ⟨a, rfl, fa⟩ : ∃ a, addrs = [a] ∧ Init.AddrFit (cellSize (.Array i32T xs.length)) (cellAlign (.Array i32T xs.length)) a := by
    rcases hcells with _ | ⟨h1, h⟩
    cases h
    exact ⟨_, rfl, h1⟩
  rw [cellSize_intArray, cellAlign_intArray] at fa
  have fa : LocalAddr a 4 (4 * xs.length) := AddrFit.bounds fa
  have hv : (sliceImage (es xs p)).contents (cellPtrs pre.length [a]) = [.Tuple (xs.map .Int)] := by
    simp only [sliceImage, specCells, List.map_cons, List.map_nil, PV.toValue, toValueL_int]
  have hA' : A = pre ++ [arrA xs a .Heap] := by
    rw [hA]
    simp only [imageCells, hv]
    show pre ++ [filledAlloc ⟨.Array i32T xs.length, .Heap, pre.length, a, _, encBytes (.Array i32T xs.length) (.Tuple (xs.map .Int))⟩] = _
    simp only [filledAlloc, encBytes, encode_i32s xs hxs, cellAlign_intArray]
    rfl
  have hB := program.Rot_body
  have hsum := rotate_summary o program gp fp vp program.Rot_names hB (Rot.ptrs_of_fns hB hfn) xs hxs
    (A ++ [⟨Array.replicate 8 .Uninit, raddr, 8, .Stack, true, ()⟩]) A.length raddr x0 x1 x2 acc cf callers nb ub ch out pre.length a .Heap p
    (by simp [RetSlot]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1) (AddrFit.bounds f2)
    (by rw [hA', List.append_assoc]; simp) fa hs (by rw [hA']; simp) hp
  have hm : argLocals lts [x1, x2] ((sliceImage (es xs p)).args (cellPtrs pre.length [a])) =
      [⟨(ptrBytes pre.length a).toArray ++ u64Bytes xs.length, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes p, x2, 8, .Stack, true, ()⟩] := by
    obtain ⟨-, g1, g2⟩ := fa
    have e1 : (sliceImage (es xs p)).args (cellPtrs pre.length [a]) = [.Ptr ⟨⟨a, some (⟨pre.length⟩, ())⟩, some (.ElementCount xs.length)⟩, .Int p] := rfl
    have e2 := encode_slicePtr (mu := .Mutable) (pt := ptS) (es := 4) (al := 4) rfl (k := pre.length) (a := a) (m := xs.length) (by omega) (by omega) (by omega)
    have e3 : (usizeT).encode (P := BasicProvenance) (.Int p) = .ok (u64Bytes p).toList := by
      simpa only [Ty.encode] using encodeInt_u64 (by omega) (by omega)
    rw [e1]
    simp only [argLocals, encBytes, e2, e3]
    rfl
  rw [hm]
  have hL : (A ++ [(⟨Array.replicate 8 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).length = A.length + 1 := by simp
  rw [hL] at hsum
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨junk, acc', c', hj, rfl⟩
  have hys := rotL_i32 xs p hxs hp
  have hyl := rotL_length xs p
  refine ⟨.Int ((xs.length : Int) - p), (u64Bytes ((xs.length : Int) - p)).toList, pre ++ [arrA (rotL xs p) a .Heap], junk, acc', out, c',
    by rw [hA']; simp, fun i hi => by rw [hA', List.getElem?_append_left hi, List.getElem?_append_left hi],
    ⟨rfl, ⟨arrA (rotL xs p) a .Heap, by simp, rfl, rfl, ?_, i32Data (rotL xs p), encode_i32s _ hys, rfl⟩, fun a ha => (hj a ha).1⟩, ?_, ?_⟩
  · show (a % ((4 : Nat) : Int) == 0) = true
    exact beq_iff_eq.mpr fa.1
  · simpa only [Ty.encode] using encodeInt_u64 (by omega) (by omega)
  · have e : ((A ++ [(⟨Array.replicate 8 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).set pre.length (arrA (rotL xs p) a .Heap)).set A.length
        ⟨u64Bytes ((xs.length : Int) - p), raddr, 8, .Stack, true, ()⟩ =
        pre ++ [arrA (rotL xs p) a .Heap] ++ [⟨u64Bytes ((xs.length : Int) - p), raddr, 8, .Stack, true, ()⟩] := by
      rw [hA']; simp
    rw [e, List.append_assoc]
    rfl

/-! ## The specification -/

theorem spec_ok (a : Array Int) (p : Nat) (h : p ≤ a.toList.length) :
    Problems.ACSL0036.post a p (rotL a.toList p).toArray (a.toList.length - p) := by
  have hl := rotL_length a.toList p
  have hs : a.size = a.toList.length := rfl
  have g : ∀ (xs : List Int) (i : Int), Problems.ACSL.get xs.toArray i = xs[i.toNat]! := fun xs i => by simp [Problems.ACSL.get]
  have g' : ∀ i : Int, Problems.ACSL.get a i = a.toList[i.toNat]! := fun i => by rw [← g a.toList i, Array.toArray_toList]
  refine ⟨by simp only [Problems.ACSL.len, hs, List.size_toArray]; omega, by simp only [Problems.ACSL.len, hs]; omega, ?_, ?_⟩ <;> intro k k0 k1 <;>
    simp only [Problems.ACSL.len, hs] at k1 ⊢
  · rw [g', g, rotL_get _ _ _ h (by omega), ite_eq_right (by omega)]; congr 1; omega
  · rw [g', g, rotL_get _ _ _ h (by omega), ite_eq_left (by omega)]; congr 1; omega

theorem admits_param {P : VG.Problem} (i : VG.Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : VG.Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (true, b))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { shapes := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_left _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

theorem fits_all {o : Option Layout} : ∀ xs : List Int, Layout.admitsAll { shapes := false } o (.int .i32) (xs.map VG.Val.int) = true → ∀ x ∈ xs, IntTy.i32.Fits x
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.map_cons, Layout.admitsAll] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Layout.admits, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1
    · exact fits_all xs h2 y hy

theorem i32_of_fits {v : Int} (h : IntTy.i32.Fits v) : I32 v := by
  simp only [IntTy.Fits, IntTy.range] at h; rw [I32_iff]; omega

/-- **ACSL-0036**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨a, p⟩ hpre hadm
  have hp : p ≤ a.toList.length := by
    have : (p : Int) ≤ Problems.ACSL.len a := hpre
    simpa [Problems.ACSL.len] using this
  have hf : ∀ i ∈ a.toList, IntTy.i32.Fits i := by
    have h := admits_param impl (a, p) hadm (k := 0) rfl rfl rfl rfl
    have e : Layout.admits { shapes := false } none (.vec (.int .i32)) (.seq (a.toList.map VG.Val.int)) = true := h
    rw [Layout.admits] at e
    exact fits_all _ e
  have hu : IntTy.usize.Fits p := fits_of_admits impl (a, p) hadm (k := 1) rfl rfl rfl rfl
  have hs : 4 * a.toList.length ≤ 9223372036854775807 := by
    have h := hadm.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
    have h' : (4 * (a.toList.map VG.Val.int).length + (0 + 0) : Nat) ≤ 2 ^ 63 - 1 := h
    rw [List.length_map] at h'; omega
  have hx : ∀ x ∈ a.toList, I32 x := fun x h => i32_of_fits (hf x h)
  refine total_of_summary_int_slices impl (a, p) _ (setup a p hf hu hs).shared (by decide +kernel) .usize rfl (by decide)
    ((rotate_entry a.toList p hx hs hp).mono ?_)
  rintro ps v cells n junk ⟨rfl, hal, hj⟩
  have hr : ((a.toList.length : Int) - p) = ((a.toList.length - p : Nat) : Int) := by omega
  rw [hr]
  refine ⟨_, fun _ => .seq ((rotL a.toList p).map VG.Val.int), rfl, VG.Abstract.toVal_hasTy (α := Nat) _,
    ArgsOk.of_dead (fids := fun _ => []) ?_ hj [], ?_⟩
  · refine ⟨⟨rotL a.toList p, rfl, rotL_length _ _, hal⟩, fun q hq => ?_, trivial⟩
    cases hq; exact VG.Abstract.toVal_hasTy (α := Array Int) (rotL a.toList p).toArray
  · refine ⟨a.toList.length - p, ((rotL a.toList p).toArray, p), VG.Abstract.ofVal_toVal _,
      Problems.ACSL0036.problem.args.ofVals_toVals ((rotL a.toList p).toArray, p), ?_, spec_ok a p hp⟩
    intro j q hj' hm hobs _
    match j with
    | 0 => cases hj'; exact absurd hm (by decide)
    | 1 => exact absurd hobs (by decide)
    | j + 2 => simp [Problems.ACSL0036.problem] at hj'


end MiniRust.VGTest.ACSL0036
#print axioms MiniRust.VGTest.ACSL0036.correct
