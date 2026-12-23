import Problems.SB0030.Problem
import Problems.SB0030.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.VecIndex
import MiniRustLean.Library.VecDeref
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Frontend.Elab

/-! SB-0030's `Impl.Correct` for `rust/sort_three.rs` (a test of the proof tools, as `vg-tests/CL0159/Proof.lean`, which says how to
check it): three elements of a `Vec<i64>` in the order of their indices' arguments, by three calls of a function that exchanges two of
them with `slice::swap`. No loop; the `Vec` goes through the calls by value, its buffer stays where it is. -/

namespace MiniRust.VGTest.SB0030
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SB0030 Problems.SB0030.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library SortTwo from "program.json" fn 5 uses VecIndex, VecDerefMut, SliceSwap leaving 4
minirust_generic_library SortThree from "program.json" fn 3 uses SortTwo

abbrev i64T : Ty := .Int ⟨.Signed, 8⟩

/-- `xs` with the elements `i` and `j` exchanged. -/
def swapAt (xs : List Int) (i j : Nat) : List Int := (xs.set i xs[j]!).set j xs[i]!

/-- What `sort_two` computes. -/
def sort2 (xs : List Int) (i j : Nat) : List Int := if xs[j]! < xs[i]! then swapAt xs i j else xs

theorem sort2_length (xs : List Int) (i j : Nat) : (sort2 xs i j).length = xs.length := by
  unfold sort2 swapAt; split <;> simp

/-- What `sort_three` computes. -/
def sort3 (xs : List Int) (i j k : Nat) : List Int := sort2 (sort2 (sort2 xs i j) j k) i j

theorem sort3_length (xs : List Int) (i j k : Nat) : (sort3 xs i j k).length = xs.length := by simp only [sort3, sort2_length]

theorem sort2_i64 {xs : List Int} {i j : Nat} (h : ∀ x ∈ xs, I64 x) (hi : i < xs.length) (hj : j < xs.length) : ∀ x ∈ sort2 xs i j, I64 x := by
  have h1 : xs[i]! = xs[i] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have h2 : xs[j]! = xs[j] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  unfold sort2 swapAt; split
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact h x hx
      · rw [h2]; exact h _ (List.getElem_mem hj)
    · rw [h1]; exact h _ (List.getElem_mem hi)
  · exact h

theorem sort3_i64 {xs : List Int} {i j k : Nat} (h : ∀ x ∈ xs, I64 x) (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length) :
    ∀ x ∈ sort3 xs i j k, I64 x :=
  sort2_i64 (sort2_i64 (sort2_i64 h hi hj) (by rwa [sort2_length]) (by rwa [sort2_length])) (by rwa [sort2_length, sort2_length]) (by rwa [sort2_length, sort2_length])

/-- A `Vec`'s buffer after a store of as many bytes. -/
theorem buf_upd {A : List Allocation} {kb cap : Nat} {ab : Int} {d d' : Bytes} (h : VecBuf 8 8 A cap (some (kb, ab)) d) (hl : d'.length = d.length) :
    VecBuf 8 8 (A.set kb ⟨d'.toArray, ab, 8, .Heap, true, ()⟩) cap (some (kb, ab)) d' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, by simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h3).1], by rw [hl]; exact h4, by rw [hl, h5]⟩

/-! ## The bytes of a `Vec<i64>`'s buffer: the elements, then the spare capacity -/

theorem buf_load {xs : List Int} {sp : Bytes} {m : Nat} (h : m < xs.length) :
    List.take 8 (List.drop (8 * m) (i64Data xs ++ sp)) = i64Bytes xs[m] := by
  have hl := i64Data_length xs
  have := i64Data_load xs m h
  rw [show ((m : Int) * 8).toNat = 8 * m by omega] at this
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), this]
  rfl

theorem i64Data_append (xs ys : List Int) : i64Data (xs ++ ys) = i64Data xs ++ i64Data ys := by
  simp only [i64Data, List.flatMap_append, List.map_append]

/-- The bytes `ds` moved over the element `m`. -/
theorem buf_set {xs : List Int} {sp : Bytes} {m : Nat} {v : Int} (h : m < xs.length) :
    (i64Data xs ++ sp).take (8 * m) ++ (i64Bytes v ++ (i64Data xs ++ sp).drop (8 * m + 8)) = i64Data (xs.set m v) ++ sp := by
  have e : xs = xs.take m ++ xs[m] :: xs.drop (m + 1) := by simp
  have hs : xs.set m v = xs.take m ++ v :: xs.drop (m + 1) := by rw [List.set_eq_take_append_cons_drop]; simp [h]
  have hA : (i64Data (xs.take m)).length = 8 * m := by rw [i64Data_length, List.length_take, Nat.min_eq_left (by omega)]
  rw [hs]
  conv => lhs; rw [e]
  simp only [i64Data_append, i64Data_cons, List.append_assoc]
  rw [List.take_left' hA, ← List.drop_drop, List.drop_left' hA, List.drop_left' (i64Bytes_length _)]

theorem swapBytes_buf {xs : List Int} {sp : Bytes} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    swapBytes (i64Data xs ++ sp) (0 + 8 * i) (0 + 8 * j) 8 = i64Data (swapAt xs i j) ++ sp := by
  have e1 : moveBytes (i64Data xs ++ sp) (8 * j) (8 * i) 8 = i64Data (xs.set i xs[j]) ++ sp := by
    unfold moveBytes; rw [buf_load hj, buf_set hi]
  unfold swapBytes
  rw [Nat.zero_add, Nat.zero_add, e1, buf_load hi, buf_set (by simpa using hj)]
  simp only [swapAt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

/-- **Summary of `sort_two(xs, i, j)`**: the `Vec`'s header comes back, its buffer holds `sort2 xs i j`. -/
theorem sort_two_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SortTwo.Names) (hb : SortTwo.Body prog ns) (hp : SortTwo.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I64 x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int) (cap : Nat) (sp : Bytes) (i j : Nat),
      pre.length = k → RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 24 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      VecBuf 8 8 pre cap (some (kb, ab)) (i64Data xs ++ sp) → kb ≠ r → i < xs.length → j < xs.length →
      Reaches o (CallExit prog gp fp vp (pre.set kb ⟨(i64Data (sort2 xs i j) ++ sp).toArray, ab, 8, .Heap, true, ()⟩) r raddr 8
          (vecHdr cap (ptrBytes kb ab) xs.length).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr cap (ptrBytes kb ab) xs.length).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes j, x3, 8, .Stack, true, ()⟩])
          acc ({ func := SortTwo.translation_sort_two ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨10⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kb ab cap sp i j hk hslot hr h0 h1 h2 h3 hB hkr hi hj
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl⟩ := hB
  have hnc : xs.length ≤ cap := by
    have := i64Data_length xs; simp only [List.length_append] at hdl; omega
  obtain ⟨hvi0, hvi1⟩ := (hxs _ (List.getElem_mem hi)).bounds
  obtain ⟨hvj0, hvj1⟩ := (hxs _ (List.getElem_mem hj)).bounds
  have Li := buf_load (sp := sp) hi
  have Lj := buf_load (sp := sp) hj
  have hSw := swapBytes_buf (sp := sp) hi hj
  have gi : xs[i]! = xs[i] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have gj : xs[j]! = xs[j] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hres : sort2 xs i j = if xs[j] < xs[i] then swapAt xs i j else xs := by rw [sort2, gi, gj]
  rw [hres]
  generalize hD : i64Data xs ++ sp = d at *
  generalize xs[i] = vi at *
  generalize xs[j] = vj at *
  generalize hn : xs.length = n at *
  rw [show 8 * i = (8 * (i : Int)).toNat by omega] at Li
  rw [show 8 * j = (8 * (j : Int)).toNat by omega] at Lj
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at Li Lj
  have hI := fun (m : Nat) (hm : m < n) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp ns.VecIndex i64T 8 8 h_VecIndex p_VecIndex rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack [] [] kb ab cap n m d
  have hM := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecDerefMut_summary o prog gp fp vp ns.VecDerefMut i64T 8 8 h_VecDerefMut p_VecDerefMut rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack [] [] (some (kb, ab)) cap n d
  have hS := fun pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' =>
    sliceSwap_summary o prog gp fp vp ns.SliceSwap i64T 8 8 _ h_SliceSwap p_SliceSwap rfl (by decide) (by decide) (.inr (.inr (.inr rfl))) (by decide) (by decide) (by simp [check_abi_compatibility])
      pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kb ab 8 .Heap d 0 n i j ab n i j
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, Nat.cast_ofNat] at hI hM hS ⊢
  have hbox : BoxAddr x1 24 := h1
  minirust_facts
  simp only [soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hI j (by omega)) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hI i (by omega)) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecDerefMut.Vec_deref_mut]
  · minirust_call2 hM entering 2
    simp only [soloMachine] at ⊢
    minirust_tidy
    minirust_steps_to [SliceSwap.slice_swap]
    minirust_call2 hS entering 4
    simp only [soloMachine] at ⊢
    minirust_tidy
    simp only [hSw] at ⊢
    repeat minirust_step
    minirust_return_any
  · minirust_return_any


/-- The buffer of a `Vec` in the caller's allocations, at a call. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine VecBuf.append ?_ _; assumption))

/-- **Summary of `sort_three(xs, i, j, k)`**: the `Vec`'s header comes back, its buffer holds `sort3 xs i j k`. -/
theorem sort_three_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SortThree.Names) (hb : SortThree.Body prog ns) (hp : SortThree.Ptrs fp ns) (xs : List Int) (hxs : ∀ x ∈ xs, I64 x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int) (cap : Nat) (sp : Bytes) (i j l : Nat),
      pre.length = k → RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 24 → LocalAddr x2 8 8 → LocalAddr x3 8 8 → LocalAddr x4 8 8 →
      VecBuf 8 8 pre cap (some (kb, ab)) (i64Data xs ++ sp) → kb ≠ r → i < xs.length → j < xs.length → l < xs.length →
      Reaches o (CallExit prog gp fp vp (pre.set kb ⟨(i64Data (sort3 xs i j l) ++ sp).toArray, ab, 8, .Heap, true, ()⟩) r raddr 8
          (vecHdr cap (ptrBytes kb ab) xs.length).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr cap (ptrBytes kb ab) xs.length).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes j, x3, 8, .Stack, true, ()⟩, ⟨u64Bytes l, x4, 8, .Stack, true, ()⟩])
          acc ({ func := SortThree.translation_sort_three ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
                   (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kb ab cap sp i j l hk hslot hr h0 h1 h2 h3 h4 hB hkr hi hj hl
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hcap : 8 * cap ≤ 9223372036854775807 := hB.2.1
  have hlen : (i64Data xs ++ sp).length = 8 * cap := hB.2.2.2.2
  simp only [List.length_append, i64Data_length] at hlen
  obtain ⟨hab1, hab2, hab3⟩ := hB.2.2.2.1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have l1 := sort2_length xs i j
  have m1 := sort2_i64 hxs hi hj
  have l2 := sort2_length (sort2 xs i j) j l
  have m2 := sort2_i64 (xs := sort2 xs i j) (i := j) (j := l) m1 (by omega) (by omega)
  have hB1 := buf_upd (d' := i64Data (sort2 xs i j) ++ sp) hB (by simp only [List.length_append, i64Data_length, l1])
  have hB2 := buf_upd (d' := i64Data (sort2 (sort2 xs i j) j l) ++ sp) hB1 (by simp only [List.length_append, i64Data_length, l2])
  rw [List.set_set] at hB2
  have S1 := fun pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' =>
    sort_two_summary o prog gp fp vp ns.SortTwo h_SortTwo p_SortTwo xs hxs pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kb ab cap sp i j
  have S2 := fun pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' =>
    sort_two_summary o prog gp fp vp ns.SortTwo h_SortTwo p_SortTwo _ m1 pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kb ab cap sp j l
  have S3 := fun pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' =>
    sort_two_summary o prog gp fp vp ns.SortTwo h_SortTwo p_SortTwo _ m2 pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kb ab cap sp i j
  rw [show sort3 xs i j l = sort2 (sort2 (sort2 xs i j) j l) i j from rfl]
  rw [l1] at S2 l2
  rw [l2] at S3
  clear hxs m1 m2 l1 l2
  generalize sort2 (sort2 (sort2 xs i j) j l) i j = zs at *
  generalize sort2 (sort2 xs i j) j l = ys2 at *
  generalize sort2 xs i j = ys1 at *
  generalize xs.length = n at *
  generalize i64Data xs ++ sp = d0 at *
  generalize i64Data ys1 ++ sp = d1 at *
  generalize i64Data ys2 ++ sp = d2 at *
  generalize i64Data zs ++ sp = d3 at *
  have hcn : n ≤ cap := by omega
  have c0 : (0 : Int) ≤ cap := by omega
  have c1 : (cap : Int) < 18446744073709551616 := by omega
  have n0 : (0 : Int) ≤ n := by omega
  have n1 : (n : Int) < 18446744073709551616 := by omega
  have i0 : (0 : Int) ≤ i := by omega
  have i1 : (i : Int) < 18446744073709551616 := by omega
  have j0 : (0 : Int) ≤ j := by omega
  have j1 : (j : Int) < 18446744073709551616 := by omega
  have t0 : (0 : Int) ≤ l := by omega
  have t1 : (l : Int) < 18446744073709551616 := by omega
  generalize (cap : Int) = ci at S1 S2 S3 c0 c1 ⊢
  generalize (n : Int) = ni at S1 S2 S3 n0 n1 ⊢
  generalize (i : Int) = ii at S1 S2 S3 i0 i1 ⊢
  generalize (j : Int) = ji at S1 S2 S3 j0 j1 ⊢
  generalize (l : Int) = li at S1 S2 S3 t0 t1 ⊢
  simp only [vecHdr, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at S1 S2 S3 ⊢
  have hbox : BoxAddr x1 24 := h1
  minirust_facts
  simp only [soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [SortTwo.translation_sort_two]
  minirust_call2 S1 entering 4
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [SortTwo.translation_sort_two]
  minirust_call2 S2 entering 4
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [SortTwo.translation_sort_two]
  minirust_call2 S3 entering 4
  simp only [soloMachine] at ⊢
  minirust_tidy
  repeat minirust_step
  minirust_return_any

/-! ## The entry function -/

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is SortThree

def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := []
abbrev V : String := "std::vec::Vec<i64>"
abbrev u64T : Ty := .Int ⟨.Unsigned, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev vecR (xs : List Int) : RepV := fun A => Rep.vec 8 8 intR A xs
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, vecTy), (⟨2⟩, u64T), (⟨3⟩, u64T), (⟨4⟩, u64T)]
abbrev fe : Function := SortThree.translation_sort_three program.SortThree_names

def vt : VecTable types V := vec_table
def ve : VecEnc vt := vec_enc

abbrev toV (xs : List Int) : VG.Val := .seq (xs.map .int)
abbrev pl (xs : List Int) : Pl := Pl.vec i64T 8 ((EE.of .int intR (fun i => Pl.leaf (.int i)) xs).map (EE.it i64T))

theorem encs {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807) :
    Encs types 0 none (.vec (.int .i64)) V vecTy (vecR xs) (toV xs) (pl xs) :=
  encs_vec_of (n := 0) ve (by decide) rfl rfl rfl (by decide) (by decide) hs fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) : Decs types 1 none (.vec (.int .i64)) V vecTy (vecR xs) (toV xs) :=
  decs_vec (n := 1) (ty := V) (r := intR) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide)
    fun i _ => decs_int .i64 i (ty := "i64") (by decide +kernel)

set_option maxRecDepth 100000 in
theorem facts : EntryFacts program impl.prog.types.entry fe vecTy lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The arguments as the adapter places them. -/
abbrev es (xs : List Int) (i j k : Nat) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807) : List SliceSpec :=
  [.obj (valueArg (toV xs) (pl xs) (encs h hs).good), .scalar (.int i), .scalar (.int j), .scalar (.int k)]

theorem scalar_u64 {i : Nat} (h : i < 18446744073709551616) : SliceSpec.LocalOk u64T (.scalar (.int i)) :=
  .inl ⟨_, _, rfl, rfl, (U64_iff_can_represent _).mp ((U64_iff _).mpr (by omega))⟩

theorem setup {xs : List Int} {i j k : Nat} (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807)
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length) :
    ∃ info, SharedSetup impl (xs, i, j, k) (es xs i j k h hs) fe vecTy lts info := by
  refine ⟨_, EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk sizeAlign_vecTy)
    (.cons (scalar_u64 (by omega)) (.cons (scalar_u64 (by omega)) (.cons (scalar_u64 (by omega)) .nil))), ?_, ?_, rfl, rfl, ?_⟩⟩
  · intro n p v e t hp hv he ht
    match n with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact valueArg_matches rfl rfl (by decide) (encs h hs)
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | 2 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | 3 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | n + 4 => simp [es] at he
  · simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ownedArg_fits, trivial, trivial, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rfl

/-- What the call leaves: the returned `Vec` holds `ys`. -/
def Post (ys : List Int) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  ∃ (A : List Allocation) (ids : List Nat) (bs : Bytes), (After.mk ps cells n junk).In A ∧ vecTy.encode v = .ok bs ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ vecR ys A ids bs ∧ ∀ al ∈ junk, al.live = false

/-- `Impl.Total` from the entry function's summary. -/
theorem total {xs ys : List Int} {i j k : Nat} (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807)
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe vecTy lts (sliceImage (es xs i j k h hs)) (Post ys))
    (hok : ok (toV ys) [toV xs, .int i, .int j, .int k]) : impl.Total (xs, i, j, k) ok := by
  obtain ⟨_, hS⟩ := setup h hs hi hj hk
  refine total_of_summary_owned impl (xs, i, j, k) ok hS sizeAlign_vecTy (n := 1) (by simp only [depthC]; omega) (hsum.mono ?_)
  rintro ps v cells nj junk ⟨A, ids, bs, hA, he, hnd, hids, hrep, hj⟩
  have hty : (toV ys).hasTy .unit Problems.SB0030.problem.sig.ret = true := VG.Abstract.toVal_hasTy (α := List Int) ys
  refine ⟨toV ys, vecR ys, fun _ => .unit, ids, decs ys, hnd,
    result_of_rep hA he hids (.of_good (Rep.vec_good (Rep.pure_good _)) ys) hrep, hty, ArgsOk.of_dead (fids := fun _ => []) ?_ hj _, hok⟩
  exact ⟨fun h => absurd h Bool.false_ne_true, trivial⟩

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

section
variable {es : List SliceSpec} {n₀ : Nat} {addrs : List Int} {A : List Allocation} {j : Nat} {τ : Ty} {r : RepV} {v : VG.Val} {p : Pl}
  {cell : Nat → Option Nat} {bytes : Nat} {obs : Bool} {Final : After → Nat → VG.Val → List Nat → Prop}

/-- `owned_placed`, with the argument's first cell, `specN es j`. -/
theorem owned_at {h : p.Good τ r} (hP : CellsPlaced (specSS es 0) n₀ addrs A) (hj : es[j]? = some (.obj (ownedArg v p h cell bytes obs Final))) :
    ∃ (w : Val BasicMemory) (bs : Bytes) (ids : List Nat), ((sliceImage es).args (cellPtrs n₀ addrs))[argIdx es j]? = some w ∧
      τ.encode w = .ok bs ∧ r A ids bs ∧ InR ids (n₀ + specN es j) p.size := by
  obtain ⟨S, W, hN, hH⟩ := sliceImage_argN es j _ hj (cellPtrs n₀ addrs)
  obtain ⟨bs, h1, h2, -, h4⟩ := h.placed _ _ hH n₀ addrs hP.addrsOk
  obtain ⟨ids, hr, hi⟩ := h4 A hP.here
  exact ⟨_, bs, ids, hN.trans (congrArg some ((h.plain _).val _ S W)), h1, hr, hi⟩

end

theorem encode_u64 {n : Nat} (h : n < 18446744073709551616) : u64T.encode (P := BasicProvenance) (.Int n) = .ok (u64Bytes n).toList := by
  simpa only [Ty.encode] using encodeInt_u64 (x := n) (by omega) (by omega)

/-- **The entry function on the arguments' image**: the returned `Vec` holds `sort3 xs i j k`. -/
theorem entry {xs : List Int} {i j k : Nat} (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807)
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length) :
    EntrySummaryH program fe vecTy lts (sliceImage (es xs i j k h hs)) (Post (sort3 xs i j k)) := by
  obtain ⟨_, hS⟩ := setup h hs hi hj hk
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xl nb ub A hfn _ hcells hA hAl hret h0 hxl
  obtain ⟨x1, x2, x3, x4, rfl, f1, f2, f3, f4⟩ : ∃ x1 x2 x3 x4, xl = [x1, x2, x3, x4] ∧ Init.AddrFit 24 8 x1 ∧ Init.AddrFit 8 8 x2 ∧
      Init.AddrFit 8 8 x3 ∧ Init.AddrFit 8 8 x4 := by
    rcases hxl with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h⟩⟩⟩⟩
    cases h
    exact ⟨_, _, _, _, rfl, h1, h2, h3, h4⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf fe pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (es xs i j k h hs)).cells.length := hcells.length_eq.symm
  obtain ⟨w, bs, ids, k1, k2, k3, k4⟩ := owned_at (j := 0) hP rfl
  obtain ⟨cap, p, d, ids', hc, hB, rfl, rfl, hsq⟩ := Rep.vec_iff.mp k3
  obtain ⟨hxs, rfl, hd⟩ := Rep.seq_i64_inv hsq
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = d.drop (8 * xs.length) := ⟨_, rfl⟩
  have hd' : d = i64Data xs ++ sp := by rw [← hd, hsp, List.take_append_drop]
  subst hd'
  cases p with
  | none => have := hB.1; omega
  | some q =>
  obtain ⟨kb, ab⟩ := q
  have hN0 : specN (es xs i j k h hs) 0 = 0 := rfl
  rw [hN0] at k4
  have rk := k4.2 kb (by simp)
  have lk := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have hargs : (sliceImage (es xs i j k h hs)).args (cellPtrs pre.length addrs) = [w, .Int i, .Int j, .Int k] := by
    obtain ⟨v0, hv⟩ : ∃ v0, (sliceImage (es xs i j k h hs)).args (cellPtrs pre.length addrs) = [v0, .Int i, .Int j, .Int k] := ⟨_, rfl⟩
    rw [hv] at k1 ⊢
    have e0 : v0 = _ := Option.some.inj k1
    rw [e0]
  rw [hargs]
  have hm : argLocals lts [x1, x2, x3, x4] [w, .Int i, .Int j, .Int k] =
      [⟨(vecHdr cap (ptrBytes kb ab) xs.length).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩,
       ⟨u64Bytes j, x3, 8, .Stack, true, ()⟩, ⟨u64Bytes k, x4, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, k2, encode_u64 (show i < 18446744073709551616 by omega), encode_u64 (show j < 18446744073709551616 by omega),
      encode_u64 (show k < 18446744073709551616 by omega)]; rfl
  rw [hm]
  have hbody := program.SortThree_body
  have hsum := sort_three_summary o program gp fp vp program.SortThree_names hbody (SortThree.ptrs_of_fns hbody hfn) xs hxs
    (A ++ [⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 x2 x3 x4 acc cf callers nb ub ch out kb ab cap sp i j k
    (by simp) (by simp [RetSlot, Array.replicate]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1) (AddrFit.bounds f2) (AddrFit.bounds f3)
    (AddrFit.bounds f4) (hB.append _) (by omega) hi hj hk
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  have hB' := buf_upd (d' := i64Data (sort3 xs i j k) ++ sp) hB (by simp only [List.length_append, i64Data_length, sort3_length])
  rintro m ⟨junk, acc', c', hjk, rfl⟩
  rw [List.set_append_left _ _ lk]
  obtain ⟨P, hPd⟩ : ∃ P, P = A.set kb ⟨(i64Data (sort3 xs i j k) ++ sp).toArray, ab, 8, .Heap, true, ()⟩ := ⟨_, rfl⟩
  rw [← hPd] at hB' ⊢
  have hPl : P.length = A.length := by rw [hPd, List.length_set]
  have hset : ∀ X : Allocation, (P ++ [(⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).set A.length X = P ++ [X] := fun X => by
    rw [← hPl, List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [hset]
  have cellP : ∀ i (h1 : pre.length ≤ i) (h2 : i < A.length), (cellPtrs pre.length addrs)[i - pre.length]? = some ⟨addrs[i - pre.length]'(by omega), some (⟨i⟩, ())⟩ := by
    intro i h1 h2
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]
  have hIn : ∀ X : Allocation, (After.mk (cellPtrs pre.length addrs) (P.drop pre.length) (A.length + 1) junk).In (P ++ [X] ++ junk) := by
    intro X
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  refine ⟨w, _, P, junk, acc', out, c', hPl, fun i hi => by rw [hPd, List.getElem?_set_ne (by omega)],
    ⟨_, [kb], _, hIn ⟨#[], raddr, 8, .Stack, true, ()⟩, k2, List.nodup_singleton _, ?_, ?_, fun a ha => (hjk a ha).1⟩, k2, ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact .inl ⟨i - pre.length, _, by simp only [List.length_drop]; omega, cellP i (by omega) lk⟩
  · refine Rep.vec_iff.mpr ⟨cap, some (kb, ab), i64Data (sort3 xs i j k) ++ sp, [], by rw [sort3_length]; exact hc, (hB'.append _).append _,
      by rw [sort3_length], rfl, ?_⟩
    rw [List.take_left' (i64Data_length _)]
    exact Rep.seq_i64 (sort3_i64 hxs hi hj hk)
  · rw [List.append_assoc]; rfl


/-! ## The specification -/

theorem sort2_get {xs : List Int} {p q : Nat} (hp : p < xs.length) (hq : q < xs.length) (hpq : p ≠ q) (m : Nat) :
    (sort2 xs p q)[m]! = if m = p then min xs[p]! xs[q]! else if m = q then max xs[p]! xs[q]! else xs[m]! := by
  unfold sort2 swapAt
  split
  · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set] at *
    by_cases h1 : q = m
    · subst h1; rw [ite_eq_left rfl, ite_eq_left hq, ite_eq_right (Ne.symm hpq), ite_eq_left rfl]; simp only [Option.getD_some]; omega
    · by_cases h2 : p = m
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left hp, ite_eq_left rfl]; simp only [Option.getD_some]; omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h1)]
  · split
    · subst_vars; omega
    · split
      · subst_vars; omega
      · rfl

theorem sort2_perm {xs : List Int} {p q : Nat} (hp : p < xs.length) (hq : q < xs.length) : (sort2 xs p q).Perm xs := by
  unfold sort2; split
  · have h1 : xs[p]! = xs[p] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    have h2 : xs[q]! = xs[q] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    rw [swapAt, h1, h2]; exact List.set_set_perm hp hq
  · exact .refl _

theorem sort2_take {xs : List Int} {p q l : Nat} (hp : l ≤ p) (hq : l ≤ q) : (sort2 xs p q).take l = xs.take l := by
  unfold sort2 swapAt; split
  · rw [List.take_set_of_le hq, List.take_set_of_le hp]
  · rfl

theorem sort2_drop {xs : List Int} {p q h : Nat} (hp : p < h) (hq : q < h) : (sort2 xs p q).drop h = xs.drop h := by
  unfold sort2 swapAt; split
  · rw [List.drop_set_of_lt hq, List.drop_set_of_lt hp]
  · rfl

theorem spec_ok (xs : List Int) (i j k : Nat) (h : sort_three_precond xs i j k) : sort_three_postcond xs i j k (sort3 xs i j k) h := by
  intro l e ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, ⟨hk1, hk2⟩, hij, hik, hjk, hlen⟩
  have hi : i < xs.length := by omega
  have hj : j < xs.length := by omega
  have hk : k < xs.length := by omega
  have g1 := sort2_get hi hj hij
  have g2 := sort2_get (xs := sort2 xs i j) (p := j) (q := k) (by rwa [sort2_length]) (by rwa [sort2_length]) hjk
  have g3 := sort2_get (xs := sort2 (sort2 xs i j) j k) (p := i) (q := j) (by rwa [sort2_length, sort2_length]) (by rwa [sort2_length, sort2_length]) hij
  have ht : (sort3 xs i j k).take l = xs.take l := by
    unfold sort3; rw [sort2_take hi1 hj1, sort2_take hj1 hk1, sort2_take hi1 hj1]
  have hd : (sort3 xs i j k).drop e = xs.drop e := by
    unfold sort3; rw [sort2_drop hi2 hj2, sort2_drop hj2 hk2, sort2_drop hi2 hj2]
  have hperm : (sort3 xs i j k).Perm xs := by
    unfold sort3
    exact (sort2_perm (by rwa [sort2_length, sort2_length]) (by rwa [sort2_length, sort2_length])).trans
      ((sort2_perm (by rwa [sort2_length]) (by rwa [sort2_length])).trans (sort2_perm hi hj))
  have parts : ∀ ys : List Int, ys = ys.take l ++ (slice l e ys ++ ys.drop e) := fun ys => by
    unfold slice
    have : ys.drop e = (ys.drop l).drop (e - l) := by rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop, List.take_append_drop]
  refine ⟨⟨(sort3_length _ _ _ _).symm, ht.symm, ?_, hd.symm⟩, ?_, ?_, fun m m1 m2 m3 => ?_⟩
  · have p := parts (sort3 xs i j k)
    rw [ht, hd] at p
    have h1 : (xs.take l ++ (slice l e xs ++ xs.drop e)).Perm (xs.take l ++ (slice l e (sort3 xs i j k) ++ xs.drop e)) := by
      rw [← parts xs, ← p]; exact hperm.symm
    exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp h1)
  · show (sort3 xs i j k)[i]! ≤ (sort3 xs i j k)[j]!
    unfold sort3
    rw [g3, g3, ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]; omega
  · show (sort3 xs i j k)[j]! ≤ (sort3 xs i j k)[k]!
    unfold sort3
    rw [g3, g3, ite_eq_right (Ne.symm hij), ite_eq_left rfl, ite_eq_right (Ne.symm hik), ite_eq_right (Ne.symm hjk), g2, g2, g2, ite_eq_right hij, ite_eq_right hik,
      ite_eq_left rfl, ite_eq_right (Ne.symm hjk), ite_eq_left rfl, g1, g1, g1, ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl, ite_eq_right (Ne.symm hik), ite_eq_right (Ne.symm hjk)]
    omega
  · show xs[m]! = (sort3 xs i j k)[m]!
    unfold sort3
    rw [g3, ite_eq_right m1, ite_eq_right m2, g2, ite_eq_right m2, ite_eq_right m3, g1, ite_eq_right m1, ite_eq_right m2]



/-! ## The theorem -/

/-- `Impl.Admits` for one parameter: its integers are in range. -/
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

theorem weightL_ints (xs : List Int) : Val.weightL (xs.map .int) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => 
    have : Val.weight (.int x) = 1 := by simp [Val.weight]
    rw [List.map_cons, Val.weightL, ih, this, List.length_cons]; omega

theorem admits_all : ∀ xs : List Int, Layout.admitsAll { shapes := false } none (.int .i64) (xs.map .int) = true → ∀ i ∈ xs, IntTy.i64.Fits i
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, Layout.admitsAll, Layout.admits, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨h.1, admits_all xs h.2⟩

theorem admits_ints {xs : List Int} (h : Layout.admits { shapes := false } none (.vec (.int .i64)) (toV xs) = true) : ∀ i ∈ xs, IntTy.i64.Fits i := by
  rw [Layout.admits] at h; exact admits_all xs h

/-- **SB-0030**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨xs, i, j, k⟩ hpre hadm
  have hx := admits_ints (admits_param impl (xs, i, j, k) hadm (k := 0) rfl rfl rfl rfl)
  have hw : Val.weightL (problem.args.toVals (xs, i, j, k)) ≤ 2 ^ 47 := hadm.1 _ (List.mem_append_left _ (List.mem_append_right _ (by
    have : (impl.binding.binding.params.any fun p => !p.isScalarSlice && p.layout.holdsVec) = true := by decide
    simp only [this, ite_true]; exact List.mem_singleton_self _)))
  have hw' : Val.weightL [toV xs, .int i, .int j, .int k] ≤ 2 ^ 47 := hw
  simp only [Val.weightL, Val.weight, weightL_ints] at hw'
  have hpre' : sort_three_precond xs i j k := hpre
  obtain ⟨l, e, ⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, -, -, -, h4⟩ := id hpre'
  have hs : 8 * xs.length ≤ 9223372036854775807 := by omega
  have hi : i < xs.length := by omega
  have hj : j < xs.length := by omega
  have hk : k < xs.length := by omega
  refine total hx hs hi hj hk _ (entry hx hs hi hj hk) ⟨sort3 xs i j k, (xs, i, j, k), VG.Abstract.ofVal_toVal _,
      problem.args.ofVals_toVals (xs, i, j, k), ?_, spec_ok xs i j k hpre'⟩
  intro n p hn _ hobs hdel
  match n with
  | 0 => exact absurd hobs (by decide)
  | 1 => exact absurd hobs (by decide)
  | 2 => exact absurd hobs (by decide)
  | 3 => exact absurd hobs (by decide)
  | n + 4 => simp [problem] at hn

end MiniRust.VGTest.SB0030
#print axioms MiniRust.VGTest.SB0030.correct
