import MiniRustStd.Concat.Some
import MiniRustStd.Concat.Zero
import MiniRustStd.Concat.Nil
import MiniRustStd.Concat.Sum
import MiniRustStd.Concat.Extend
import MiniRustStd.Iter.CollectSlice

/-!
# `[V]::concat()`

`s.concat()` for a slice `s` of sequences `V` of elements `T` (`&[T]`, `Vec<T>`): a new `Vec<T>` with the elements of all sequences, its
capacity the exact number of elements. The elements are copied bitwise (`T: Copy`). How `V::borrow` reads a sequence is a hypothesis;
`sliceRefBorrow` (`&[T]`) and `vecBorrow` (`Vec<T>`) discharge it.

* `sliceConcat_summary`: at least one element in all, so the `Vec` has a buffer;
* `sliceConcat_zero_summary`: no element, in no sequence or in empty ones: `Vec::new()`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The names of the functions that `concat` calls. -/
structure ConcatNames where
  concat : SliceConcat.Names
  sum : MapSum.Names
  mapFold : MapFold.Names
  fold : SliceFold.Names
  step : MapFoldCall.Names
  add : SumCall.Names
  len : ConcatLen.Names
  extend : ExtendFromSlice.Names

/-- **The code of `concat`**, for sequences of the type `vt` (`es` bytes) of elements of the type `pt` (`sz` bytes aligned to `al`): each bundle, and
which function of one is a function of the other. `M` and `M2` are the bounds of a count of elements in the checks of `extend_from_slice`. -/
structure ConcatCode (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (N : ConcatNames) (vt pt ptT : Ty) (es sz al : Nat) (M M2 : Int) : Prop where
  concat : SliceConcat.Body prog N.concat vt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al
  concatP : SliceConcat.Ptrs fp N.concat
  sum : MapSum.Body prog N.sum .Unsigned concatMapF 16
  sumP : MapSum.Ptrs fp N.sum
  mapFold : MapFold.Body prog N.mapFold .Unsigned concatMapF 16 [] sliceIterF [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 []
  mapFoldP : MapFold.Ptrs fp N.mapFold
  fold : SliceFold.Body prog N.fold 0 1 vt es 8 (.Int ⟨.Unsigned, 8⟩) [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] es
  foldP : SliceFold.Ptrs fp N.fold
  step : MapFoldCall.Body prog N.step [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 (sharedRefTy es 8) .Unsigned
  stepP : MapFoldCall.Ptrs fp N.step
  add : SumCall.Body prog N.add .Unsigned
  addP : SumCall.Ptrs fp N.add
  len : ConcatLen.Body prog N.len vt es pt sz al
  lenP : ConcatLen.Ptrs fp N.len
  extend : ExtendFromSlice.Body prog N.extend pt sz al sz al M M2
  extendP : ExtendFromSlice.Ptrs fp N.extend
  sumIs : N.concat.Map_sum = N.sum.Map_sum
  mapFoldIs : N.sum.Map_fold = N.mapFold.Map_fold
  foldIs : N.mapFold.Iter_fold = N.fold.Iter_fold
  stepIs : N.fold.fold_none__closure_0_ = N.step._closure_0____closure_0_
  addIs : N.step.cmp___closure_0_ = N.add.sum__closure_0_
  lenIs : N.step.map_max__closure_0_ = N.len.concat__closure_0_
  borrowIs : N.concat.__i64__borrow = N.len.__i64__borrow
  extendIs : N.concat.Vec_extend_from_slice = N.extend.Vec_extend_from_slice

section
variable (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (N : ConcatNames) (vt pt ptT : Ty) (es sz al : Nat) (M M2 : Int) (code : ConcatCode prog fp N vt pt ptT es sz al M M2)
    (hvt : vt.layout T = .Sized es 8) (hes : 0 < es) (hes2 : es ≤ 9223372036854775807) (hesa : es % 8 = 0)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (m : Nat → Nat) (s : Nat → Bytes) (q : Nat → Option (Nat × Int))

include code hvt hes hes2 hesa hpt hsz hal in
/-- The sum of the lengths, with the names of `concat`. -/
theorem concatSum_of (ks0 : Nat) (a0 : Int) (n : Nat) (hq : SliceRef es 8 pre n (some (ks0, a0)))
    (hs : ∀ i, i < n → SliceBytes sz al pre (m i) (s i) (q i))
    (hbor : ∀ i, i < n → Fn1To o prog gp fp vp N.concat.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes ks0 (a0 + es * i)) pre (vecPtr al (q i) ++ (u64Bytes (m i)).toList) pre)
    (hN : concatLen m n < 18446744073709551616) :
    Fn1To o prog gp fp vp N.concat.Map_sum (mapV concatMapF 16) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ (ptrBytes ks0 a0 ++ ptrBytes ks0 (a0 + es * n)) pre (u64Bytes (concatLen m n)).toList pre := by
  rw [code.sumIs]
  rw [code.borrowIs] at hbor
  exact concatSum o prog gp fp vp N.sum N.mapFold N.fold N.step N.add N.len vt pt es sz al code.sum code.sumP code.mapFold code.mapFoldP code.fold code.foldP
    code.step code.stepP code.add code.addP code.len code.lenP code.mapFoldIs code.foldIs code.stepIs code.addIs code.lenIs hvt hes hes2 hesa hpt hsz hal pre ks0 a0 n hq m q
    (fun i hi => (hs i hi).ref) hbor hN

include code hvt hes hes2 hesa hpt hsz hsz2 hal hsa in
/-- **`[V]::concat()`** of sequences with `concatLen m n > 0` elements in all: a new `Vec` with the elements of the sequences one after the other
(`concatBytes`), of exactly that capacity. The sequence `i` has `m i` elements with the bytes `s i`, behind the pointer `q i`. -/
theorem sliceConcat_summary (ks0 : Nat) (a0 : Int) (n : Nat) (hq : SliceRef es 8 pre n (some (ks0, a0)))
    (hs : ∀ i, i < n → SliceBytes sz al pre (m i) (s i) (q i))
    (hbor : ∀ i, i < n → Fn1To o prog gp fp vp N.concat.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes ks0 (a0 + es * i)) pre (vecPtr al (q i) ++ (u64Bytes (m i)).toList) pre)
    (hN : 0 < concatLen m n) (hNs : (sz : Int) * concatLen m n ≤ 9223372036854775800) (hM : (concatLen m n : Int) ≤ M) (hM2 : (concatLen m n : Int) ≤ M2) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 16 → ks0 ≠ r →
      Reaches o (fun mm => ∃ (kb : Nat) (ab : Int), pre.length ≤ kb ∧ (LocalAddr ab al (sz * concatLen m n) ∧ Fresh pre ab ((sz * concatLen m n : Nat) : Int)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr (concatLen m n) (vecPtr al (some (kb, ab))) (concatLen m n)).toArray [kb]
            (fun allocs => allocs[kb]? = some ⟨(concatBytes s n).toArray, ab, al, .Heap, true, ()⟩) cf callers nb out mm) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks0 a0 ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceConcat.___i64___concat N.concat vt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) 15 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hle : (concatLen m n : Int) ≤ sz * concatLen m n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ concatLen m n by omega)
    omega
  have hSz : sz * concatLen m n ≤ 9223372036854775807 := by have : ((sz * concatLen m n : Nat) : Int) ≤ 9223372036854775800 := by rw [Int.natCast_mul]; exact hNs
                                                            omega
  obtain ⟨vi, hI⟩ := hq.iter (.inr (.inr (.inr rfl)))
  refine sliceConcat_some o prog gp fp vp N.concat vt ptT es sz al code.concat code.concatP hvt hes hesa hsz hsz2 hal pre ks0 a0 n (concatLen m n) hq vi hI
    (concatSum_of o prog gp fp vp N vt pt ptT es sz al M M2 code hvt hes hes2 hesa hpt hsz hal pre m s q ks0 a0 n hq hs hbor (by omega)) hN hNs m s q rfl hs hbor ?_
  intro k7 x7 kb ab g7 h7 gb hne hab hfr L0 len j d s' q' hk7 hkb hd hlen hQ
  rw [code.extendIs]
  exact vecMem_extend o prog gp fp vp N.extend pt sz al M M2 code.extend code.extendP hpt hsz hsz2 hal hsa pre L0 k7 x7 h7 g7 hk7 (some (kb, ab)) (concatLen m n) len j d s' hd
    (fun h => by cases h) (fun kb' ab' h => by cases h; exact ⟨gb, hkb, hne, hN, hSz, hab, hfr⟩) hlen hM hM2 q' hQ

include code hvt hes hes2 hesa hpt hsz hsz2 hal hsa in
/-- **`[V]::concat()`** of sequences without any element, or of no sequence (`q0 = none`, a dangling slice): an empty `Vec` without a buffer. -/
theorem sliceConcat_zero_summary (q0 : Option (Nat × Int)) (n : Nat) (hq : SliceRef es 8 pre n q0)
    (hs : ∀ i, i < n → SliceBytes sz al pre (m i) (s i) (q i))
    (hbor : ∀ ks0 a0, q0 = some (ks0, a0) → ∀ i, i < n →
      Fn1To o prog gp fp vp N.concat.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes ks0 (a0 + es * i)) pre (vecPtr al (q i) ++ (u64Bytes (m i)).toList) pre)
    (hN : concatLen m n = 0) (hM : 0 ≤ M) (hM2 : 0 ≤ M2) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 16 → (∀ ks0 a0, q0 = some (ks0, a0) → ks0 ≠ r) →
      Reaches o (CallExitH prog gp fp vp pre r raddr 8 (vecHdr (0 : Nat) (vecPtr al none) (0 : Nat)).toArray [] (fun _ => True) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 q0 ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceConcat.___i64___concat N.concat vt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) 15 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hqr
  match q0 with
  | none =>
    obtain rfl : n = 0 := hq
    obtain ⟨vi, hI⟩ := SliceRef.iter (A := pre) (q := none) (sz := es) (al := 8) (n := 0) (.inr (.inr (.inr rfl))) rfl
    refine sliceConcat_nil o prog gp fp vp N.concat vt ptT es sz al code.concat code.concatP hvt hes hesa hsz hsz2 hal pre vi hI ?_ k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
    rw [code.sumIs]
    exact concatSum_nil o prog gp fp vp N.sum N.mapFold N.fold N.step N.add N.len vt pt es sz al code.sum code.sumP code.mapFold code.mapFoldP code.fold code.foldP
      code.step code.stepP code.add code.addP code.len code.lenP code.mapFoldIs code.foldIs code.stepIs code.addIs code.lenIs hvt hes hes2 hesa pre
  | some (ks0, a0) =>
    obtain ⟨vi, hI⟩ := hq.iter (.inr (.inr (.inr rfl)))
    have hsum := concatSum_of o prog gp fp vp N vt pt ptT es sz al M M2 code hvt hes hes2 hesa hpt hsz hal pre m s q ks0 a0 n hq hs (hbor ks0 a0 rfl) (by omega)
    rw [hN] at hsum
    refine sliceConcat_zero o prog gp fp vp N.concat vt ptT es sz al code.concat code.concatP hvt hes hesa hsz hsz2 hal pre ks0 a0 n hq vi hI hsum m s q hN.symm hs (hbor ks0 a0 rfl) ?_
      k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 (hqr ks0 a0 rfl)
    intro k7 x7 g7 h7 L0 len j d s' q' hk7 hd hlen hQ
    rw [code.extendIs]
    exact vecMem_extend o prog gp fp vp N.extend pt sz al M M2 code.extend code.extendP hpt hsz hsz2 hal hsa pre L0 k7 x7 h7 g7 hk7 none 0 len j d s' hd
      (fun _ => rfl) (fun kb' ab' h => by cases h) hlen hM hM2 q' hQ
end

end MiniRust.Library
