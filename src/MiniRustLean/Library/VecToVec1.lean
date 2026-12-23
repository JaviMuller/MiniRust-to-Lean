import MiniRustLean.Library.CopyShim1
import MiniRustLean.Library.VecToVecZero

/-!
# `<[T]>::to_vec` and `<Vec<T> as Clone>::clone`, for `T: Copy` of alignment 1

The bodies of `Library/VecToVec.lean` with the copy of `Library/CopyShim1.lean`. The statements are those of `Library/VecToVec.lean`
(`n > 0`) and `Library/VecToVecZero.lean` (the empty slice or `Vec`) at `al = 1`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `<T as ConvertVec>::to_vec(s, alloc)` for `T: Copy`: a new `Vec` of capacity `s.len()`, the slice copied into it.
minirust_generic_library ConvertToVec1 from "rust/vec10.json" fn 100 also 74, 87, 113 uses VecWithCapacityIn, SliceAsPtr,
  VecAsMutPtr, CopyToNonoverlapping1, SetLen


/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header (`vecHdr`, `vecPtr`) unfolded to the bytes the executor wrote. -/
local macro "minirust_call_vec " h:term " entering " k:num : tactic => `(tactic| (
    minirust_split_allocs $k
    apply Reaches.call
    case hd => minirust_depth_le
    case summary =>
      apply $h <;> try minirust_call_side
      all_goals first
        | minirust_call_side
        | (simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
            List.append_nil]; minirust_call_side)
    intro _ hexit
    first | unfold CallExit at hexit | unfold CallExitZ at hexit
    obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
    subst hm
    have hnoheap := CallExit.junk_noHeap hjunk))


/-- **`<T as ConvertVec>::to_vec(s, Global)`** (`T: Copy` of alignment 1) of the slice of `n > 0` elements `S` at `sp`, offset
`sl.length` of the allocation `ks`: a new `Vec` of capacity and length `n` whose buffer, a new heap allocation `kn`,
holds a copy of `S`. -/
theorem convertToVec1_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVec1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : ConvertToVec1.Body prog ns pt sz sz 1 1 M) (hp : ConvertToVec1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (n : Int) (hn0 : 0 < n) (hn : sz * n < 4611686018427387904) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 1 = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨S.toArray, an, 1, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVec1.Dir_to_vec ns pt sz sz 1 1 M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks sl S sr sp hk hslot hr h0 h1 h2 hS hSl has hkr hsp
  subst hk hsp
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
  minirust_call_h (vecWithCapacityIn_summary o prog gp fp vp ns.VecWithCapacityIn sz 1 hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn n hn0 hn) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  have hsplit := CallJunk.split hcj (by simp) hpost (by simpa using hkn)
  clear hcj hpost hkn
  obtain ⟨j₁, j₂, rfl, hkn, hd₁, hd₂⟩ := hsplit
  simp at hkn
  subst hkn
  have hnoheap₁ := CallExit.junk_noHeap hd₁
  have hnoheap₂ := CallExit.junk_noHeap hd₂
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_assoc, List.cons_append] at ⊢
  minirust_store
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.append_assoc, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SliceAsPtr.slice_as_ptr]
  minirust_call2 (sliceAsPtr_summary o prog gp fp vp ns.SliceAsPtr pt sz 1 h_SliceAsPtr p_SliceAsPtr hsz hal n (by omega) (by omega)) entering 2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  minirust_call_vec (vecAsMutPtr_local_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 1 (kd := .Stack) (p := some (pre.length + 15 + j₁.length, an)) (cap := n) (n := 0)) entering 2
  simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
  have hks : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hov : an + sz * n ≤ sa + sl.length ∨ sa + sl.length + sz * n ≤ an := by
    have := hfr.disjoint hS
    simp at this
    omega
  have hloc : LocalAddr an 1 (sz * n).toNat := ⟨by simp, ha1, by omega⟩
  minirust_steps_to [CopyToNonoverlapping1.const_ptr_copy_to_nonoverlapping]
  minirust_call2 (copyToNonoverlapping1_fresh_summary o prog gp fp vp ns.CopyToNonoverlapping1 sz M h_CopyToNonoverlapping1 p_CopyToNonoverlapping1 hsz n hn0 hM (by omega)) entering 4
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_store
  minirust_steps_to [SetLen.Vec_set_len]
  minirust_call_vec (vecSetLen_local_summary o prog gp fp vp ns.SetLen sz h_SetLen p_SetLen 1 (kd := .Stack) (p := some (pre.length + 15 + j₁.length, an)) (cap := n) (n := 0)) entering 3
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.append_assoc, List.cons_append, List.nil_append] at ⊢
  minirust_store
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + 15 + j₁.length, an, by omega, ⟨ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

/-- **`<T as ConvertVec>::to_vec(s, Global)`** (`T: Copy` of alignment 1) of an empty slice at `vecAddr 1 q`: the empty `Vec`
without a buffer. -/
theorem convertToVec1_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVec1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : ConvertToVec1.Body prog ns pt sz sz 1 1 M) (hp : ConvertToVec1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      vecAddr 1 q % 1 = 0 →
      0 < vecAddr 1 q →
      vecAddr 1 q < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 1 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 1 q ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVec1.Dir_to_vec ns pt sz sz 1 1 M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q hk hslot hr h0 h1 h2 hq0 hq1 hq2
  subst hk
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  rcases q with _ | ⟨ks, sa⟩
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
    minirust_call2 (vecWithCapacityIn_zero_summary o prog gp fp vp ns.VecWithCapacityIn sz 1 hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn) entering 3
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
    minirust_call2 (vecWithCapacityIn_zero_summary o prog gp fp vp ns.VecWithCapacityIn sz 1 hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn) entering 3
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

-- `<[T]>::to_vec_in(&self, alloc)`.
minirust_generic_library ToVecIn1 from "rust/vec10.json" fn 54 also 37, 46, 62 uses ConvertToVec1
-- `<[T]>::to_vec(&self)`.
minirust_generic_library SliceToVec1 from "rust/vec10.json" fn 22 also 8, 15, 29 uses ToVecIn1
-- `<Vec<T> as Clone>::clone(&self)`.
minirust_generic_library VecClone1 from "rust/vec10.json" fn 23 also 9, 16, 30 uses VecDeref, ToVecIn1


/-- **`<[T]>::to_vec_in(&self, Global)`** (`T: Copy` of alignment 1), `n > 0`: `convertToVec1_summary`. -/
theorem toVecIn1_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToVecIn1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : ToVecIn1.Body prog ns pt sz sz 1 1 M) (hp : ToVecIn1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (n : Int) (hn0 : 0 < n) (hn : sz * n < 4611686018427387904) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 1 = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨S.toArray, an, 1, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ToVecIn1.slice_to_vec_in ns pt sz sz 1 1 M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks sl S sr sp hk hslot hr h0 h1 h2 hS hSl has hkr hsp
  subst hk
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ConvertToVec1.Dir_to_vec]
  minirust_call_h (convertToVec1_summary o prog gp fp vp ns.ConvertToVec1 pt sz M h_ConvertToVec1 p_ConvertToVec1 hsz hsz2 n hn0 hn hM) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  (try minirust_store)
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [vecFree_length, List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`<[T]>::to_vec(&self)`** (`T: Copy` of alignment 1), `n > 0`: `convertToVec1_summary`. -/
theorem sliceToVec1_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceToVec1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : SliceToVec1.Body prog ns pt sz sz 1 1 M) (hp : SliceToVec1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (n : Int) (hn0 : 0 < n) (hn : sz * n < 4611686018427387904) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 1 = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨S.toArray, an, 1, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceToVec1.slice_to_vec ns pt sz sz 1 1 M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out ks sa als kks sl S sr sp hk hslot hr h0 h1 hS hSl has hkr hsp
  subst hk
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ToVecIn1.slice_to_vec_in]
  minirust_call_h (toVecIn1_summary o prog gp fp vp ns.ToVecIn1 pt sz M h_ToVecIn1 p_ToVecIn1 hsz hsz2 n hn0 hn hM) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  (try minirust_store)
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [vecFree_length, List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`<Vec<T> as Clone>::clone(&self)`** (`T: Copy` of alignment 1) of a `Vec` of `n > 0` elements: a new `Vec` of capacity and
length `n` whose buffer, a new heap allocation `kn`, holds a copy of the first `sz * n` bytes of the old one. -/
theorem vecClone1_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecClone1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : VecClone1.Body prog ns pt sz 1 sz 1 M) (hp : VecClone1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hpt : pt.layout T = .Sized sz 1)
    (n : Int) (hn0 : 0 < n) (hn : sz * n < 4611686018427387904) (hM : n ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (kb : Nat) (ab : Int) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 1 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz 1 pre cap (some (kb, ab)) d →
      n ≤ cap →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 1 = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kn an) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d.take (sz * n).toNat).toArray, an, 1, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecClone1.Vec_clone ns pt sz 1 sz 1 M) 8 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab cap d hk hslot hr h0 h1 hX hdl hax hrk hB hnc
  subst hk
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  have hB' := hB
  obtain ⟨hc0, hcap, hkb, ⟨hab0, hab1, hab2⟩, hdl'⟩ := hB'
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hkb).1
  have hmc : (sz : Int) * n ≤ sz * cap := Int.mul_le_mul_of_nonneg_left hnc (by omega)
  have hdl2 : (d.length : Int) = sz * cap := by exact_mod_cast hdl'
  have hm : (sz * n).toNat ≤ d.length := by omega
  have hS' : pre[kb]? = some ⟨(([] : Bytes) ++ (d.take (sz * n).toNat) ++ d.drop (sz * n).toNat).toArray, ab, 1, .Heap, true, ()⟩ := by
    simpa using hkb
  have hSl' : ((d.take (sz * n).toNat).length : Int) = sz * n := by simp; omega
  have has' : LocalAddr ab 1 (([] : Bytes).length + (d.take (sz * n).toNat).length + (d.drop (sz * n).toNat).length) := by
    simp only [LocalAddr, List.length_nil, List.length_take, List.length_drop]; omega
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecDeref.Vec_deref]
  minirust_call2 (vecDeref_summary o prog gp fp vp ns.VecDeref pt sz 1 h_VecDeref p_VecDeref hpt hsz (Nat.mod_one _) hal) entering 2
  simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [ToVecIn1.slice_to_vec_in]
  minirust_call_h (toVecIn1_summary o prog gp fp vp ns.ToVecIn1 pt sz M h_ToVecIn1 p_ToVecIn1 hsz hsz2 n hn0 hn hM (ks := kb) (sa := ab) (als := 1) (kks := .Heap) (sl := []) (S := (d.take (sz * n).toNat)) (sr := d.drop (sz * n).toNat)) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  (try minirust_store)
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [vecFree_length, List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`<[T]>::to_vec_in(&self, Global)`** (`T: Copy` of alignment 1) of an empty slice at `vecAddr 1 q`: the empty `Vec`
without a buffer. -/
theorem toVecIn1_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToVecIn1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : ToVecIn1.Body prog ns pt sz sz 1 1 M) (hp : ToVecIn1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      vecAddr 1 q % 1 = 0 →
      0 < vecAddr 1 q →
      vecAddr 1 q < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 1 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 1 q ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ToVecIn1.slice_to_vec_in ns pt sz sz 1 1 M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q hk hslot hr h0 h1 h2 hq0 hq1 hq2
  subst hk
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  rcases q with _ | ⟨ks, sa⟩
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ConvertToVec1.Dir_to_vec]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => convertToVec1_zero_summary o prog gp fp vp ns.ConvertToVec1 pt sz M h_ConvertToVec1 p_ConvertToVec1 hsz hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out (none) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ConvertToVec1.Dir_to_vec]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => convertToVec1_zero_summary o prog gp fp vp ns.ConvertToVec1 pt sz M h_ConvertToVec1 p_ConvertToVec1 hsz hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa)) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<[T]>::to_vec(&self)`** (`T: Copy` of alignment 1) of an empty slice at `vecAddr 1 q`: the empty `Vec`
without a buffer. -/
theorem sliceToVec1_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceToVec1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : SliceToVec1.Body prog ns pt sz sz 1 1 M) (hp : SliceToVec1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      vecAddr 1 q % 1 = 0 →
      0 < vecAddr 1 q →
      vecAddr 1 q < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 1 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 1 q ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceToVec1.slice_to_vec ns pt sz sz 1 1 M) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q hk hslot hr h0 h1 hq0 hq1 hq2
  subst hk
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  rcases q with _ | ⟨ks, sa⟩
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ToVecIn1.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn1_zero_summary o prog gp fp vp ns.ToVecIn1 pt sz M h_ToVecIn1 p_ToVecIn1 hsz hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out (none) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ToVecIn1.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn1_zero_summary o prog gp fp vp ns.ToVecIn1 pt sz M h_ToVecIn1 p_ToVecIn1 hsz hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa)) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<Vec<T> as Clone>::clone(&self)`** (`T: Copy` of alignment 1) of an empty `Vec`, with or without a buffer: the empty
`Vec` without a buffer. -/
theorem vecClone1_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecClone1.Names) (pt : Ty) (sz : Nat) (M : Int)  (hb : VecClone1.Body prog ns pt sz 1 sz 1 M) (hp : VecClone1.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hpt : pt.layout T = .Sized sz 1) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 1 p) 0 ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz 1 pre cap p d →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 1 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecClone1.Vec_clone ns pt sz 1 sz 1 M) 8 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 hX hdl hax hrk hB
  subst hk
  have hal : ElemAlign 1 := .inl rfl
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 1 := by exact_mod_cast hal.pos
  have e1 : ((1 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  obtain ⟨hq0, hq1, hq2⟩ := VecBuf.addr hal hB
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecDeref.Vec_deref]
  minirust_call_vec (vecDeref_summary o prog gp fp vp ns.VecDeref pt sz 1 h_VecDeref p_VecDeref hpt hsz (Nat.mod_one _) hal (p := p) (n := 0)) entering 2
  rcases p with _ | ⟨ks, sa⟩
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [ToVecIn1.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn1_zero_summary o prog gp fp vp ns.ToVecIn1 pt sz M h_ToVecIn1 p_ToVecIn1 hsz hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out (none) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · simp only [vecPtr, vecAddr] at hq0 hq1 hq2 ⊢
    simp only [soloMachine, vecPtr, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [ToVecIn1.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 => toVecIn1_zero_summary o prog gp fp vp ns.ToVecIn1 pt sz M h_ToVecIn1 p_ToVecIn1 hsz hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa)) a0 a1 a2 a3 a4 a5 (by first | exact hq0 | simp [vecAddr]) hq1 hq2
    clear hq0
    simp only [vecPtr, vecAddr, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
