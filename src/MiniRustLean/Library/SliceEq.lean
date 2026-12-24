import MiniRustLean.Library.CompareBytes

/-!
# `==` of two slices of integers or `char`s

`<[T] as PartialEq>::eq` compares the lengths, then the bytes (`compare_bytes`, whose loop stops at the first difference). The contents
of the slices are their initialized bytes (`SliceHas`): two slices of a type whose values have one encoding are equal when their bytes are.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `<[T] as PartialEq>::eq(&self, other)`, `T` an integer or `char`.
minirust_generic_library SliceEq from "rust/slice2.json" fn 68 also 69, 70 uses CompareBytes

/-- `minirust_return_eq` at the exit of a loop: the exit's dead allocations taken apart. -/
local macro "minirust_return_junk" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    apply CallExit.of_bytes
    on_goal 1 =>
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts
    all_goals minirust_bytes_eq))

/-- **The memory `A` holds a slice of `n` elements behind the pointer `q`, whose bytes are `xs`** (`SliceRef` with the contents). -/
def SliceHas (sz al : Nat) (A : List Allocation) (n : Nat) (xs : List UInt8) : Option (Nat × Int) → Prop
  | none => n = 0 ∧ xs = []
  | some (k, a) => ∃ (sa : Int) (als : Nat) (kd : AllocationKind) (sl sr : Bytes),
      A[k]? = some ⟨(sl ++ strBytes xs ++ sr).toArray, sa, als, kd, true, ()⟩ ∧ xs.length = sz * n ∧ a = sa + sl.length ∧
      a % al = 0 ∧ LocalAddr sa 1 (sl.length + xs.length + sr.length) ∧ sz * n ≤ 9223372036854775807

theorem SliceHas.length {sz al : Nat} {A : List Allocation} {n : Nat} {xs : List UInt8} : ∀ {q : Option (Nat × Int)}, SliceHas sz al A n xs q → xs.length = sz * n
  | none, ⟨h, h'⟩ => by subst h h'; simp
  | some (_, _), ⟨_, _, _, _, _, _, h, _⟩ => h

theorem SliceHas.ref {sz al : Nat} {A : List Allocation} {n : Nat} {xs : List UInt8} : ∀ {q : Option (Nat × Int)}, SliceHas sz al A n xs q → SliceRef sz al A n q
  | none, ⟨h, _⟩ => h
  | some (_, _), ⟨sa, als, kd, sl, sr, h, hl, ha, hm, ⟨h0, h1, h2⟩, hn⟩ =>
    ⟨sa, als, kd, sl, strBytes xs, sr, h, by simp [strBytes, hl], ha, hm, ⟨h0, h1, by simp only [strBytes, List.length_map]; omega⟩, hn⟩

/-- Lists of values with encodings of one length, not zero, are equal when their encodings are. -/
theorem flatMap_enc_inj {α : Type} {enc : α → List UInt8} {sz : Nat} (hl : ∀ x, (enc x).length = sz) (hsz : 0 < sz) (hi : ∀ x y, enc x = enc y → x = y) :
    ∀ {xs ys : List α}, xs.flatMap enc = ys.flatMap enc ↔ xs = ys
  | [], [] => by simp
  | [], y :: ys => by
    simp only [List.flatMap_nil, List.flatMap_cons, reduceCtorEq, iff_false]
    intro h; have := congrArg List.length h; simp only [List.length_nil, List.length_append, hl] at this; omega
  | x :: xs, [] => by
    simp only [List.flatMap_nil, List.flatMap_cons, reduceCtorEq, iff_false]
    intro h; have := congrArg List.length h; simp only [List.length_nil, List.length_append, hl] at this; omega
  | x :: xs, y :: ys => by
    simp only [List.flatMap_cons, List.cons.injEq]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hl, hl])
      exact ⟨hi _ _ h1, (flatMap_enc_inj hl hsz hi).mp h2⟩
    · rintro ⟨rfl, rfl⟩; rfl

/-- A slice has fewer than `2^63` elements. -/
theorem _root_.MiniRust.SliceRef.count {sz al : Nat} {A : List Allocation} {n : Nat} (hsz : 0 < sz) :
    ∀ {q : Option (Nat × Int)}, SliceRef sz al A n q → n < 9223372036854775808
  | none, h => by have : n = 0 := h; omega
  | some (_, _), ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ => by have := Nat.le_mul_of_pos_left n hsz; omega

theorem sliceEq_short (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceEq.Names) (sg : Signedness) (sz : Nat) (hb : SliceEq.Body prog ns sg sz sz) (hp : SliceEq.Ptrs fp ns) (hal : ElemAlign sz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q1 : Option (Nat × Int)) (n1 : Nat) (xs : List UInt8) (q2 : Option (Nat × Int)) (n2 : Nat) (ys : List UInt8) (nI mI : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      nI = n1 →
      mI = n2 →
      SliceHas sz sz pre n1 xs q1 →
      SliceHas sz sz pre n2 ys q2 →
      (∀ k a, q1 = some (k, a) → k ≠ r) →
      (∀ k a, q2 = some (k, a) → k ≠ r) →
      (n1 ≠ n2 ∨ n1 = 0 ∧ n2 = 0) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if xs = ys then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr sz q1 ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr sz q2 ++ (u64Bytes mI).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SliceEq.cmp_eq ns sg sz sz) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q1 n1 xs q2 n2 ys nI mI hk hslot hr h0 h1 h2 hnI hmI hX hY hq1 hq2 hne
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have e0 : (0 : Int) < sz := by exact_mod_cast hal.pos
  have e1 : (sz : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (sz : Int) % sz = 0 := Int.emod_self
  have hn : xs = ys ↔ nI = mI := by
    have l1 := hX.length; have l2 := hY.length
    rcases hne with h | h
    · constructor
      · intro e; subst e; exact absurd (Nat.eq_of_mul_eq_mul_left hal.pos (l1.symm.trans l2)) h
      · intro e; omega
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Nat.mul_zero, List.length_eq_zero_iff] at l1 l2
      subst l1 l2 hnI hmI; simp
  have hc : (if xs = ys then (1 : UInt8) else 0) = if nI = mI then 1 else 0 := by simp only [hn]
  rw [hc]
  have hne' : nI ≠ mI ∨ nI = 0 ∧ mI = 0 := by omega
  have hbd : 0 ≤ nI ∧ nI < 9223372036854775808 ∧ 0 ≤ mI ∧ mI < 9223372036854775808 ∧ (0 : Int) ≤ sz * nI ∧ (0 : Int) ≤ sz * mI := by
    have h1 := hX.ref.count hal.pos; have h2 := hY.ref.count hal.pos
    refine ⟨by omega, by omega, by omega, by omega, Int.mul_nonneg (by omega) (by omega), Int.mul_nonneg (by omega) (by omega)⟩
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hbd
  have hx := hX.ref; have hy := hY.ref
  clear hX hY hn hc hne
  rcases q1 with _ | ⟨ks1, a1⟩ <;> rcases q2 with _ | ⟨ks2, a2⟩
  -- the facts of a slice that has an allocation
  all_goals
    first
    | (obtain ⟨sa1, als1, kd1, sl1, S1, sr1, hS1, hSl1, rfl, hsl1, has1, hszn1⟩ := hx
       have hkr1 : ks1 ≠ r := hq1 _ _ rfl
       have hlI1 : (S1.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl1
       have hsn1 : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn1
       have hcm1 : nI * (sz : Int) = sz * nI := Int.mul_comm _ _)
    | (have hx0 : n1 = 0 := hx
       have hx1 : nI = 0 := by omega
       subst hx1)
    first
    | (obtain ⟨sa2, als2, kd2, sl2, S2, sr2, hS2, hSl2, rfl, hsl2, has2, hszn2⟩ := hy
       have hkr2 : ks2 ≠ r := hq2 _ _ rfl
       have hlI2 : (S2.length : Int) = sz * mI := by rw [hmI]; exact_mod_cast hSl2
       have hsn2 : (sz : Int) * mI < 9223372036854775808 := by rw [hmI]; exact_mod_cast Nat.lt_succ_of_le hszn2
       have hcm2 : mI * (sz : Int) = sz * mI := Int.mul_comm _ _)
    | (have hy0 : n2 = 0 := hy
       have hy1 : mI = 0 := by omega
       subst hy1)
    clear hnI hmI
    rcases hne' with hne | hne
    all_goals
      first
      | (exfalso; omega)
      | (first
         | rw [if_neg hne]
         | (obtain ⟨he1, he2⟩ := hne; (try subst he1); (try subst he2); rw [if_pos rfl]))
        simp only [vecPtr, vecPtrAt, vecAddr] at *
        try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
        minirust_facts
        simp only [cmpFrame, cmpLocals, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
        minirust_run 24 then minirust_exit

theorem sliceEq_elems (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceEq.Names) (sg : Signedness) (sz : Nat) (hb : SliceEq.Body prog ns sg sz sz) (hp : SliceEq.Ptrs fp ns) (hal : ElemAlign sz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q1 : Option (Nat × Int)) (n1 : Nat) (xs : List UInt8) (q2 : Option (Nat × Int)) (n2 : Nat) (ys : List UInt8) (nI mI : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      nI = n1 →
      mI = n2 →
      SliceHas sz sz pre n1 xs q1 →
      SliceHas sz sz pre n2 ys q2 →
      (∀ k a, q1 = some (k, a) → k ≠ r) →
      (∀ k a, q2 = some (k, a) → k ≠ r) →
      n1 = n2 → 0 < n1 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if xs = ys then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr sz q1 ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr sz q2 ++ (u64Bytes mI).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SliceEq.cmp_eq ns sg sz sz) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q1 n1 xs q2 n2 ys nI mI hk hslot hr h0 h1 h2 hnI hmI hX hY hq1 hq2 hnn hpos
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have e0 : (0 : Int) < sz := by exact_mod_cast hal.pos
  have e1 : (sz : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (sz : Int) % sz = 0 := Int.emod_self
  subst hnn
  obtain rfl : mI = nI := by omega
  rcases q1 with _ | ⟨ks1, a1⟩
  · have := hX.1; omega
  rcases q2 with _ | ⟨ks2, a2⟩
  · have := hY.1; omega
  obtain ⟨sa1, als1, kd1, sl1, sr1, hS1, hSl1, rfl, hsl1, has1, hszn1⟩ := hX
  obtain ⟨sa2, als2, kd2, sl2, sr2, hS2, hSl2, rfl, hsl2, has2, hszn2⟩ := hY
  have hkr1 : ks1 ≠ r := hq1 _ _ rfl
  have hkr2 : ks2 ≠ r := hq2 _ _ rfl
  have hsb1 : (strBytes xs).length = xs.length := by simp [strBytes]
  have hsb2 : (strBytes ys).length = ys.length := by simp [strBytes]
  have hll : ys.length = xs.length := by omega
  have hlI1 : (xs.length : Int) = sz * mI := by rw [hmI]; exact_mod_cast hSl1
  have hsn1 : (sz : Int) * mI < 9223372036854775808 := by rw [hmI]; exact_mod_cast Nat.lt_succ_of_le hszn1
  have hcm1 : mI * (sz : Int) = sz * mI := Int.mul_comm _ _
  have hn3 : mI < 9223372036854775808 := by
    have := Nat.le_mul_of_pos_left n1 hal.pos
    omega
  have hn4 : 0 < mI := by omega
  clear hnI hmI hSl1 hSl2
  have hC := fun pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out => compareBytes_summary o prog gp fp vp ns.CompareBytes h_CompareBytes p_CompareBytes
    pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks1 sa1 als1 kd1 sl1 sr1 ks2 sa2 als2 kd2 sl2 sr2 xs ys
  have hz := cmpBytes_eq_zero (xs := xs) (ys := ys) hll.symm
  have hrg := cmpBytes_range xs ys
  simp only [vecPtr, vecPtrAt, vecAddr] at *
  minirust_facts
  simp only [cmpFrame, cmpLocals, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
  minirust_call_at [CompareBytes.shim_CompareBytes] hC entering 4
  by_cases hxy : xs = ys
  · rw [if_pos hxy]
    have hv := hz.mpr hxy
    rw [hv]
    simp only [i32Bytes] at ⊢
    minirust_run 24
    all_goals minirust_return_junk
  · rw [if_neg hxy]
    have hv : cmpBytes xs ys ≠ 0 := fun h => hxy (hz.mp h)
    rcases hrg with h | h | h
    · exact absurd h hv
    all_goals
      rw [h]
      simp only [i32Bytes] at ⊢
      minirust_run 24
      all_goals minirust_return_junk

/-- **`a == b`** of two slices of integers or `char`s, of `sz` bytes each: whether their bytes are equal. -/
theorem sliceEq_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceEq.Names) (sg : Signedness) (sz : Nat) (hb : SliceEq.Body prog ns sg sz sz) (hp : SliceEq.Ptrs fp ns) (hal : ElemAlign sz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q1 : Option (Nat × Int)) (n1 : Nat) (xs : List UInt8) (q2 : Option (Nat × Int)) (n2 : Nat) (ys : List UInt8) (nI mI : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      nI = n1 →
      mI = n2 →
      SliceHas sz sz pre n1 xs q1 →
      SliceHas sz sz pre n2 ys q2 →
      (∀ k a, q1 = some (k, a) → k ≠ r) →
      (∀ k a, q2 = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if xs = ys then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr sz q1 ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr sz q2 ++ (u64Bytes mI).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SliceEq.cmp_eq ns sg sz sz) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q1 n1 xs q2 n2 ys nI mI hk hslot hr h0 h1 h2 hnI hmI hX hY hq1 hq2
  by_cases h : n1 ≠ n2 ∨ n1 = 0 ∧ n2 = 0
  · exact sliceEq_short o prog gp fp vp ns sg sz hb hp hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out q1 n1 xs q2 n2 ys nI mI hk hslot hr h0 h1 h2 hnI hmI hX hY hq1 hq2 h
  · exact sliceEq_elems o prog gp fp vp ns sg sz hb hp hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out q1 n1 xs q2 n2 ys nI mI hk hslot hr h0 h1 h2 hnI hmI hX hY hq1 hq2 (by omega) (by omega)

end MiniRust.Library
