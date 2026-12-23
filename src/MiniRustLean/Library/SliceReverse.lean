import MiniRustLean.Library.SliceRevSwap
import MiniRustLean.Library.SliceReverseParts

/-!
# `<[T]>::reverse()`, for every element type

The two halves of the slice, without the element in the middle, are given to `revswap`.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix

-- `<[T]>::reverse(&mut self)`.
minirust_generic_library SliceReverse from "rust/vec5.json" fn 43 also 68, 93 uses SliceAsMutPtrRange, FromRawPartsMut, MutPtrSub, RevSwap

/-- A list is its first half, at most one element, and its last half; reversed, the halves change places. -/
theorem half_split {α : Type _} (es : List α) :
    ∃ xs m ys : List α, es = xs ++ (m ++ ys) ∧ xs.length = es.length / 2 ∧ ys.length = xs.length ∧ m.reverse = m := by
  refine ⟨es.take (es.length / 2), (es.drop (es.length / 2)).take (es.length - 2 * (es.length / 2)),
    (es.drop (es.length / 2)).drop (es.length - 2 * (es.length / 2)), ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]; omega
  · simp only [List.length_drop, List.length_take]; omega
  · generalize hm : (es.drop (es.length / 2)).take (es.length - 2 * (es.length / 2)) = m
    have : m.length ≤ 1 := by rw [← hm, List.length_take]; omega
    match m, this with
    | [], _ => rfl
    | [_], _ => rfl

/-- **`<[T]>::reverse(&mut self)`** of the elements `es`, anywhere in an allocation: they are in reverse order, nothing else changes. The
elements are values of `T` (`TypedBeside`: whatever the slice's allocation holds, since `mem::swap` moves them at type `T`). -/
theorem sliceReverse_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceReverse.Names) (pt : Ty) (sz al : Nat) (hb : SliceReverse.Body prog ns pt sz al sz al) (hp : SliceReverse.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (p nI : Int) (es : List Bytes) (L R : Bytes),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 16 → kx ≠ r →
      (∀ x ∈ es, x.length = sz ∧ ∃ v, TypedBeside pre kx none pt v x) →
      pre[kx]? = some ⟨(L ++ (es.flatten ++ R)).toArray, ax, alx, kdx, true, ()⟩ →
      LocalAddr ax 1 (L.length + sz * es.length + R.length) →
      p = ax + L.length → p % al = 0 → nI = es.length → sz * es.length ≤ 9223372036854775807 →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(L ++ (es.reverse.flatten ++ R)).toArray, ax, alx, kdx, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx p ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceReverse.slice_reverse ns pt sz al sz al) 8 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax alx kdx p nI es L R hk hslot hr h0 h1 hrx het hX hax hp0 hpa hnI hszn
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hkx := List.lt_length_of_getElem?_some hX
  obtain ⟨xs, m, ys, hes, hxl, hyl, hmr⟩ := half_split es
  have hxt : (∀ x ∈ xs, x.length = sz ∧ ∃ v, TypedBeside pre kx none pt v x) := fun a ha => het a (by rw [hes]; simp [ha])
  have hyt : (∀ x ∈ ys, x.length = sz ∧ ∃ v, TypedBeside pre kx none pt v x) := fun a ha => het a (by rw [hes]; simp [ha])
  have hel : es.length = xs.length + m.length + xs.length := by rw [hes]; simp only [List.length_append, hyl]; omega
  have hef : es.flatten.length = sz * es.length := flatten_length fun a ha => (het a ha).1
  have hmf : m.flatten.length = sz * m.length := flatten_length fun a ha => (het a (by rw [hes]; simp [ha])).1
  have hprod : sz * es.length = sz * xs.length + sz * m.length + sz * xs.length := by rw [hel, Nat.mul_add, Nat.mul_add]
  have hXe : L ++ (es.flatten ++ R) = L ++ (xs.flatten ++ (m.flatten ++ (ys.flatten ++ R))) := by rw [hes]; simp [List.append_assoc]
  have hfin : L ++ (es.reverse.flatten ++ R) = L ++ (ys.reverse.flatten ++ (m.flatten ++ (xs.reverse.flatten ++ R))) := by
    rw [hes]; simp only [List.reverse_append, hmr, List.flatten_append, List.append_assoc]
  have hXs := hX
  rw [hXe] at hXs
  have hQa : SliceRef sz al pre es.length (some (kx, p)) :=
    ⟨ax, alx, kdx, L, es.flatten, R, by simpa only [List.append_assoc] using hX, hef, hp0, hpa, by rw [hef]; exact hax, hszn⟩
  obtain ⟨H, hH⟩ : ∃ H : Int, H = xs.length := ⟨_, rfl⟩
  obtain ⟨pE, hpE⟩ : ∃ pE : Int, pE = p + sz * nI := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ pB : Int, pB = p + (sz * nI - sz * H) := ⟨_, rfl⟩
  have hprodI : (sz : Int) * nI = sz * xs.length + sz * m.length + sz * xs.length := by rw [hnI]; exact_mod_cast hprod
  have hpB' : pB = ax + L.length + sz * xs.length + m.flatten.length := by rw [hpB, hprodI, hH, hmf, hp0]; push_cast; omega
  have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
  have hpBa : pB % al = 0 := by
    have e : pB = p + sz * (nI - H) := by rw [hpB, Int.mul_sub]
    rw [e, Int.add_emod, hpa, Int.mul_emod, hsaI]; simp
  have hx1 : sz * xs.length ≤ sz * es.length := by rw [hprod]; omega
  have hQh : SliceRef sz al pre xs.length (some (kx, p)) :=
    ⟨ax, alx, kdx, L, xs.flatten, m.flatten ++ (ys.flatten ++ R), by simpa only [List.append_assoc] using hXs, flatten_length fun a ha => (hxt a ha).1, hp0, hpa,
      by have hyf : ys.flatten.length = sz * xs.length := by rw [flatten_length fun a ha => (hyt a ha).1, hyl]
         rw [flatten_length fun a ha => (hxt a ha).1]; simp only [List.length_append, hyf, hmf]
         rwa [show L.length + sz * xs.length + (sz * m.length + (sz * xs.length + R.length)) = L.length + sz * es.length + R.length by rw [hprod]; omega], by omega⟩
  have hQb : SliceRef sz al pre xs.length (some (kx, pB)) :=
    ⟨ax, alx, kdx, L ++ (xs.flatten ++ m.flatten), ys.flatten, R, by simpa only [List.append_assoc] using hXs, by rw [flatten_length fun a ha => (hyt a ha).1, hyl],
      by rw [hpB']; simp only [List.length_append, flatten_length fun a ha => (hxt a ha).1]; push_cast; omega, hpBa,
      by have hyf : ys.flatten.length = sz * xs.length := by rw [flatten_length fun a ha => (hyt a ha).1, hyl]
         simp only [List.length_append, flatten_length fun a ha => (hxt a ha).1, hyf, hmf]
         rwa [show L.length + (sz * xs.length + sz * m.length) + sz * xs.length + R.length = L.length + sz * es.length + R.length by rw [hprod]; omega], by omega⟩
  have hnl : es.length < 9223372036854775808 := by
    have := Nat.le_mul_of_pos_left es.length hsz
    omega
  have hdiv : nI / 2 = H := by omega
  have hnI0 : 0 ≤ nI := by omega
  have hnI1 : nI < 9223372036854775808 := by omega
  have hH0 : 0 ≤ H := by omega
  have hH1 : H ≤ nI := by omega
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  have hp1 : 0 < p := by omega
  have hsn : ((sz * es.length : Nat) : Int) = sz * nI := by rw [hnI]; push_cast; rfl
  have hsH : (sz : Int) * H ≤ sz * nI := Int.mul_le_mul_of_nonneg_left hH1 (by omega)
  have hsH0 : (0 : Int) ≤ sz * H := Int.mul_nonneg (by omega) hH0
  have hpB1 : 0 < pB := by omega
  have hpB2 : pB < 18446744073709551616 := by omega
  have hpE1 : 0 < pE := by omega
  have hpE2 : pE < 18446744073709551616 := by omega
  have hp2 : p < 18446744073709551616 := by omega
  have hT : L.length + sz * es.length + R.length = L.length + sz * xs.length + m.flatten.length + sz * xs.length + R.length := by rw [hprod, hmf]; omega
  have hC1 := fun pre k r raddr x0 x1 acc cf callers nb ub c out => sliceAsMutPtrRange_at o prog gp fp vp ns.SliceAsMutPtrRange pt sz al h_SliceAsMutPtrRange p_SliceAsMutPtrRange hpt hsz hsa hal
    es.length kx p nI hnI pE hpE pre k r raddr x0 x1 acc cf callers nb ub c out
  have hC2 := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => fromRawPartsMut_at o prog gp fp vp ns.FromRawPartsMut pt sz al h_FromRawPartsMut p_FromRawPartsMut hpt hsz hsa hal
    xs.length kx p H hH hp1 pre k r raddr x0 x1 x2 acc cf callers nb ub c out
  have hC3 := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => mutPtrSub_at o prog gp fp vp ns.MutPtrSub pt sz al h_MutPtrSub p_MutPtrSub hpt hsz hsa hal
    es.length kx p nI hnI pE pB H hpE hpB hH0 hH1 pre k r raddr x0 x1 x2 acc cf callers nb ub c out
  have hC4 := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => fromRawPartsMut_at o prog gp fp vp ns.FromRawPartsMut pt sz al h_FromRawPartsMut p_FromRawPartsMut hpt hsz hsa hal
    xs.length kx pB H hH hpB1 pre k r raddr x0 x1 x2 acc cf callers nb ub c out
  have hC5 := fun ext k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hs hr h0 h1 h2 h3 hkr => revSwap_summary o prog gp fp vp ns.RevSwap pt sz al h_RevSwap p_RevSwap hpt hsz hsa hal
    (pre ++ ext) k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax alx kdx p pB H (L.length + sz * es.length + R.length) xs ys L m.flatten R hk hs hr h0 h1 h2 h3 hkr hax hH hyl
    (fun x hx => ⟨(hxt x hx).1, (hxt x hx).2.imp fun _ h => h.append ext⟩) (fun x hx => ⟨(hyt x hx).1, (hyt x hx).2.imp fun _ h => h.append ext⟩)
    ((List.getElem?_append_left hkx).trans hXs) hT hp0 (by rw [hpB']) hpa hpBa (by omega)
  rw [hfin]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = pre.set kx ⟨(L ++ (ys.reverse.flatten ++ (m.flatten ++ (xs.reverse.flatten ++ R)))).toArray, ax, alx, kdx, true, ()⟩ := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : Unit → _ := fun _ => hQ
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have ep := hal.pow2
  have hc1 : H * (sz : Int) = sz * H := Int.mul_comm _ _
  have hc2 : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
  obtain ⟨oH, hoH⟩ : ∃ oH : Int, oH = sz * H := ⟨_, rfl⟩
  obtain ⟨oA, hoA⟩ : ∃ oA : Int, oA = sz * nI := ⟨_, rfl⟩
  have hoH' : oH = ((sz * xs.length : Nat) : Int) := by rw [hoH, hH]; push_cast; rfl
  have hxe : (xs.flatten.length : Int) = oH := by rw [hoH', flatten_length fun a ha => (hxt a ha).1]
  have hye : (ys.flatten.length : Int) = oH := by rw [hoH', flatten_length fun a ha => (hyt a ha).1, hyl]
  have hme : (m.flatten.length : Int) = oA - oH - oH := by rw [hoA, hprodI, hoH, hH, hmf]; push_cast; omega
  have hse : ((sz * es.length : Nat) : Int) = oA := by rw [hoA]; exact hsn
  have hHt : ((H.toNat * sz : Nat) : Int) = oH := by rw [hoH, ← hc1]; push_cast; rw [Int.toNat_of_nonneg hH0]
  have hIt : ((nI.toNat * sz : Nat) : Int) = oA := by rw [hoA, ← hc2]; push_cast; rw [Int.toNat_of_nonneg hnI0]
  rw [← hoH] at hc1 hsH hsH0
  rw [← hoA] at hc2 hsH
  have hpp1 : p ≤ ax + L.length := Int.le_of_eq hp0
  have hpp2 : ax + L.length ≤ p := Int.le_of_eq hp0.symm
  have hpq : pB = p + (oA - oH) := by rw [hpB, hoA, hoH]
  have hpq1 : pB ≤ p + (oA - oH) := Int.le_of_eq hpq
  have hpq2 : p + (oA - oH) ≤ pB := Int.le_of_eq hpq.symm
  have hoA1 : oA ≤ 9223372036854775807 := by omega
  have hHz : H.toNat * sz < 9223372036854775808 := by omega
  have hIz : nI.toNat * sz < 9223372036854775808 := by omega
  have hmp : max p 0 = p := by omega
  have hmq : max pB 0 = pB := by omega
  have hme' : max pE 0 = pE := by omega
  clear hpq hoH hoA hoH' hsn hmf hT hxl
  clear hQ hfin hXe hX hes hel hef hprod hprodI hpE hpB hpB' hp0 hnI hH het
  minirust_facts
  simp only [callFrame1, callFrame2, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_call_at [SliceAsMutPtrRange.slice_as_mut_ptr_range] hC1 entering 2
  try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_call_at [FromRawPartsMut.slice_from_raw_parts_mut] hC2 entering 3
  try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_call_at [MutPtrSub.mut_ptr_sub] hC3 entering 3
  try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_call_at [FromRawPartsMut.slice_from_raw_parts_mut] hC4 entering 3
  try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_call_at [RevSwap.reverse_revswap] hC5 entering 4
  try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  rw [hQ0 ()]
  minirust_run 24 then minirust_return_unit

end MiniRust.Library
