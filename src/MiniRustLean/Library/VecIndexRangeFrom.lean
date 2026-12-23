import MiniRustLean.Library.SliceIndexRangeFrom
import MiniRustLean.Library.VecDeref

/-!
# `&v[lo..]` and `&mut v[lo..]` of a `Vec<T>`, for every element type

`<Vec<T> as Index<RangeFrom<usize>>>::index` and `IndexMut`'s `index_mut`, in bounds: `Library/SliceIndexRangeFrom.lean` for the
buffer of a `Vec` (`VecBuf`), one that never allocated included. The memory does not change.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `<Vec<T> as Index<RangeFrom<usize>>>::index`.
minirust_generic_library VecIndexRangeFrom from "rust/vec5.json" fn 54 also 79, 104 uses VecDeref, SliceIndexRangeFrom
-- `<Vec<T> as IndexMut<RangeFrom<usize>>>::index_mut`.
minirust_generic_library VecIndexMutRangeFrom from "rust/vec5.json" fn 57 also 82, 107 uses VecDerefMut, SliceIndexMutRangeFrom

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


/-- **`<Vec<T> as Index<RangeFrom<usize>>>::index(self, lo..)`** in bounds: the slice of those elements of the buffer. -/
theorem vecIndexRangeFrom_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIndexRangeFrom.Names) (pt : Ty) (sz al : Nat) (hb : VecIndexRangeFrom.Body prog ns pt sz al sz) (hp : VecIndexRangeFrom.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap n : Nat) (nI : Int) (d : Bytes) (lo : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      nI = n →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) nI ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap p d →
      (∀ k a, p = some (k, a) → k ≠ r) →
      n ≤ cap →
      0 ≤ lo →
      lo ≤ nI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtrAt al p (sz * lo) ++ (u64Bytes (nI - lo)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes lo, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndexRangeFrom.Vec_index ns pt sz al sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap n nI d lo hk hslot hr h0 h1 h2 hnI hX hdl hax hrk hB hbr hnc g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hQ := hB.sliceRef hnc
  have hB0 := hB
  have hn0 : 0 ≤ nI := by omega
  have hnc1 : nI ≤ cap := by omega
  have hcap : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hB.le
  have hnI1 : nI < 9223372036854775808 := by omega
  have hloU : lo < 9223372036854775808 := by omega
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    obtain rfl : nI = 0 := hnI
    obtain rfl : lo = 0 := by omega
    simp only [vecPtrAt, vecAddr, Int.mul_zero, Int.sub_zero, Int.add_zero] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecDeref.Vec_deref]
    minirust_call_vec (vecDeref_summary o prog gp fp vp ns.VecDeref pt sz al h_VecDeref p_VecDeref hpt0 hsz hsa hal (p := none) (cap := 0) (n := 0) (d := [])) entering 2
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIndexRangeFrom.index_index]
    have hC := sliceIndexRangeFrom_summary o prog gp fp vp ns.SliceIndexRangeFrom pt sz al h_SliceIndexRangeFrom p_SliceIndexRangeFrom hpt0 hsz hsa hal (q := none) (n := 0) (nI := 0) (lo := 0)
    simp only [vecPtr, vecPtrAt, vecAddr, u64Bytes_align hal, u64Bytes_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · have hnIs : Unit → nI = n := fun _ => hnI
    clear hnI
    obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    have hbr0 : kb ≠ r := hbr kb ab rfl
    have m0 : (0 : Int) ≤ sz * lo := Int.mul_nonneg (by omega) (by omega)
    have m1 : (sz : Int) * lo + sz * (nI - lo) = sz * nI := by rw [← Int.mul_add]; congr 1; omega
    have m2 : (sz : Int) * nI ≤ sz * cap := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have m3 : (0 : Int) ≤ sz * (nI - lo) := Int.mul_nonneg (by omega) (by omega)
    have m4 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hc1
    have m5 : (ab + sz * lo) % al = 0 := by
      have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
      rw [Int.add_emod, hab1, Int.mul_emod, hsaI]; simp
    have m6 : (sz : Int) * nI ≤ sz * cap := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have m7 : nI * (sz : Int) = sz * nI := Int.mul_comm ..
    have m8 : (0 : Int) ≤ sz * nI := Int.mul_nonneg (by omega) (by omega)
    have m9 : (nI - lo) * (sz : Int) = sz * (nI - lo) := Int.mul_comm ..
    -- the same over `n`: the executor rewrites `nI` with `hnI`
    have n1 : (sz : Int) * lo + sz * ((n : Int) - lo) = sz * n := by rw [← hnIs ()]; exact m1
    have n2 : (sz : Int) * n ≤ sz * cap := by rw [← hnIs ()]; exact m2
    have n3 : (0 : Int) ≤ sz * ((n : Int) - lo) := by rw [← hnIs ()]; exact m3
    have n9 : ((n : Int) - lo) * (sz : Int) = sz * ((n : Int) - lo) := Int.mul_comm ..
    have n7 : (n : Int) * (sz : Int) = sz * n := Int.mul_comm ..
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecDeref.Vec_deref]
    minirust_call_vec (vecDeref_summary o prog gp fp vp ns.VecDeref pt sz al h_VecDeref p_VecDeref hpt0 hsz hsa hal (p := some (kb, ab)) (cap := cap) (n := nI) (d := d)) entering 2
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIndexRangeFrom.index_index]
    have hC := sliceIndexRangeFrom_summary o prog gp fp vp ns.SliceIndexRangeFrom pt sz al h_SliceIndexRangeFrom p_SliceIndexRangeFrom hpt0 hsz hsa hal (q := some (kb, ab)) (n := n) (nI := nI)
    simp only [vecPtr, vecPtrAt, vecAddr, u64Bytes_align hal, u64Bytes_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] at hC
    have hnI := hnIs ()
    minirust_call2 hC entering 3
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit

/-- **`<Vec<T> as IndexMut<RangeFrom<usize>>>::index_mut(self, lo..)`** in bounds: the slice of those elements of the buffer. -/
theorem vecIndexMutRangeFrom_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIndexMutRangeFrom.Names) (pt : Ty) (sz al : Nat) (hb : VecIndexMutRangeFrom.Body prog ns pt sz al sz) (hp : VecIndexMutRangeFrom.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap n : Nat) (nI : Int) (d : Bytes) (lo : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      nI = n →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) nI ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap p d →
      (∀ k a, p = some (k, a) → k ≠ r) →
      n ≤ cap →
      0 ≤ lo →
      lo ≤ nI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtrAt al p (sz * lo) ++ (u64Bytes (nI - lo)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes lo, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndexMutRangeFrom.Vec_index_mut ns pt sz al sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap n nI d lo hk hslot hr h0 h1 h2 hnI hX hdl hax hrk hB hbr hnc g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hQ := hB.sliceRef hnc
  have hB0 := hB
  have hn0 : 0 ≤ nI := by omega
  have hnc1 : nI ≤ cap := by omega
  have hcap : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hB.le
  have hnI1 : nI < 9223372036854775808 := by omega
  have hloU : lo < 9223372036854775808 := by omega
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    obtain rfl : nI = 0 := hnI
    obtain rfl : lo = 0 := by omega
    simp only [vecPtrAt, vecAddr, Int.mul_zero, Int.sub_zero, Int.add_zero] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecDerefMut.Vec_deref_mut]
    minirust_call_vec (vecDerefMut_summary o prog gp fp vp ns.VecDerefMut pt sz al h_VecDerefMut p_VecDerefMut hpt0 hsz hsa hal (p := none) (cap := 0) (n := 0) (d := [])) entering 2
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIndexMutRangeFrom.index_index_mut]
    have hC := sliceIndexMutRangeFrom_summary o prog gp fp vp ns.SliceIndexMutRangeFrom pt sz al h_SliceIndexMutRangeFrom p_SliceIndexMutRangeFrom hpt0 hsz hsa hal (q := none) (n := 0) (nI := 0) (lo := 0)
    simp only [vecPtr, vecPtrAt, vecAddr, u64Bytes_align hal, u64Bytes_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · have hnIs : Unit → nI = n := fun _ => hnI
    clear hnI
    obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    have hbr0 : kb ≠ r := hbr kb ab rfl
    have m0 : (0 : Int) ≤ sz * lo := Int.mul_nonneg (by omega) (by omega)
    have m1 : (sz : Int) * lo + sz * (nI - lo) = sz * nI := by rw [← Int.mul_add]; congr 1; omega
    have m2 : (sz : Int) * nI ≤ sz * cap := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have m3 : (0 : Int) ≤ sz * (nI - lo) := Int.mul_nonneg (by omega) (by omega)
    have m4 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hc1
    have m5 : (ab + sz * lo) % al = 0 := by
      have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
      rw [Int.add_emod, hab1, Int.mul_emod, hsaI]; simp
    have m6 : (sz : Int) * nI ≤ sz * cap := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have m7 : nI * (sz : Int) = sz * nI := Int.mul_comm ..
    have m8 : (0 : Int) ≤ sz * nI := Int.mul_nonneg (by omega) (by omega)
    have m9 : (nI - lo) * (sz : Int) = sz * (nI - lo) := Int.mul_comm ..
    -- the same over `n`: the executor rewrites `nI` with `hnI`
    have n1 : (sz : Int) * lo + sz * ((n : Int) - lo) = sz * n := by rw [← hnIs ()]; exact m1
    have n2 : (sz : Int) * n ≤ sz * cap := by rw [← hnIs ()]; exact m2
    have n3 : (0 : Int) ≤ sz * ((n : Int) - lo) := by rw [← hnIs ()]; exact m3
    have n9 : ((n : Int) - lo) * (sz : Int) = sz * ((n : Int) - lo) := Int.mul_comm ..
    have n7 : (n : Int) * (sz : Int) = sz * n := Int.mul_comm ..
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecDerefMut.Vec_deref_mut]
    minirust_call_vec (vecDerefMut_summary o prog gp fp vp ns.VecDerefMut pt sz al h_VecDerefMut p_VecDerefMut hpt0 hsz hsa hal (p := some (kb, ab)) (cap := cap) (n := nI) (d := d)) entering 2
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIndexMutRangeFrom.index_index_mut]
    have hC := sliceIndexMutRangeFrom_summary o prog gp fp vp ns.SliceIndexMutRangeFrom pt sz al h_SliceIndexMutRangeFrom p_SliceIndexMutRangeFrom hpt0 hsz hsa hal (q := some (kb, ab)) (n := n) (nI := nI)
    simp only [vecPtr, vecPtrAt, vecAddr, u64Bytes_align hal, u64Bytes_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] at hC
    have hnI := hnIs ()
    minirust_call2 hC entering 3
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit

end MiniRust.Library
