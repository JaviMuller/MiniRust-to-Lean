import MiniRustLean.Library.GrowAmortized
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.BoxPayload

/-!
# `RawVec::<T>::grow_one`, for every `T`

The growth of a full `Vec` by one element.

The element type is described by its size `sz` and alignment `al`, the memory of the `Vec` by `vecHdr` and
`VecBuf` (`Proof/VecLayout.lean`). The `Vec` may lie anywhere in an allocation `kx` (`dl` before it, `dr` after
it): a local, a field, a box.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `RawVecInner::grow_one(&mut self, elem_layout)`.
minirust_library GrowOneInner from "rust/lib.json" fn 99 uses GrowAmortized

-- `RawVec::<T>::grow_one(&mut self)`.
minirust_generic_library RawVecGrowOne from "rust/vec3.json" fn 209 also 240, 260 uses GrowOneInner

/-- **`RawVecInner::grow_one(&mut self, elem_layout)`** of a full buffer: `grow_amortized` by one element. -/
theorem growOneInner_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowOneInner.Names) (hb : GrowOneInner.Body prog ns) (hp : GrowOneInner.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      sz * growCap sz cap (cap + 1) ≤ 9223372036854775800 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (cap + 1) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (cap + 1))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (cap + 1))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate ((sz * growCap sz cap (cap + 1)).toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
              an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := GrowOneInner.RawVecInner_grow_one ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 hX hdl hax hrk hxb hB hsg
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hc3 : (cap : Int) + 1 < 9223372036854775808 := by
    have h1 : (cap : Int) + 1 ≤ growCap sz cap (cap + 1) := le_growCap ..
    have h2 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ growCap sz cap (cap + 1) by omega)
    omega
  have hc4 : (cap : Int) < cap + 1 := by omega
  have hc5 : (cap : Int) + 1 < 9223372036854775808 := by omega
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [GrowAmortized.RawVecInner_grow_amortized]
  have hC := fun pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => growAmortized_summary o prog gp fp vp ns.GrowAmortized h_GrowAmortized p_GrowAmortized sz al hsz hsz2 hal cap 1 (by omega) (by omega) pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl dr p cap d a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 (by omega) (by omega) (by omega)
  minirust_call_h hC entering 5
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  simp only [vecFree_append hB.lt_length] at ⊢
  have hsl : ∀ L X, (vecFree pre al p d ++ L).set kx X = (vecFree pre al p d).set kx X ++ L := fun L X =>
    List.set_append_left _ _ (by rw [vecFree_length]; exact (List.getElem?_eq_some_iff.mp hX).1)
  simp only [hsl] at ⊢
  have hR1 : (vecFree pre al p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hlen1 : (vecFree pre al p d).length = pre.length := vecFree_length ..
  obtain ⟨m1, hm1⟩ : ∃ m, m = (vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (cap + 1))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hR2 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, hR1]
  have hlen2 : m1.length = pre.length := by rw [hm1, List.length_set, hlen1]
  rw [hR] at hR2
  simp only [← hm1] at ⊢
  have hms : Unit → _ := fun _ => hm1
  clear hm1
  have hsr : m1.set r ⟨#[], raddr, 1, .Stack, true, ()⟩ = m1 := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hR2
    rw [← h2]; exact List.set_getElem_self h1
  have hsr' : Unit → _ := fun _ => hsr
  clear hsr
  simp only [← hlen2] at *
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  subst hkn
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  subst hk0
  have hm1 := hms ()
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hm1
  rw [← hm1]
  unfold CallExitH
  rw [hsr' ()]
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

/-- **`RawVec::<T>::grow_one(&mut self)`** of a full buffer. -/
theorem rawVecGrowOne_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecGrowOne.Names) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al)  (hb : RawVecGrowOne.Body prog ns sz al) (hp : RawVecGrowOne.Ptrs fp ns)  :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      sz * growCap sz cap (cap + 1) ≤ 9223372036854775800 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (cap + 1) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (cap + 1))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (cap + 1))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate ((sz * growCap sz cap (cap + 1)).toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
              an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RawVecGrowOne.RawVec_grow_one ns sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 hX hdl hax hrk hxb hB hsg
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hc3 : (cap : Int) + 1 < 9223372036854775808 := by
    have h1 : (cap : Int) + 1 ≤ growCap sz cap (cap + 1) := le_growCap ..
    have h2 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ growCap sz cap (cap + 1) by omega)
    omega
  have hc4 : (cap : Int) < cap + 1 := by omega
  have hc5 : (cap : Int) + 1 < 9223372036854775808 := by omega
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [GrowOneInner.RawVecInner_grow_one]
  have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => growOneInner_summary o prog gp fp vp ns.GrowOneInner h_GrowOneInner p_GrowOneInner sz al hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hsg
  minirust_call_h hC entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  simp only [vecFree_append hB.lt_length] at ⊢
  have hsl : ∀ L X, (vecFree pre al p d ++ L).set kx X = (vecFree pre al p d).set kx X ++ L := fun L X =>
    List.set_append_left _ _ (by rw [vecFree_length]; exact (List.getElem?_eq_some_iff.mp hX).1)
  simp only [hsl] at ⊢
  have hR1 : (vecFree pre al p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hlen1 : (vecFree pre al p d).length = pre.length := vecFree_length ..
  obtain ⟨m1, hm1⟩ : ∃ m, m = (vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (cap + 1))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hR2 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, hR1]
  have hlen2 : m1.length = pre.length := by rw [hm1, List.length_set, hlen1]
  rw [hR] at hR2
  simp only [← hm1] at ⊢
  have hms : Unit → _ := fun _ => hm1
  clear hm1
  have hsr : m1.set r ⟨#[], raddr, 1, .Stack, true, ()⟩ = m1 := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hR2
    rw [← h2]; exact List.set_getElem_self h1
  have hsr' : Unit → _ := fun _ => hsr
  clear hsr
  simp only [← hlen2] at *
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  subst hkn
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  subst hk0
  have hm1 := hms ()
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hm1
  rw [← hm1]
  unfold CallExitH
  rw [hsr' ()]
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

end MiniRust.Library
