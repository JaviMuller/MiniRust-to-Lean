import MiniRustStd.Vec.GrowAmortized
import MiniRustStd.Bundles.VecGrow
import MiniRustStd.Memory.UncheckedLayout
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.RefCall
import MiniRustTools.Types.Append
import MiniRustTools.Types.DecodeFields

/-!
# `Vec::<T>::reserve` with growth, for every element type

The capacity does not suffice for `additional` more elements: it becomes `growCap`, and the buffer a new heap allocation with
the old bytes in front (`grow_amortized`). `MiniRustStd/Vec/Reserve.lean` is the case where nothing changes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`RawVecInner::reserve(&mut self, len, additional, elem_layout)`** when the capacity does not suffice, a buffer that was
never allocated included: `grow_amortized`. -/
theorem reserveInner_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ReserveInner.Names) (hb : ReserveInner.Body prog ns) (hp : ReserveInner.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ I64_MAX)
    (hal : ElemAlign al) (len add : Int) (hl : 0 ≤ len) (ha : 0 < add) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      LocalAddr x4 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      cap < len + add →
      len ≤ cap →
      sz * growCap sz cap (len + add) ≤ VEC_BYTES_MAX →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + add) < U64_MOD ∧ Fresh pre an (sz * growCap sz cap (len + add))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (len + add))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate ((sz * growCap sz cap (len + add)).toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
              an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes len, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes add, x3, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x4, 8, .Stack, true, ()⟩])
          acc ({ func := ReserveInner.RawVecInner_reserve ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 h3 h4 hX hdl hax hrk hxb hB hlt hlc hsg
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ I64_MAX := hB.le
  have hc2 : (cap : Int) ≤ I64_MAX := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hc3 : len + add < TWO_POW_63 := by
    have h1 : len + add ≤ growCap sz cap (len + add) := le_growCap ..
    have h2 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ growCap sz cap (len + add) by omega)
    omega
  have hc5 : len + add < TWO_POW_63 := by omega
  have hp0 : 0 < vecAddr al p := by
    rcases p with _ | ⟨kb, ab⟩
    · show ((0 : Nat) : Int) < ((al : Nat) : Int); exact_mod_cast hal.pos
    · exact hB.2.2.2.1.2.1
  have hp1 : vecAddr al p < U64_MOD := by
    rcases p with _ | ⟨kb, ab⟩
    · have := hal.le; show ((al : Nat) : Int) < _; omega
    · have := hB.2.2.2.1.2.2; show ab < _; omega
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  have hXs : Unit → _ := fun _ => hX
  simp only [hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [GrowAmortized.RawVecInner_grow_amortized]
  clear hX
  have hX := hXs ()
  have hC := fun pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => growAmortized_summary o prog gp fp vp ns.GrowAmortized h_GrowAmortized p_GrowAmortized sz al hsz hsz2 hal len add (by omega) (by omega) pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl dr p cap d a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 (by omega) (by omega) hsg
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
  obtain ⟨m1, hm1⟩ : ∃ m, m = (vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (len + add))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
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

/-- **`Vec::<T>::reserve(&mut self, additional)`** when the capacity does not suffice: the capacity becomes `growCap`, the buffer
a new heap allocation `kn` with the old bytes `d` in front; the old buffer is freed. -/
theorem vecReserve_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecReserve.Names) (sz al : Nat) (hb : VecReserve.Body prog ns sz al) (hp : VecReserve.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ I64_MAX)
    (hal : ElemAlign al) (len add : Int) (hl : 0 ≤ len) (ha : 0 < add) :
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
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      cap < len + add →
      len ≤ cap →
      sz * growCap sz cap (len + add) ≤ VEC_BYTES_MAX →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + add) < U64_MOD ∧ Fresh pre an (sz * growCap sz cap (len + add))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (len + add))).toList ++ ptrBytes kn an ++ ((u64Bytes len).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate ((sz * growCap sz cap (len + add)).toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
              an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes add, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecReserve.Vec_reserve ns sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 hX0 hdl hax0 hrk hxb hB hlt hlc hsg
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ I64_MAX := hB.le
  have hc2 : (cap : Int) ≤ I64_MAX := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hc3 : len + add < TWO_POW_63 := by
    have h1 : len + add ≤ growCap sz cap (len + add) := le_growCap ..
    have h2 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ growCap sz cap (len + add) by omega)
    omega
  have hc5 : len + add < TWO_POW_63 := by omega
  have hX : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ ((u64Bytes len).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX0]; simp [vecHdr]
  have hax : BoxAddr ax (dl.length + 16 + ((u64Bytes len).toList ++ dr).length) := by
    have : ((u64Bytes len).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax0 using 1; omega
  have hXs : Unit → _ := fun _ => hX
  clear hX
  have hX := hX0
  clear hX0
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [ReserveInner.RawVecInner_reserve]
  clear hX
  have hX := hXs ()
  obtain ⟨dr', hdr'⟩ : ∃ x, x = (u64Bytes len).toList ++ dr := ⟨_, rfl⟩
  rw [← hdr'] at hX hax
  have hdrs : Unit → _ := fun _ => hdr'
  clear hdr'
  have hC := fun pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => reserveInner_grow_summary o prog gp fp vp ns.ReserveInner h_ReserveInner p_ReserveInner sz al hsz hsz2 hal len add (by omega) (by omega) pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl dr' p cap d a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hlt hlc hsg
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
  obtain ⟨m1, hm1⟩ : ∃ m, m = (vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (len + add))).toList ++ ptrBytes kn an ++ dr').toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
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
  rw [hdrs ()] at hm1
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hm1
  rw [← hm1]
  unfold CallExitH
  rw [hsr' ()]
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

end MiniRust.Library
