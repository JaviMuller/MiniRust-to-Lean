import MiniRustLean.Library.VecDeref

/-!
# `vec[i]` and `&mut vec[i]`, for every `T`

Indexing with `i` below the length: the pointer to element `i`, the memory unchanged. Out of bounds the
functions panic; the summaries have the bound as a hypothesis.
The element type is described by its size `sz` and alignment `al`, the memory of the `Vec` by `vecHdr` and
`VecBuf` (`Proof/VecLayout.lean`). The `Vec` may lie anywhere in an allocation `kx` (`dl` before it, `dr` after
it): a local, a field, a box.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`<Vec<T> as Index<usize>>::index(&self, i)`** with `i` below the length: the pointer to element `i`. -/
theorem vecIndex_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIndex.Names)  (pt : Ty) (sz al : Nat) (hb : VecIndex.Body prog ns pt sz al) (hp : VecIndex.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (cap : Nat) (n i : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap (some (kb, ab)) d →
      n ≤ cap →
      0 ≤ i →
      i < n →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + sz * i)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndex.Vec_index ns pt sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 hX hdl hax hrk hB hnc hi0 hin
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hB0 := hB
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (d.length : Int) = sz * cap := by exact_mod_cast hB.length
  have e4 : (sz : Int) * n ≤ sz * cap := Int.mul_le_mul_of_nonneg_left hnc (by omega)
  have e5 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show 0 ≤ n by omega)
    omega
  have e6 : (sz : Int) * n = n * sz := Int.mul_comm ..
  have e10 : (al : Int) % al = 0 := Int.emod_self
  have e7 : (0 : Int) ≤ i * sz := Int.mul_nonneg hi0 (by omega)
  have e8 : i * sz + sz ≤ n * sz := by
    have := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    rwa [Int.add_mul, Int.one_mul] at this
  obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
  have e9 : (ab + i * sz) % (al : Int) = 0 := by
    have h2 : (sz : Int) % al = 0 := by exact_mod_cast hsa
    rw [Int.add_emod, Int.mul_emod, hab1, h2]; simp
  have hpt0 := hpt
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecDeref.Vec_deref]
  minirust_call2 (vecDeref_summary o prog gp fp vp ns.VecDeref pt sz al h_VecDeref p_VecDeref hpt0 hsz hsa hal) entering 2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
  minirust_facts
  minirust_run 24
  all_goals rw [Int.mul_comm i sz] at *
  all_goals (first | minirust_return | minirust_return_junk)

/-- **`<Vec<T> as IndexMut<usize>>::index_mut(&mut self, i)`** with `i` below the length: the pointer to element `i`. -/
theorem vecIndexMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIndexMut.Names)  (pt : Ty) (sz al : Nat) (hb : VecIndexMut.Body prog ns pt sz al) (hp : VecIndexMut.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (cap : Nat) (n i : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      VecBuf sz al pre cap (some (kb, ab)) d →
      n ≤ cap →
      0 ≤ i →
      i < n →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + sz * i)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndexMut.Vec_index_mut ns pt sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n i d hk hslot hr h0 h1 h2 hX hdl hax hrk hB hnc hi0 hin
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hB0 := hB
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (d.length : Int) = sz * cap := by exact_mod_cast hB.length
  have e4 : (sz : Int) * n ≤ sz * cap := Int.mul_le_mul_of_nonneg_left hnc (by omega)
  have e5 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show 0 ≤ n by omega)
    omega
  have e6 : (sz : Int) * n = n * sz := Int.mul_comm ..
  have e10 : (al : Int) % al = 0 := Int.emod_self
  have e7 : (0 : Int) ≤ i * sz := Int.mul_nonneg hi0 (by omega)
  have e8 : i * sz + sz ≤ n * sz := by
    have := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    rwa [Int.add_mul, Int.one_mul] at this
  obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
  have e9 : (ab + i * sz) % (al : Int) = 0 := by
    have h2 : (sz : Int) % al = 0 := by exact_mod_cast hsa
    rw [Int.add_emod, Int.mul_emod, hab1, h2]; simp
  have hpt0 := hpt
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecDerefMut.Vec_deref_mut]
  minirust_call2 (vecDerefMut_summary o prog gp fp vp ns.VecDerefMut pt sz al h_VecDerefMut p_VecDerefMut hpt0 hsz hsa hal) entering 2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
  minirust_facts
  minirust_run 24
  all_goals rw [Int.mul_comm i sz] at *
  all_goals (first | minirust_return | minirust_return_junk)

end MiniRust.Library
