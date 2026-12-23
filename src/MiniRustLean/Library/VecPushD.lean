import MiniRustLean.Library.VecPush

/-!
# `Vec::<T>::push`, for element types that own memory

`push_mut::<T>` has one more cleanup block for such a type, the drop of the argument on unwinding, so its body is not an instance of
the one in `Library/VecPush.lean`. The statements are the same: `vecPushD_summary` with spare capacity, `vecPushD_grow_summary` for a
full `Vec`, one that was never allocated included. The memory that the elements own is part of the caller's allocations.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `Vec::<T>::push_mut(&mut self, x)`.
minirust_generic_library VecPushMutD from "rust/vec9.json" fn 54 also 64, 71, 77
  uses RawVecCapacity, RawVecGrowOne, VecAsMutPtr, MutPtrAdd, PtrWrite leaving 14
-- `Vec::<T>::push(&mut self, x)`.
minirust_generic_library VecPushD from "rust/vec9.json" fn 16 also 23, 30, 36 uses VecPushMutD

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- **`Vec::<T>::push_mut(&mut self, x)`** with spare capacity: the argument's bytes `pl` (the value `v` of type `pt`)
behind the elements, the length one more; the result is the pointer to the new element. -/
theorem vecPushMutD_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPushMutD.Names) (pt : Ty) (sz : Nat)  (hb : VecPushMutD.Body prog ns pt sz sz 8) (hp : VecPushMutD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz)
    (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (cap n : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 sz →
      TypedAt pre pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n < cap →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(d.take (sz * n) ++ (pl ++ d.drop (sz * n + sz))).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (ptrBytes kb (ab + (sz * n : Nat))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecPushMutD.Vec_push_mut ns pt sz sz 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n d hk hslot hr h0 h1 h2 hT hX hdl hax hrk hxb hB hnc
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hoff : ((n : Nat) : Int) * (sz : Nat) = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hos : sz * n + sz ≤ sz * cap := by
    have := Nat.mul_le_mul_left sz (show n + 1 ≤ cap by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hoa : sz * n % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ ((u64Bytes n).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr, vecPtr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes n).toList ++ dr).length) := by
    have : ((u64Bytes n).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT0 := hT
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := id hB
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hK] at hR
    simp at hR
  -- the header in the two shapes of the callees, out of the executor's way
  have hXs : Unit → _ := fun _ => hX
  have hXs2 : Unit → _ := fun _ => hX2
  clear hX2
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hel : (ab + (pl.length * n : Nat)) % 8 = 0 := by
    have h : ((pl.length * n : Nat) : Int) % 8 = 0 := by exact_mod_cast hoa
    have h1 := hab.1; omega
  generalize hoffd : pl.length * n = off at *
  have hpa0 : 0 < vecAddr 8 (some (kb, ab)) := hab.2.1
  have hpa1 : vecAddr 8 (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; show ab < _; omega
  minirust_facts
  simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RawVecCapacity.RawVec_capacity]
  have hX2 := hXs2 ()
  minirust_call2 (rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity pl.length hsz hsz2 h_RawVecCapacity p_RawVecCapacity (ptrBytes kb ab) rfl) entering 2
  clear hX2
  simp only [soloMachine, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd pl.length h_MutPtrAdd p_MutPtrAdd 8 hal n off (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  minirust_call2 (ptrWrite_summary o prog gp fp vp ns.PtrWrite pt h_PtrWrite p_PtrWrite pl.length 8 hpt0 hsz hsz2 hal v pl rfl off) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_facts
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`Vec::<T>::push_mut(&mut self, x)`** of a full buffer, one that was never allocated included: the capacity becomes
`growCap`, the buffer a new heap allocation `kn` with the old bytes `d`, then the argument's; the old buffer is freed. -/
theorem vecPushMutD_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPushMutD.Names) (pt : Ty) (sz : Nat)  (hb : VecPushMutD.Body prog ns pt sz sz 8) (hp : VecPushMutD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz)
    (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 sz →
      TypedBeside pre kx p pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 p) cap ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz 8 pre cap p d →
      sz * growCap sz cap (cap + 1) < 4611686018427387904 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (cap + 1) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (cap + 1))) ∧
          CallExitH prog gp fp vp ((vecFree pre 8 p d).set kx ⟨(dl ++ vecHdr (growCap sz cap (cap + 1)) (ptrBytes kn an) (cap + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (ptrBytes kn (an + d.length)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ (pl ++ List.replicate ((sz * growCap sz cap (cap + 1)).toNat - d.length - sz) (AbstractByte.Uninit : AbstractByte BasicProvenance))).toArray,
              an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecPushMutD.Vec_push_mut ns pt sz sz 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 hTB hX hdl hax hrk hxb hB hsg
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hT := hTB.self
  have hc3 : (cap : Int) + 1 < 4611686018427387904 := by
    have h1 : (cap : Int) + 1 ≤ growCap sz cap (cap + 1) := le_growCap ..
    have h2 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ growCap sz cap (cap + 1) by omega)
    omega
  have hdl' : d.length = sz * cap := hB.length
  have hgc : (cap : Int) + 1 ≤ growCap sz cap (cap + 1) := le_growCap ..
  have hgs : (sz : Int) * cap + sz ≤ sz * growCap sz cap (cap + 1) := by
    have := Int.mul_le_mul_of_nonneg_left hgc (show (0 : Int) ≤ sz by omega)
    rwa [Int.mul_add, Int.mul_one] at this
  have hgd : (d.length : Int) = sz * cap := by exact_mod_cast hdl'
  have hoa : d.length % 8 = 0 := by rw [hdl', Nat.mul_mod, hsa]; simp
  have hoff : ((cap : Nat) : Int) * (sz : Nat) = ((d.length : Nat) : Int) := by rw [hgd]; exact Int.mul_comm ..
  have hp0 : 0 < vecAddr 8 p := by rcases p with _ | ⟨kb, ab⟩ <;> [exact e0; exact hB.2.2.2.1.2.1]
  have hp1 : vecAddr 8 p < 18446744073709551616 := by
    rcases p with _ | ⟨kb, ab⟩ <;> [(show ((8 : Nat) : Int) < _; omega); (have := hB.2.2.2.1.2.2; show ab < _; omega)]
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr 8 p ++ ((u64Bytes cap).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes cap).toList ++ dr).length) := by
    have : ((u64Bytes cap).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT0 := hT
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hgg : Unit → pl.length * growCap pl.length cap (cap + 1) < 4611686018427387904 := fun _ => hsg
  have hgs' : Unit → (pl.length : Int) * cap + pl.length ≤ pl.length * growCap pl.length cap (cap + 1) := fun _ => hgs
  -- the header in the two shapes of the callees, out of the executor's way
  have hXs : Unit → _ := fun _ => hX
  have hXs2 : Unit → _ := fun _ => hX2
  clear hX2 hsg hgs
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr 8 p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr 8 p, vecPtr_length 8 p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RawVecCapacity.RawVec_capacity]
  have hX2 := hXs2 ()
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 a6 a7 a8 => rawVecCapacity_summary o prog gp fp vp ns.RawVecCapacity pl.length hsz hsz2 h_RawVecCapacity p_RawVecCapacity (vecPtr 8 p) (vecPtr_length ..) pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl ((u64Bytes cap).toList ++ dr) cap a0 a1 a2 a3 a4 a5 a6 a7 a8 hc2
  minirust_call2 hC entering 2
  clear hX2
  simp only [soloMachine, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [RawVecGrowOne.RawVec_grow_one]
  have hX2 := hXs2 ()
  have hsg := hgg ()
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out => rawVecGrowOne_summary o prog gp fp vp ns.RawVecGrowOne pl.length 8 hsz hsz2 hal h_RawVecGrowOne p_RawVecGrowOne pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl ((u64Bytes cap).toList ++ dr) p cap d
  minirust_call_h hC entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  have han64 : an < 18446744073709551616 := by
    have h1 := hgs' ()
    have h2 : (0 : Int) ≤ pl.length * cap := Int.mul_nonneg (by omega) (by omega)
    omega
  clear hX2
  simp only [vecFree_append hB.lt_length] at ⊢
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hsl : ∀ L X, (vecFree pre 8 p d ++ L).set kx X = (vecFree pre 8 p d).set kx X ++ L := fun L X =>
    List.set_append_left _ _ (by rw [vecFree_length]; exact hkxl)
  simp only [hsl] at ⊢
  have hR1 : (vecFree pre 8 p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hlen1 : (vecFree pre 8 p d).length = pre.length := vecFree_length ..
  obtain ⟨m1, hm1⟩ : ∃ m, m = (vecFree pre 8 p d).set kx ⟨(dl ++ (u64Bytes (growCap pl.length cap (cap + 1))).toList ++ ptrBytes kn an ++ ((u64Bytes cap).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  have hR2 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, hR1]
  have hlen2 : m1.length = pre.length := by rw [hm1, List.length_set, hlen1]
  rw [hR] at hR2
  simp only [← hm1] at ⊢
  have hlk : List.length m1 = List.length pre := hlen2
  have hX2 : m1[kx]? = some ⟨(dl ++ vecHdr (growCap pl.length cap (cap + 1)) (vecPtr 8 (some (kn, an))) cap ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hm1, List.getElem?_set_self (by rw [hlen1]; exact hkxl)]; simp [vecHdr, vecPtr]
  have hTm := hTB m1 hlen2 fun i h1 h2 => by rw [hm1, List.getElem?_set_ne (Ne.symm h1), vecFree_get h2]
  obtain ⟨-, -, hchk, -, -⟩ := id hTm
  have hX3 := hX2
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX3
  have hXs3 : Unit → _ := fun _ => hX2
  have hm2 : Unit → _ := fun _ => hm1
  clear hX2 hm1 hR1 hX hB hTB hsl
  have hgc' : Unit → _ := fun _ => hgc
  clear hlk hlen1
  simp only [← hlen2] at *
  have hpa0 : 0 < vecAddr 8 (some (kn, an)) := ha1
  have hpa1 : vecAddr 8 (some (kn, an)) < 18446744073709551616 := han64
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  rw [push_index_13] at hkn
  subst hkn
  generalize growCap pl.length cap (cap + 1) = nc at *
  generalize hns : (pl.length : Int) * nc = nsz at *
  have hgs := hgs' ()
  have hsg := hgg ()
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs3 ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  have hnl : (d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).length = nsz.toNat := by
    simp; omega
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd pl.length h_MutPtrAdd p_MutPtrAdd 8 hal cap d.length (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  have hnl2 : d.length + pl.length ≤ (d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).length := by rw [hnl]; omega
  minirust_call2 (ptrWrite_summary o prog gp fp vp ns.PtrWrite pt h_PtrWrite p_PtrWrite pl.length 8 hpt0 hsz hsz2 hal v pl rfl d.length) entering 3
  have hbuf : (d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).take d.length ++ (pl ++ (d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).drop (d.length + pl.length)) =
      d ++ (pl ++ List.replicate (nsz.toNat - d.length - pl.length) .Uninit) := by
    rw [List.take_left, ← List.drop_drop, List.drop_left, List.drop_replicate]
  simp only [hbuf] at ⊢
  minirust_store
  simp only [soloMachine, ptrBytes] at ⊢
  have hel : (an + (d.length : Int)) % 8 = 0 := by
    have h : ((d.length : Nat) : Int) % 8 = 0 := by exact_mod_cast hoa
    omega
  have hfit : d.length + pl.length ≤ nsz.toNat := hnl ▸ hnl2
  minirust_facts
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  have hg : ((vecFree pre 8 p d).set kx ⟨(dl ++ vecHdr (nc) (ptrBytes kn0 an) (cap + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) =
      m1.set kx ⟨(dl ++ vecHdr nc (ptrBytes kn0 an) (cap + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hm2 (), List.set_set]
  subst hk0
  simp only [vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hg ⊢
  rw [hg]
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

/-- **`Vec::<T>::push(&mut self, x)`** with spare capacity: the argument's bytes `pl` (the value `v` of type `pt`)
behind the elements, the length one more. -/
theorem vecPushD_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPushD.Names) (pt : Ty) (sz : Nat)  (hb : VecPushD.Body prog ns pt sz sz 8) (hp : VecPushD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz)
    (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (cap n : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 sz →
      TypedAt pre pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz 8 pre cap (some (kb, ab)) d →
      n < cap →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(d.take (sz * n) ++ (pl ++ d.drop (sz * n + sz))).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecPushD.Vec_push ns pt sz sz 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap n d hk hslot hr h0 h1 h2 hT hX hdl hax hrk hxb hB hnc
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT0 := hT
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hrb : r ≠ kb := hB.ne_slot hslot kb ab rfl
  have hXs : Unit → _ := fun _ => hX
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have hab := hB.2.2.2.1
  have hdl' := hB.2.2.2.2
  obtain ⟨m1, hm1⟩ : ∃ m, m = ((pre.set kb ⟨(d.take (pl.length * n) ++ (pl ++ d.drop (pl.length * n + pl.length))).toArray, ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) := ⟨_, rfl⟩
  rw [← hm1]
  have hms : Unit → _ := fun _ => hm1
  clear hm1
  minirust_facts
  simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecPushMutD.Vec_push_mut]
  clear hX
  have hX := hXs ()
  minirust_call2 (vecPushMutD_summary o prog gp fp vp ns.VecPushMutD pt pl.length h_VecPushMutD p_VecPushMutD hpt0 hsz hsz2 v pl rfl hsa) entering 3
  clear hX
  have hkxl := (List.getElem?_eq_some_iff.mp (hXs ())).1
  have hs1 : ∀ L X, (pre ++ L).set kb X = pre.set kb X ++ L := fun L X => List.set_append_left _ _ hkbl
  have hs2 : ∀ L X Y, (pre.set kb Y ++ L).set kx X = (pre.set kb Y).set kx X ++ L := fun L X Y =>
    List.set_append_left _ _ (by rw [List.length_set]; exact hkxl)
  have hm1 := hms ()
  simp only [hs1, hs2, ← hm1] at ⊢
  have hos : pl.length * n + pl.length ≤ pl.length * cap := by
    have := Nat.mul_le_mul_left pl.length (show n + 1 ≤ cap by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hel : (ab + (pl.length * n : Nat)) % 8 = 0 := by
    have h : ((pl.length * n : Nat) : Int) % 8 = 0 := by exact_mod_cast (by rw [Nat.mul_mod, hsa]; simp : pl.length * n % 8 = 0)
    have h1 := hab.1; omega
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, List.getElem?_set_ne hrb.symm]
  have hK1 : m1[kb]? = some ⟨(d.take (pl.length * n) ++ (pl ++ d.drop (pl.length * n + pl.length))).toArray, ab, 8, .Heap, true, ()⟩ := by
    rw [hm1, List.getElem?_set_ne hxb, List.getElem?_set_self hkbl]
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set, List.length_set]
  have hd1 : (d.take (pl.length * n) ++ (pl ++ d.drop (pl.length * n + pl.length))).length = d.length := by
    simp; omega
  generalize d.take (pl.length * n) ++ (pl ++ d.drop (pl.length * n + pl.length)) = d1 at *
  rw [hR] at hR1
  generalize pl.length * n = off at *
  clear hm1 hms hB hs1 hs2 hT0 hXs
  simp only [← hlen1] at *
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  have hsr : m1.set r ⟨#[], raddr, 1, .Stack, true, ()⟩ = m1 := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hR1
    rw [← h2]; exact List.set_getElem_self h1
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [hsr]
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      true_and]
    repeat' apply And.intro
    all_goals assumption)

/-- **`Vec::<T>::push(&mut self, x)`** of a full buffer, one that was never allocated included: the capacity becomes
`growCap`, the buffer a new heap allocation `kn` with the old bytes `d`, then the argument's; the old buffer is freed. -/
theorem vecPushD_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPushD.Names) (pt : Ty) (sz : Nat)  (hb : VecPushD.Body prog ns pt sz sz 8) (hp : VecPushD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz)
    (hsa : sz % 8 = 0) :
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
      LocalAddr x2 8 sz →
      TypedBeside pre kx p pt v pl →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr 8 p) cap ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz 8 pre cap p d →
      sz * growCap sz cap (cap + 1) < 4611686018427387904 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (cap + 1) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (cap + 1))) ∧
          CallExitH prog gp fp vp ((vecFree pre 8 p d).set kx ⟨(dl ++ vecHdr (growCap sz cap (cap + 1)) (ptrBytes kn an) (cap + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ (pl ++ List.replicate ((sz * growCap sz cap (cap + 1)).toNat - d.length - sz) (AbstractByte.Uninit : AbstractByte BasicProvenance))).toArray,
              an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecPushD.Vec_push ns pt sz sz 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 hTB hX hdl hax hrk hxb hB hsg
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hT := hTB.self
  have hc3 : (cap : Int) + 1 < 4611686018427387904 := by
    have h1 : (cap : Int) + 1 ≤ growCap sz cap (cap + 1) := le_growCap ..
    have h2 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ growCap sz cap (cap + 1) by omega)
    omega
  have hdl' : d.length = sz * cap := hB.length
  have hgc : (cap : Int) + 1 ≤ growCap sz cap (cap + 1) := le_growCap ..
  have hgs : (sz : Int) * cap + sz ≤ sz * growCap sz cap (cap + 1) := by
    have := Int.mul_le_mul_of_nonneg_left hgc (show (0 : Int) ≤ sz by omega)
    rwa [Int.mul_add, Int.mul_one] at this
  have hgd : (d.length : Int) = sz * cap := by exact_mod_cast hdl'
  have hoa : d.length % 8 = 0 := by rw [hdl', Nat.mul_mod, hsa]; simp
  have hoff : ((cap : Nat) : Int) * (sz : Nat) = ((d.length : Nat) : Int) := by rw [hgd]; exact Int.mul_comm ..
  have hp0 : 0 < vecAddr 8 p := by rcases p with _ | ⟨kb, ab⟩ <;> [exact e0; exact hB.2.2.2.1.2.1]
  have hp1 : vecAddr 8 p < 18446744073709551616 := by
    rcases p with _ | ⟨kb, ab⟩ <;> [(show ((8 : Nat) : Int) < _; omega); (have := hB.2.2.2.1.2.2; show ab < _; omega)]
  have hX2 : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr 8 p ++ ((u64Bytes cap).toList ++ dr)).toArray,
      ax, 8, kd, true, ()⟩ := by rw [hX]; simp [vecHdr]
  have hax2 : BoxAddr ax (dl.length + 16 + ((u64Bytes cap).toList ++ dr).length) := by
    have : ((u64Bytes cap).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [this]; convert hax using 1; omega
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT0 := hT
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hgs' : Unit → (pl.length : Int) * cap + pl.length ≤ pl.length * growCap pl.length cap (cap + 1) := fun _ => hgs
  have hgg : Unit → pl.length * growCap pl.length cap (cap + 1) < 4611686018427387904 := fun _ => hsg
  have hXs : Unit → _ := fun _ => hX
  clear hX2 hsg hgs
  minirust_facts
  simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecPushMutD.Vec_push_mut]
  have hsg := hgg ()
  have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => vecPushMutD_grow_summary o prog gp fp vp ns.VecPushMutD pt pl.length h_VecPushMutD p_VecPushMutD hpt0 hsz hsz2 v pl rfl hsa pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hsg
  minirust_call_h hC entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  simp only [vecFree_append hB.lt_length] at ⊢
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hsl : ∀ L X, (vecFree pre 8 p d ++ L).set kx X = (vecFree pre 8 p d).set kx X ++ L := fun L X =>
    List.set_append_left _ _ (by rw [vecFree_length]; exact hkxl)
  simp only [hsl] at ⊢
  have hR1 : (vecFree pre 8 p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hlen1 : (vecFree pre 8 p d).length = pre.length := vecFree_length ..
  obtain ⟨m1, hm1⟩ : ∃ m, m = ((vecFree pre 8 p d).set kx ⟨(dl ++ vecHdr (growCap pl.length cap (cap + 1)) (ptrBytes kn an) (cap + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩) := ⟨_, rfl⟩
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
  clear hsr hlen1 hX hB hTB hsl hR1 hXs
  simp only [← hlen2] at *
  have hel : (an + (d.length : Nat)) % 8 = 0 := by
    have h : ((d.length : Nat) : Int) % 8 = 0 := by exact_mod_cast hoa
    omega
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  rw [push_index_6] at hkn
  subst hkn
  have hgs := hgs' ()
  generalize hns : (pl.length : Int) * growCap pl.length cap (cap + 1) = nsz at *
  have hnl : (d ++ (pl ++ List.replicate (nsz.toNat - d.length - pl.length) (AbstractByte.Uninit : AbstractByte BasicProvenance))).length = nsz.toNat := by
    simp; omega
  have hfit : d.length + pl.length ≤ nsz.toNat := by have := hnl; simp at this; omega
  obtain ⟨dn, hdn⟩ : ∃ x, x = d ++ (pl ++ List.replicate (nsz.toNat - d.length - pl.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)) := ⟨_, rfl⟩
  rw [← hdn] at hnl
  simp only [← hdn] at ⊢
  have hdn' : Unit → _ := fun _ => hdn
  clear hdn
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  subst hk0
  have hm1 := hms ()
  simp only [ptrBytes, List.append_assoc] at hm1 ⊢
  rw [← hm1]
  unfold CallExitH
  rw [hsr' ()]
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup
    rw [hdn' ()]

end MiniRust.Library
