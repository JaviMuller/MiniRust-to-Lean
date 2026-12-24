import MiniRustLean.Library.VecExtendGrow
import MiniRustLean.Library.VecTruncate
import MiniRustLean.Proof.Return

/-!
# `Vec::<T>::resize`, for every element type that owns nothing

One theorem per case: to at most the length (`truncate`), within the capacity, and with growth (`extend_with`). `T`'s own `clone` is
an argument (`RefCallTo`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `Vec::<T>::resize(&mut self, new_len, value)`; `T::clone` stays a parameter.
minirust_generic_library VecResize from "rust/vec3.json" fn 12 also 32, 52 uses VecLen, VecTruncate, ExtendWith

/-- **`Vec::<T>::resize(&mut self, hi, value)`**, `hi` at most the length, for a `T` that owns nothing: the length changes, the buffer
does not. -/
theorem vecResize_shrink_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecResize.Names) (pt : Ty) (M : Int) (sz al : Nat) (hb : VecResize.Body prog ns pt M sz al sz al) (hp : VecResize.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (len : Nat) (hM : (len : Int) ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap : Nat) (hi : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 al sz →
      0 ≤ hi ∧ hi ≤ len →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      len ≤ cap →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dl ++ vecHdr cap (vecPtr al p) hi ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes hi, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, al, .Stack, true, ()⟩])
          acc ({ func := VecResize.Vec_resize ns pt M sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr p cap hi d hk hslot hr h0 h1 h2 h3 hhi hX hdl hax hrk hxb hB hlc
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  obtain ⟨m1, hm1⟩ : ∃ m, m = pre.set kx ⟨(dl ++ vecHdr cap (vecPtr al p) hi ++ dr).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
  rw [← hm1]
  have hms : Unit → _ := fun _ => hm1
  clear hm1
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hXs : Unit → _ := fun _ => hX
  have hh0 : 0 ≤ hi := hhi.1
  have hhn : hi ≤ len := hhi.2
  have hh1 : hi < 18446744073709551616 := by omega
  clear hhi
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  clear hX
  have hX := hXs ()
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 a6 a7 a8 => vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap len a0 a1 a2 a3 a4 a5 a6 a7 a8 (by omega) hM (by omega)
  minirust_call2 hC entering 2
  clear hC hX
  have hX := hXs ()
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [VecTruncate.Vec_truncate]
  clear hX
  have hX := hXs ()
  minirust_call2 (vecTruncate_summary o prog gp fp vp ns.VecTruncate pt pl.length al h_VecTruncate p_VecTruncate hpt0 hsz hsa hal) entering 3
  clear hX
  have hsl : ∀ L X, (pre ++ L).set kx X = pre.set kx X ++ L := fun L X => List.set_append_left _ _ hkxl
  simp only [hsl] at ⊢
  have hm1 := hms ()
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set]
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk]
  rw [hR] at hR1
  simp only [← hm1] at ⊢
  clear hm1 hms hsl hB hR hXs
  simp only [← hlen1] at *
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  minirust_return_unit

/-- **`Vec::<T>::resize(&mut self, len + n, value)`**, `n > 0`, within the capacity: `n` copies of `value` behind the elements. -/
theorem vecResize_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecResize.Names) (pt : Ty) (M : Int) (sz al : Nat) (hb : VecResize.Body prog ns pt M sz al sz al) (hp : VecResize.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.ExtendWith.impls_clone sz al pt sz al pl pl)
    (len n : Nat) (hM : (len : Int) ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap : Nat) (hi : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 al sz →
      hi = len + n →
      0 < n →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz al pre cap (some (kb, ab)) d →
      len + n ≤ cap →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(fillBytes d pl (sz * len) n).toArray, ab, al, .Heap, true, ()⟩).set kx
          ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes hi, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, al, .Stack, true, ()⟩])
          acc ({ func := VecResize.Vec_resize ns pt M sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab cap hi d hk hslot hr h0 h1 h2 h3 hhi hn0 hX hdl hax hrk hxb hB hlc
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  obtain ⟨m1, hm1⟩ : ∃ m, m = ((pre.set kb ⟨(fillBytes d pl (sz * len) n).toArray, ab, al, .Heap, true, ()⟩).set kx
          ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩) := ⟨_, rfl⟩
  rw [← hm1]
  have hms : Unit → _ := fun _ => hm1
  clear hm1
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hXs : Unit → _ := fun _ => hX
  have hhis : Unit → hi = len + n := fun _ => hhi
  have hh0 : 0 ≤ hi := by omega
  have hh1 : hi < 18446744073709551616 := by omega
  have hhn : (len : Int) < hi := by omega
  clear hhi
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al (some (kb, ab)) = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al (some (kb, ab)), vecPtr_length al (some (kb, ab)) with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  clear hX
  have hX := hXs ()
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 a6 a7 a8 => vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr (some (kb, ab)) cap len a0 a1 a2 a3 a4 a5 a6 a7 a8 (by omega) hM (by omega)
  minirust_call2 hC entering 2
  clear hC hX
  have hX := hXs ()
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [ExtendWith.Vec_extend_with]
  rw [show hi - (len : Int) = n by have := hhis (); omega]
  clear hX
  have hX := hXs ()
  minirust_call2 (extendWith_summary o prog gp fp vp ns.ExtendWith pt pl.length al M h_ExtendWith p_ExtendWith hsz hsz2 hal hpt0 hsa v pl rfl hT0 hcl len n hM) entering 4
  clear hX
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have hs1 : ∀ L X, (pre ++ L).set kb X = pre.set kb X ++ L := fun L X => List.set_append_left _ _ hkbl
  have hs2 : ∀ L X Y, (pre.set kb Y ++ L).set kx X = (pre.set kb Y).set kx X ++ L := fun L X Y =>
    List.set_append_left _ _ (by rw [List.length_set]; exact hkxl)
  have hm1 := hms ()
  have hrb : r ≠ kb := hB.ne_slot hslot kb ab rfl
  have hR1 : m1[r]? = pre[r]? := by rw [hm1, List.getElem?_set_ne hrk, List.getElem?_set_ne hrb.symm]
  have hlen1 : m1.length = pre.length := by rw [hm1, List.length_set, List.length_set]
  rw [hR] at hR1
  simp only [hs1, hs2, ← hm1] at ⊢
  clear hm1 hms hs1 hs2 hB hR hXs
  simp only [← hlen1] at *
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  minirust_return_unit

/-- The index of the new buffer after `extend_with` in `resize`'s frame. -/
theorem resize_index_grow (P A J : Nat) : P + (A + 8 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + J = P + (A + (J + 15)) := by omega

/-- **`Vec::<T>::resize(&mut self, len + n, value)`** when the capacity does not suffice, a buffer that was never allocated included:
the capacity becomes `growCap`, the buffer a new heap allocation `kn` with the old bytes, then `n` copies of `value`. -/
theorem vecResize_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecResize.Names) (pt : Ty) (M : Int) (sz al : Nat) (hb : VecResize.Body prog ns pt M sz al sz al) (hp : VecResize.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.ExtendWith.impls_clone sz al pt sz al pl pl)
    (len n : Nat) (hM : (len : Int) ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap : Nat) (hi : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 al sz →
      hi = len + n →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      len ≤ cap →
      cap < len + n →
      sz * growCap sz cap (len + n) ≤ 9223372036854775800 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + n) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (len + n))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ vecHdr (growCap sz cap (len + n)) (ptrBytes kn an) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some ⟨(fillBytes (d ++ List.replicate ((sz * growCap sz cap (len + n)).toNat - d.length)
              (AbstractByte.Uninit : AbstractByte BasicProvenance)) pl (sz * len) n).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes hi, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, al, .Stack, true, ()⟩])
          acc ({ func := VecResize.Vec_resize ns pt M sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr p cap hi d hk hslot hr h0 h1 h2 h3 hhi hX hdl hax hrk hxb hB hlc hlt hsg
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hcs : (len : Int) + n < 9223372036854775808 := by
    have h1 : (len : Int) + n ≤ growCap sz cap (len + n) := le_growCap ..
    have h2 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ growCap sz cap (len + n) by omega)
    omega
  have hgg : Unit → sz * growCap sz cap (len + n) ≤ 9223372036854775800 := fun _ => hsg
  clear hsg
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hXs : Unit → _ := fun _ => hX
  have hhis : Unit → hi = len + n := fun _ => hhi
  have hh0 : 0 ≤ hi := by omega
  have hh1 : hi < 18446744073709551616 := by omega
  have hhn : (len : Int) < hi := by omega
  clear hhi
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  clear hX
  have hX := hXs ()
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 a6 a7 a8 => vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap len a0 a1 a2 a3 a4 a5 a6 a7 a8 (by omega) hM (by omega)
  minirust_call2 hC entering 2
  clear hC hX
  have hX := hXs ()
  simp only [vecHdr, hq, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [ExtendWith.Vec_extend_with]
  rw [show hi - (len : Int) = n by have := hhis (); omega]
  clear hX
  have hX := hXs ()
  have hsg := hgg ()
  have hC := fun pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => extendWith_grow_summary o prog gp fp vp ns.ExtendWith pt pl.length al M h_ExtendWith p_ExtendWith hsz hsz2 hal hpt0 hsa v pl rfl hT0 hcl len n hM pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr p cap d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 
  minirust_call_h hC entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  simp only [vecFree_append hB.lt_length] at ⊢
  have hsl : ∀ L X, (vecFree pre al p d ++ L).set kx X = (vecFree pre al p d).set kx X ++ L := fun L X =>
    List.set_append_left _ _ (by rw [vecFree_length]; exact hkxl)
  simp only [hsl] at ⊢
  have hR1 : (vecFree pre al p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hlen1 : (vecFree pre al p d).length = pre.length := vecFree_length ..
  obtain ⟨m1, hm1⟩ : ∃ m, m = ((vecFree pre al p d).set kx ⟨(dl ++ vecHdr (growCap pl.length cap (len + n)) (ptrBytes kn an) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩) := ⟨_, rfl⟩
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
  clear hsr hlen1 hX hB hsl hR1 hXs hC
  simp only [← hlen2] at *
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  rw [resize_index_grow] at hkn
  subst hkn
  generalize hns : (pl.length : Int) * growCap pl.length cap (len + n) = nsz at *
  obtain ⟨dn, hdn⟩ : ∃ x, x = fillBytes (d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)) pl (pl.length * len) n := ⟨_, rfl⟩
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
