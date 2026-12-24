import MiniRustLean.Library.SlicePositionNilZero
import MiniRustLean.Proof.Tidy

/-!
# `slice::Iter::position` on an iterator over no elements

`slicePosition_nil`: `None`, and the closure is not called. The iterator can be one over an empty slice that points into no allocation.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `slicePosition_nil`: an environment, a pointer into no allocation. -/
theorem slicePosition_nil_env_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SlicePosition.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty))
    (hb : SlicePosition.Body prog ns es ea pt sz al fl sz) (hp : SlicePosition.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hes : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hsz2 : sz ≤ 9223372036854775807) (hz : es ≠ 0) :
    PosNil o prog gp fp vp ns es ea pt sz al fl none := by
  intro P L jx ax kd dl dr eb vE k r raddr x0 x1 x2 acc cf callers nb ub c out hq0 hq1 hk hslot hrl hr h0 h1 h2 hL hrx hdl hax heb hE
  have hb0 := hb
  have hp0 := hp
  have hpt0 := hpt
  have hX : (P ++ L)[P.length + jx]? = some ⟨(dl ++ (vecPtr al none ++ vecPtr al none) ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hL]
  replace hE := hE.append L
  have hne : eb ≠ [] := by rintro rfl; exact hz heb.symm
  subst heb
  clear hz hL hrl
  generalize P ++ L = A at *
  generalize P.length + jx = kx at *
  subst hk
  have hkxl : kx < A.length := (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hrl', hR⟩ := hslot.elim16
  minirust_open hb hp
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  have hN := sliceIterNext_none o prog gp fp vp ns.SliceIterNext pt sz al h_SliceIterNext p_SliceIterNext hpt0 hsz hsa hal
  have hX0 : Unit → _ := fun _ => hX
  have hNx := fun (L : List Allocation) k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 =>
    hN (A ++ L) k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr none h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkxl]; exact hX0 ()) hdl hax h6 hq0 hq1
  clear hN
  simp only [T, x86_64] at hpt
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) ≤ 9223372036854775807 := by exact_mod_cast hsz2
  have hd0 : (0 : Int).tdiv sz = 0 := Int.zero_tdiv _
  have hm0 : (0 : Int).tmod sz = 0 := Int.zero_tmod _
  have ep := hal.pow2
  have hep := hea.pow2
  have he0 := hea.pos
  have he1 := hea.le
  simp only [vecPtr, vecAddr, ptrBytes, u64Bytes, optPtrBytes_none, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX hq0 hq1
  try simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_to [SliceIterNext.Iter_next]
  minirust_call' hNx entering 2
  simp only [soloMachine, optPtrBytes_none, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
    Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_exit

/-- `slicePosition_nil`: an environment, a pointer into an allocation. -/
theorem slicePosition_nil_env_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SlicePosition.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty))
    (hb : SlicePosition.Body prog ns es ea pt sz al fl sz) (hp : SlicePosition.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hes : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hsz2 : sz ≤ 9223372036854775807) (hz : es ≠ 0) (ks : Nat) (a : Int) :
    PosNil o prog gp fp vp ns es ea pt sz al fl (some (ks, a)) := by
  intro P L jx ax kd dl dr eb vE k r raddr x0 x1 x2 acc cf callers nb ub c out hq0 hq1 hk hslot hrl hr h0 h1 h2 hL hrx hdl hax heb hE
  have hb0 := hb
  have hp0 := hp
  have hpt0 := hpt
  have hX : (P ++ L)[P.length + jx]? = some ⟨(dl ++ (vecPtr al (some (ks, a)) ++ vecPtr al (some (ks, a))) ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hL]
  replace hE := hE.append L
  have hne : eb ≠ [] := by rintro rfl; exact hz heb.symm
  subst heb
  clear hz hL hrl
  generalize P ++ L = A at *
  generalize P.length + jx = kx at *
  subst hk
  have hkxl : kx < A.length := (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hrl', hR⟩ := hslot.elim16
  minirust_open hb hp
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  have hN := sliceIterNext_none o prog gp fp vp ns.SliceIterNext pt sz al h_SliceIterNext p_SliceIterNext hpt0 hsz hsa hal
  have hX0 : Unit → _ := fun _ => hX
  have hNx := fun (L : List Allocation) k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 =>
    hN (A ++ L) k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr (some (ks, a)) h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkxl]; exact hX0 ()) hdl hax h6 hq0 hq1
  clear hN
  simp only [T, x86_64] at hpt
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) ≤ 9223372036854775807 := by exact_mod_cast hsz2
  have hd0 : (0 : Int).tdiv sz = 0 := Int.zero_tdiv _
  have hm0 : (0 : Int).tmod sz = 0 := Int.zero_tmod _
  have ep := hal.pow2
  have hep := hea.pow2
  have he0 := hea.pos
  have he1 := hea.le
  simp only [vecPtr, vecAddr, ptrBytes, u64Bytes, optPtrBytes_none, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX hq0 hq1
  try simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_to [SliceIterNext.Iter_next]
  minirust_call' hNx entering 2
  simp only [soloMachine, optPtrBytes_none, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
    Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_exit

/-- `it.position(p)` on an iterator over no elements: `None`; `p` is not called. -/
theorem slicePosition_nil (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SlicePosition.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty))
    (hb : SlicePosition.Body prog ns es ea pt sz al fl sz) (hp : SlicePosition.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hes : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hsz2 : sz ≤ 9223372036854775807)
    :
    ∀ (q : Option (Nat × Int)) (P L : List Allocation) (jx : Nat) (ax : Int) (kd : AllocationKind) (dl dr eb : Bytes)
      (vE : Val BasicMemory) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      0 < vecAddr al q → vecAddr al q < 18446744073709551616 →
      (P ++ L).length = k → RetSlot (P ++ L) r raddr 16 8 → P.length ≤ r →
      LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 ea es →
      L[jx]? = some ⟨(dl ++ (vecPtr al q ++ vecPtr al q) ++ dr).toArray, ax, 8, kd, true, ()⟩ → P.length + jx ≠ r →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) →
      eb.length = es → TypedAt P (.Tuple fl ⟨es, ea, none⟩ none) vE eb →
      Reaches o (CallExit prog gp fp vp (P ++ L) r raddr 8 (optU64Bytes none) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ L ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
              ⟨(ptrBytes (P.length + jx) (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨eb.toArray, x2, ea, .Stack, true, ()⟩])
          acc (callFrame2 (SlicePosition.Iter_position ns es ea pt sz al fl sz) 17 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro q
  have h : PosNil o prog gp fp vp ns es ea pt sz al fl q := by
    by_cases h0 : es = 0
    · rcases q with _ | ⟨ks, a⟩
      · exact slicePosition_nil_zero_none o prog gp fp vp ns es ea pt sz al fl hb hp hpt hsz hsa hal hea hes hesa hsz2 h0
      · exact slicePosition_nil_zero_some o prog gp fp vp ns es ea pt sz al fl hb hp hpt hsz hsa hal hea hes hesa hsz2 h0 ks a
    · rcases q with _ | ⟨ks, a⟩
      · exact slicePosition_nil_env_none o prog gp fp vp ns es ea pt sz al fl hb hp hpt hsz hsa hal hea hes hesa hsz2 h0
      · exact slicePosition_nil_env_some o prog gp fp vp ns es ea pt sz al fl hb hp hpt hsz hsa hal hea hes hesa hsz2 h0 ks a
  exact h

end MiniRust.Library
