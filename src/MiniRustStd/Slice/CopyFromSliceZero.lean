import MiniRustStd.Bundles.SliceOps
import MiniRustStd.Memory.UncheckedLayout
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Calls.Walk
import MiniRustTools.Drop.Slice
import MiniRustTools.Types.SliceRef
import MiniRustTools.Types.TypedAt

/-!
# `<[T]>::copy_from_slice` of empty slices

Each of the two may be dangling (an empty `Vec`'s): one execution per case, `copyFromSlice_zero_summary` covers the four.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- `copyFromSlice_zero_summary`, one case of the two pointers. -/
theorem copyFromSlice_zero_nn (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyFromSlice.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : CopyFromSlice.Body prog ns pt sz al sz al M) (hp : CopyFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) (hM : 0 ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      SliceRef sz al pre 0 none →
      SliceRef sz al pre 0 none →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr al none ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al none ++ (u64Bytes 0).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CopyFromSlice.slice_copy_from_slice ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQs hQd
  subst hk
  minirust_open hb hp
  minirust_open h_CopyFromSliceImpl p_CopyFromSliceImpl
  minirust_open h_SliceLen p_SliceLen
  minirust_open h_SliceAsPtr p_SliceAsPtr
  minirust_open h_SliceAsMutPtr p_SliceAsMutPtr
  minirust_open h_CopyNonoverlapping p_CopyNonoverlapping
  minirust_open h_CopyShim p_CopyShim
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hz1 := Int.tdiv_nonneg (a := (al : Int)) (b := (al : Int)) (by omega) (by omega)
  have hz2 := Int.tdiv_le_self (a := (al : Int)) (al : Int) (by omega)
  have hz3 : (al : Int).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact ez
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  · clear hQs hQd
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    minirust_facts
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 40
    all_goals minirust_return_unit
/-- `copyFromSlice_zero_summary`, one case of the two pointers. -/
theorem copyFromSlice_zero_ns (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyFromSlice.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : CopyFromSlice.Body prog ns pt sz al sz al M) (hp : CopyFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) (hM : 0 ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kd : Nat) (pd : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      SliceRef sz al pre 0 none →
      SliceRef sz al pre 0 (some (kd, pd)) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr al (some (kd, pd)) ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al none ++ (u64Bytes 0).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CopyFromSlice.slice_copy_from_slice ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kd pd hk hslot hr h0 h1 h2 hQs hQd
  subst hk
  minirust_open hb hp
  minirust_open h_CopyFromSliceImpl p_CopyFromSliceImpl
  minirust_open h_SliceLen p_SliceLen
  minirust_open h_SliceAsPtr p_SliceAsPtr
  minirust_open h_SliceAsMutPtr p_SliceAsMutPtr
  minirust_open h_CopyNonoverlapping p_CopyNonoverlapping
  minirust_open h_CopyShim p_CopyShim
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hz1 := Int.tdiv_nonneg (a := (al : Int)) (b := (al : Int)) (by omega) (by omega)
  have hz2 := Int.tdiv_le_self (a := (al : Int)) (al : Int) (by omega)
  have hz3 : (al : Int).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact ez
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  · obtain ⟨ad, ald, kkd, dl, D, dr, hD, -, hpd, hmd, ⟨-, had1, had2⟩, -⟩ := hQd
    clear hQs
    subst hpd
    have hq1 := Int.tdiv_nonneg (a := ad + (dl.length : Int)) (b := (al : Int)) (by omega) (by omega)
    have hq2 := Int.tdiv_le_self (a := ad + (dl.length : Int)) (al : Int) (by omega)
    have hm1 : (ad + (dl.length : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; assumption
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    minirust_facts
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 40
    all_goals minirust_return_unit
/-- `copyFromSlice_zero_summary`, one case of the two pointers. -/
theorem copyFromSlice_zero_sn (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyFromSlice.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : CopyFromSlice.Body prog ns pt sz al sz al M) (hp : CopyFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) (hM : 0 ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (ps : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      SliceRef sz al pre 0 (some (ks, ps)) →
      SliceRef sz al pre 0 none →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr al none ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al (some (ks, ps)) ++ (u64Bytes 0).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CopyFromSlice.slice_copy_from_slice ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks ps hk hslot hr h0 h1 h2 hQs hQd
  subst hk
  minirust_open hb hp
  minirust_open h_CopyFromSliceImpl p_CopyFromSliceImpl
  minirust_open h_SliceLen p_SliceLen
  minirust_open h_SliceAsPtr p_SliceAsPtr
  minirust_open h_SliceAsMutPtr p_SliceAsMutPtr
  minirust_open h_CopyNonoverlapping p_CopyNonoverlapping
  minirust_open h_CopyShim p_CopyShim
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hz1 := Int.tdiv_nonneg (a := (al : Int)) (b := (al : Int)) (by omega) (by omega)
  have hz2 := Int.tdiv_le_self (a := (al : Int)) (al : Int) (by omega)
  have hz3 : (al : Int).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact ez
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  · obtain ⟨sa, als, kks, sl, S, sr, hS, -, hps, hms, ⟨-, hsa1, hsa2⟩, -⟩ := hQs
    clear hQd
    subst hps
    have hq3 := Int.tdiv_nonneg (a := sa + (sl.length : Int)) (b := (al : Int)) (by omega) (by omega)
    have hq4 := Int.tdiv_le_self (a := sa + (sl.length : Int)) (al : Int) (by omega)
    have hm3 : (sa + (sl.length : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; assumption
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    minirust_facts
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 40
    all_goals minirust_return_unit
/-- `copyFromSlice_zero_summary`, one case of the two pointers. -/
theorem copyFromSlice_zero_ss (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyFromSlice.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : CopyFromSlice.Body prog ns pt sz al sz al M) (hp : CopyFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) (hM : 0 ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (ps : Int) (kd : Nat) (pd : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      SliceRef sz al pre 0 (some (ks, ps)) →
      SliceRef sz al pre 0 (some (kd, pd)) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr al (some (kd, pd)) ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al (some (ks, ps)) ++ (u64Bytes 0).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CopyFromSlice.slice_copy_from_slice ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks ps kd pd hk hslot hr h0 h1 h2 hQs hQd
  subst hk
  minirust_open hb hp
  minirust_open h_CopyFromSliceImpl p_CopyFromSliceImpl
  minirust_open h_SliceLen p_SliceLen
  minirust_open h_SliceAsPtr p_SliceAsPtr
  minirust_open h_SliceAsMutPtr p_SliceAsMutPtr
  minirust_open h_CopyNonoverlapping p_CopyNonoverlapping
  minirust_open h_CopyShim p_CopyShim
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hz1 := Int.tdiv_nonneg (a := (al : Int)) (b := (al : Int)) (by omega) (by omega)
  have hz2 := Int.tdiv_le_self (a := (al : Int)) (al : Int) (by omega)
  have hz3 : (al : Int).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact ez
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  · obtain ⟨ad, ald, kkd, dl, D, dr, hD, -, hpd, hmd, ⟨-, had1, had2⟩, -⟩ := hQd
    obtain ⟨sa, als, kks, sl, S, sr, hS, -, hps, hms, ⟨-, hsa1, hsa2⟩, -⟩ := hQs
    subst hpd
    have hq1 := Int.tdiv_nonneg (a := ad + (dl.length : Int)) (b := (al : Int)) (by omega) (by omega)
    have hq2 := Int.tdiv_le_self (a := ad + (dl.length : Int)) (al : Int) (by omega)
    have hm1 : (ad + (dl.length : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; assumption
    subst hps
    have hq3 := Int.tdiv_nonneg (a := sa + (sl.length : Int)) (b := (al : Int)) (by omega) (by omega)
    have hq4 := Int.tdiv_le_self (a := sa + (sl.length : Int)) (al : Int) (by omega)
    have hm3 : (sa + (sl.length : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; assumption
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    minirust_facts
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 40
    all_goals minirust_return_unit

/-- **`<[T]>::copy_from_slice(&mut self, src)`** of two empty slices, dangling ones included: the memory is unchanged. -/
theorem copyFromSlice_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyFromSlice.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : CopyFromSlice.Body prog ns pt sz al sz al M) (hp : CopyFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) (hM : 0 ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (qs qd : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      SliceRef sz al pre 0 qs →
      SliceRef sz al pre 0 qd →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr al qd ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al qs ++ (u64Bytes 0).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CopyFromSlice.slice_copy_from_slice ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out qs qd hk hslot hr h0 h1 h2 hQs hQd
  rcases qs with _ | ⟨ks, ps⟩ <;> rcases qd with _ | ⟨kd, pd⟩
  · exact copyFromSlice_zero_nn o prog gp fp vp ns pt sz al M hb hp hpt hsz hsa hal hM pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 hQs hQd
  · exact copyFromSlice_zero_ns o prog gp fp vp ns pt sz al M hb hp hpt hsz hsa hal hM pre k r raddr x0 x1 x2 acc cf callers nb ub c out kd pd hk hslot hr h0 h1 h2 hQs hQd
  · exact copyFromSlice_zero_sn o prog gp fp vp ns pt sz al M hb hp hpt hsz hsa hal hM pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks ps hk hslot hr h0 h1 h2 hQs hQd
  · exact copyFromSlice_zero_ss o prog gp fp vp ns pt sz al M hb hp hpt hsz hsa hal hM pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks ps kd pd hk hslot hr h0 h1 h2 hQs hQd

end MiniRust.Library
