import MiniRustStd.Bundles.Slice
import MiniRustStd.Memory.UncheckedLayout
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Drop.Slice
import MiniRustTools.Types.SliceRef
import MiniRustTools.Types.TypedAt

/-!
# `<slice::Iter<T> as Iterator>::next`, for every element type

One theorem per outcome: `_some` (at least one element left: the pointer to it, and the iterator over the others) and `_none`.
The iterator is the pair of its first element's address and its end's, at offset `dl.length` of an allocation.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`<slice::Iter<T> as Iterator>::next(&mut self)`** of an iterator over `m + 1` elements at `a`: `Some` of the pointer to
the first one, the iterator over the `m` others. -/
theorem sliceIterNext_some_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIterNext.Names) (pt : Ty) (sz al : Nat) (hb : SliceIterNext.Body prog ns sz al pt sz) (hp : SliceIterNext.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (ks : Nat) (a : Int) (m : Nat),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ (ptrBytes ks a ++ ptrBytes ks (a + sz * (m + 1))) ++ dr).toArray, ax, ab, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      SliceRef sz al pre (m + 1) (some (ks, a)) →
      ks ≠ r →
      ks ≠ kx →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dl ++ (ptrBytes ks (a + sz) ++ ptrBytes ks (a + sz * (m + 1))) ++ dr).toArray, ax, ab, kd, true, ()⟩) r raddr 8 (ptrBytes ks a).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceIterNext.Iter_next ns sz al pt sz) 16 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr ks a m hk hslot hr h0 h1 hX hdl hax hrk hQ hkr hkx
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have hSl : (S.length : Int) = sz * (m + 1) := by exact_mod_cast hSl0
  have hm0 : (0 : Int) ≤ sz * m := Int.mul_nonneg (by omega) (by omega)
  have hms : (sz : Int) * (m + 1) = sz * m + sz := by rw [Int.mul_add, Int.mul_one]
  have hszn' : (sz : Int) * (m + 1) < TWO_POW_63 := by exact_mod_cast Nat.lt_succ_of_le hszn
  obtain ⟨has0, has1, has2⟩ := has
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  generalize he : sa + sl.length + (sz : Int) * (m + 1) = e at *
  simp only [ptrBytes, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<slice::Iter<T> as Iterator>::next(&mut self)`** of an iterator over no elements: `None`, nothing changes. -/
theorem sliceIterNext_none_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIterNext.Names) (pt : Ty) (sz al : Nat) (hb : SliceIterNext.Body prog ns sz al pt sz) (hp : SliceIterNext.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ (vecPtr al q ++ vecPtr al q) ++ dr).toArray, ax, ab, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      0 < vecAddr al q →
      vecAddr al q < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceIterNext.Iter_next ns sz al pt sz) 16 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr q hk hslot hr h0 h1 hX hdl hax hrk hq0 hq1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  rcases q with _ | ⟨ks, a⟩
  all_goals
    simp only [vecPtr, vecAddr, ptrBytes, u64Bytes, optPtrBytes_none, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX hq0 hq1 ⊢
    minirust_facts
    simp only [soloMachine, callFrame1, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_run 24 then minirust_exit

/-- `sliceIterNext_some_at` for an iterator in an allocation of its own alignment: **`<slice::Iter<T> as Iterator>::next(&mut self)`** of an iterator over `m + 1` elements at `a`: `Some` of the pointer to
the first one, the iterator over the `m` others. -/
theorem sliceIterNext_some_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIterNext.Names) (pt : Ty) (sz al : Nat) (hb : SliceIterNext.Body prog ns sz al pt sz) (hp : SliceIterNext.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (ks : Nat) (a : Int) (m : Nat),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ (ptrBytes ks a ++ ptrBytes ks (a + sz * (m + 1))) ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      SliceRef sz al pre (m + 1) (some (ks, a)) →
      ks ≠ r →
      ks ≠ kx →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dl ++ (ptrBytes ks (a + sz) ++ ptrBytes ks (a + sz * (m + 1))) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (ptrBytes ks a).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceIterNext.Iter_next ns sz al pt sz) 16 k x0 x1 nb ub r raddr :: cf :: callers) out c) :=
  fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => sliceIterNext_some_at o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 acc cf callers nb ub c out kx ax 8 kd

/-- `sliceIterNext_none_at` for an iterator in an allocation of its own alignment: **`<slice::Iter<T> as Iterator>::next(&mut self)`** of an iterator over no elements: `None`, nothing changes. -/
theorem sliceIterNext_none_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIterNext.Names) (pt : Ty) (sz al : Nat) (hb : SliceIterNext.Body prog ns sz al pt sz) (hp : SliceIterNext.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ (vecPtr al q ++ vecPtr al q) ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      0 < vecAddr al q →
      vecAddr al q < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceIterNext.Iter_next ns sz al pt sz) 16 k x0 x1 nb ub r raddr :: cf :: callers) out c) :=
  fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd => sliceIterNext_none_at o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 acc cf callers nb ub c out kx ax 8 kd

end MiniRust.Library
