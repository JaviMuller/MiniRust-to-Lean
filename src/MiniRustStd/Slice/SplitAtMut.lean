import MiniRustStd.Slice.SplitAtMutZero
import MiniRustTools.Types.Literals

/-!
# `<[T]>::split_at_mut(m)`, for every element type

The first `m` elements and the others, as two slices (`split_at_mut_checked`, `split_at_mut_unchecked` and `from_raw_parts_mut` inlined
in its execution); the memory does not change.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- `splitAtMut_summary` of a slice in an allocation. -/
theorem splitAtMut_some_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SplitAtMut.Names) (pt : Ty) (sz al : Nat) (hb : SplitAtMut.Body prog ns pt sz al sz al) (hp : SplitAtMut.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int) (m : Int),
      pre.length = k →
      RetSlot pre r raddr 32 8 →
      LocalAddr raddr 8 32 →
      LocalAddr x0 8 32 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 8 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      0 ≤ m →
      m ≤ nI →
      (∃ ks a, q = some (ks, a)) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al q ++ (u64Bytes m).toList ++ vecPtrAt al q (sz * m) ++ (u64Bytes (nI - m)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes m, x2, 8, .Stack, true, ()⟩])
          acc ({ func := SplitAtMut.slice_split_at_mut ns pt sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI m hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1 hq
  subst hk
  obtain ⟨ks, a, rfl⟩ := hq
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hrl, hR, hR'⟩ := hslot.elim32
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have hn3 : n < TWO_POW_63 := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
  have hszn' : (sz : Int) * nI < TWO_POW_63 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
  have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
  have hnI0 : 0 ≤ nI := by omega
  have hnI1 : nI < TWO_POW_63 := by omega
  have hkr : ks ≠ r := hqr _ _ rfl
  have m0 : (0 : Int) ≤ sz * nI := Int.mul_nonneg (by omega) hnI0
  clear hnI
  simp only [vecPtr, vecPtrAt] at *
  have m1 : (sz : Int) * m + sz * (nI - m) = sz * nI := by rw [← Int.mul_add]; congr 1; omega
  have m2 : (0 : Int) ≤ sz * m := Int.mul_nonneg (by omega) g0
  have m3 : (0 : Int) ≤ sz * (nI - m) := Int.mul_nonneg (by omega) (by omega)
  have m4 : m * (sz : Int) = sz * m := Int.mul_comm _ _
  have m5 : (nI - m) * (sz : Int) = sz * (nI - m) := Int.mul_comm _ _
  have hel : (sa + sl.length + sz * m) % al = 0 := by
    have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
    rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
  have hel' : (sa + sl.length + m * sz) % al = 0 := by rw [m4]; exact hel
  have ha0 : 0 < sa := has.2.1
  minirust_facts
  simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then ((try simp only [m4, m5] at ⊢); minirust_exit)

/-- **`<[T]>::split_at_mut(&mut self, m)`**, `m ≤ n`: the first `m` elements and the others. -/
theorem splitAtMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SplitAtMut.Names) (pt : Ty) (sz al : Nat) (hb : SplitAtMut.Body prog ns pt sz al sz al) (hp : SplitAtMut.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int) (m : Int),
      pre.length = k →
      RetSlot pre r raddr 32 8 →
      LocalAddr raddr 8 32 →
      LocalAddr x0 8 32 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 8 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      0 ≤ m →
      m ≤ nI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al q ++ (u64Bytes m).toList ++ vecPtrAt al q (sz * m) ++ (u64Bytes (nI - m)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes m, x2, 8, .Stack, true, ()⟩])
          acc ({ func := SplitAtMut.slice_split_at_mut ns pt sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI m hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1
  rcases hq : q with _ | ⟨ks, a⟩
  · subst hq
    exact splitAtMut_none_summary o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out none n nI m hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1 rfl
  · subst hq
    exact splitAtMut_some_summary o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, a)) n nI m hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1 ⟨ks, a, rfl⟩

/-- `splitAtMut_summary` for `m` the whole length, of a slice in an allocation. -/
theorem splitAtMut_full_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SplitAtMut.Names) (pt : Ty) (sz al : Nat) (hb : SplitAtMut.Body prog ns pt sz al sz al) (hp : SplitAtMut.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al)
    (n ks : Nat) (pa nI oN : Int) (hnI : nI = n) (hoN : oN = sz * nI) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 32 8 →
      LocalAddr raddr 8 32 →
      LocalAddr x0 8 32 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 8 →
      SliceRef sz al pre n (some (ks, pa)) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks pa ++ (u64Bytes nI).toList ++ ptrBytes ks (pa + oN) ++ (u64Bytes 0).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks pa ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes nI, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SplitAtMut.slice_split_at_mut ns pt sz al sz al) 6 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQ hkr
  have h := splitAtMut_summary o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out
    (some (ks, pa)) n nI nI hk hslot hr h0 h1 h2 hnI hQ (fun k a h => by cases h; exact hkr) (by omega) (Int.le_refl _)
  rw [Int.sub_self, ← hoN] at h
  exact h

end MiniRust.Library
