import MiniRustLean.Library.UncheckedLayout
import MiniRustLean.Library.LayoutArray
import MiniRustLean.Proof.VecGrowth

/-!
# Small helpers of `RawVec`'s growth, in every program

`Layout::align`, `usize::checked_add`, `cmp::max::<usize>` and `raw_vec::min_non_zero_cap`, for any element layout.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `Layout::align(&self)`.
minirust_library LayoutAlign from "rust/lib.json" fn 112

/-- **`layout.align()`**. -/
theorem layoutAlign_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : LayoutAlign.Names) (hb : LayoutAlign.Body prog ns) (hp : LayoutAlign.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kl : Nat) (alr : Int) (kd : AllocationKind),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kl]? = some ⟨(layoutBytes al s).toArray, alr, 8, kd, true, ()⟩ →
      LocalAddr alr 8 16 →
      kl ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (alignBytes al).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kl alr).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (LayoutAlign.Layout_align ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kl alr kd hk hslot hr h0 h1 hL hla hlr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  simp only [u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hL
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

-- `usize::checked_add(self, rhs)`.
minirust_library CheckedAdd from "rust/lib.json" fn 154

/-- `checked_add`'s frame right after the `Call` (block 5 is its start block). -/
def checkedAddFrame (ns : CheckedAdd.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CheckedAdd.num_checked_add ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`a.checked_add(b)`** without overflow: `Some(a + b)`. -/
theorem checkedAdd_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CheckedAdd.Names) (hb : CheckedAdd.Body prog ns) (hp : CheckedAdd.Ptrs fp ns)
    (a b : Int) (ha : 0 ≤ a) (hb' : 0 ≤ b) (hab : a + b < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          ((u64Bytes 1).toList ++ (u64Bytes (a + b)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x2, 8, .Stack, true, ()⟩])
          acc (checkedAddFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [checkedAddFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  minirust_return

-- `std::cmp::max::<usize>(v1, v2)`.
minirust_library CmpMax from "rust/lib.json" fn 158

/-- `max`'s frame right after the `Call` (block 3 is its start block). -/
def cmpMaxFrame (ns : CmpMax.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CmpMax.cmp_max ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`max(a, b)`** of two `usize`s. -/
theorem cmpMax_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CmpMax.Names) (hb : CmpMax.Body prog ns) (hp : CmpMax.Ptrs fp ns)
    (a b : Int) (ha : 0 ≤ a) (ha' : a < 18446744073709551616) (hb' : 0 ≤ b)
    (hb'' : b < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (max a b)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x2, 8, .Stack, true, ()⟩])
          acc (cmpMaxFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [cmpMaxFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  rcases Int.lt_or_le b a with hl | hl
  · rw [max_eq_left (Int.le_of_lt hl)]
    minirust_run 24
    minirust_return
  · rw [max_eq_right hl]
    minirust_run 24
    minirust_return

-- `raw_vec::min_non_zero_cap(size)`.
minirust_library MinNonZeroCap from "rust/lib.json" fn 159

/-- **`min_non_zero_cap(size)`**: `minCap` (`Proof/VecGrowth.lean`). -/
theorem minNonZeroCap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MinNonZeroCap.Names) (hb : MinNonZeroCap.Body prog ns) (hp : MinNonZeroCap.Ptrs fp ns) (sz : Nat) (hsz2 : (sz : Int) ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (minCap sz)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes sz, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (MinNonZeroCap.raw_vec_min_non_zero_cap ns) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out  hk hslot hr h0 h1 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  unfold minCap
  by_cases h1 : sz = 1
  · subst h1
    minirust_facts
    simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_run 24 then minirust_return
  · by_cases h2 : sz ≤ 1024
    all_goals
      simp only [h1, h2, ite_true, ite_false] at ⊢
      minirust_facts
      simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
      minirust_run 24 then minirust_return

end MiniRust.Library
