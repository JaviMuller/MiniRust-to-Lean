import MiniRustLean.Library.LayoutArray
import MiniRustLean.Library.AllocImpl
import MiniRustLean.Library.GlobalAlloc

/-!
# `RawVecInner::with_capacity_in` and `with_capacity_zeroed_in`, in every program

The allocation of a new `Vec<i64>` of capacity `cap` (`Vec::with_capacity`, and `vec![x; n]`,
which uses the zeroed variant for `x = 0`), for `0 < cap < 2^59`. Both call
`RawVecInner::try_allocate_in(cap, init, Global, Layout::new::<i64>())` (bundle `TryAllocateIn`,
fn 131), whose summary covers both `AllocInit`s: `layout_array` (`layoutArray_summary`), then
`Global::allocate` or `Global::allocate_zeroed` (`Library/GlobalAlloc.lean`); the rest of its
body (`Layout::size`, the `Ok` match, `NonNull::cast`, `Unique::from`,
`UsizeNoHighBit::new_unchecked`) is executed, and its error and zero-size branches are excluded
by `0 < cap < 2^59`. `with_capacity_in` also executes `needs_to_grow` and the precondition check
of `hint::assert_unchecked`.

`RawVecInner { cap, ptr }` is 16 bytes, the capacity at 0 and the pointer at 8; the
`Result<RawVecInner, TryReserveError>` of `try_allocate_in` is 24 bytes, its tag at 0. `Layout` is
the alignment at 0, then the size; `AllocInit` is one byte (`Uninitialized` 0, `Zeroed` 1);
`Global` is zero-sized.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix

-- `RawVecInner::try_allocate_in(capacity, init, alloc, elem_layout)`.
minirust_library TryAllocateIn from "rust/lib.json" fn 131 uses LayoutArray, GlobalAllocate,
  GlobalAllocateZ

/-- `try_allocate_in`'s frame right after the `Call` (block 30 is its start block): the return
place and the arguments `capacity`, `init`, `alloc`, `elem_layout` at `x0` to `x4`. -/
def tryAllocateInFrame (ns : TryAllocateIn.Names) (k : Nat) (x0 x1 x2 x3 x4 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := TryAllocateIn.RawVecInner_try_allocate_in ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨30⟩
    next_stmt := 0
    extra := () }

/-- **`RawVecInner::try_allocate_in(cap, init, Global, Layout::new::<i64>())`** with
`0 < cap < 2^59`, `init` `Zeroed` when `zeroed` (else `Uninitialized`): returns
`Ok(RawVecInner { cap, ptr })` with `ptr` to a new live heap allocation `kh` of `8 * cap` bytes
(`allocData zeroed`) at an address `ah` aligned to 8. -/
theorem tryAllocateIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : TryAllocateIn.Names) (hb : TryAllocateIn.Body prog ns) (hp : TryAllocateIn.Ptrs fp ns)
    (zeroed : Bool) (cap : Int) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      0 < x2 → x2 + 1 < 18446744073709551616 →
      0 < x3 → x3 < 18446744073709551616 →
      x4 % 8 = 0 → 0 < x4 → x4 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % 8 = 0 ∧ 0 < ah ∧ ah + 8 * cap < 18446744073709551616 ∧
            Fresh pre ah (8 * cap)) ∧
          CallExitH prog gp fp vp pre r raddr 8
            (u64Bytes 0 ++ u64Bytes cap ++ (ptrBytes kh ah).toArray) [kh]
            (fun allocs => allocs[kh]? =
              some ⟨allocData zeroed (8 * cap).toNat, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cap, x1, 8, .Stack, true, ()⟩,
                   ⟨#[.Init (cond zeroed 1 0) none], x2, 1, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes 8, x4, 8, .Stack, true, ()⟩])
          acc (tryAllocateInFrame ns k x0 x1 x2 x3 x4 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h3 h3' h4 h4' h4''
  subst hk
  have hL := hb.LayoutArray; have pL := hp.LayoutArray
  have hG := hb.GlobalAllocate; have pG := hp.GlobalAllocate
  have hZ := hb.GlobalAllocateZ; have pZ := hp.GlobalAllocateZ
  have := hL.raw_vec_layout_array; have := pL.raw_vec_layout_array
  have := hG.Global_allocate; have := pG.Global_allocate
  have := hZ.Global_allocate_zeroed; have := pZ.Global_allocate_zeroed
  revert hL pL hG pG hZ pZ
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hL pL hG pG hZ pZ
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  cases zeroed
  all_goals
    simp only [soloMachine, tryAllocateInFrame, Bool.cond_true, Bool.cond_false, allocData,
      Bool.false_eq_true, ↓reduceIte, u64Bytes,
      List.append_toArray, List.cons_append, List.nil_append, Array.replicate,
      List.replicate_succ, List.replicate_zero] at ⊢
    minirust_steps_to [LayoutArray.raw_vec_layout_array]
    minirust_call (layoutArray_summary o prog gp fp vp ns.LayoutArray hL pL cap (by omega)
      (by omega)) entering 3
    simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append,
      List.nil_append] at ⊢
    minirust_steps_to [GlobalAllocate.Global_allocate, GlobalAllocateZ.Global_allocate_zeroed]
  all_goals
    first
      | minirust_call_h (globalAllocate_summary o prog gp fp vp ns.GlobalAllocate hG pG (8 * cap)
          (by omega) (by omega)) entering 3
      | minirust_call_h (globalAllocateZ_summary o prog gp fp vp ns.GlobalAllocateZ hZ pZ (8 * cap)
          (by omega) (by omega)) entering 3
    obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_fresh hfr
    simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
      List.nil_append] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨kh, ah, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · minirust_call_junk hcj
    · minirust_lookup_close hpost

minirust_library WithCapacityIn from "rust/lib.json" fn 132 uses TryAllocateIn

def rawVecInnerWithCapacityInFrame (ns : WithCapacityIn.Names) (k : Nat) (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := WithCapacityIn.RawVecInner_with_capacity_in ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨9⟩
    next_stmt := 0
    extra := () }

/-- **`RawVecInner::with_capacity_in(cap, Global, Layout::new::<i64>())`**, `0 < cap < 2^59`: a
new heap allocation `kh` of `8 * cap` uninitialised bytes; the result is
`RawVecInner { cap, ptr }`. -/
theorem rawVecInnerWithCapacityIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WithCapacityIn.Names) (hb : WithCapacityIn.Body prog ns) (hp : WithCapacityIn.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      0 < x2 → x2 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % 8 = 0 ∧ 0 < ah ∧ ah + 8 * cap < 18446744073709551616 ∧
            Fresh pre ah (8 * cap)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (u64Bytes cap ++ (ptrBytes kh ah).toArray) [kh]
            (fun allocs => allocs[kh]? =
              some ⟨Array.replicate (8 * cap).toNat .Uninit, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cap, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes 8, x3, 8, .Stack, true, ()⟩])
          acc (rawVecInnerWithCapacityInFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h3 h3' h3''
  subst hk
  have hT := hb.TryAllocateIn; have pT := hp.TryAllocateIn
  have := hT.RawVecInner_try_allocate_in; have := pT.RawVecInner_try_allocate_in
  revert hT pT
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hT pT
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, rawVecInnerWithCapacityInFrame, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [TryAllocateIn.RawVecInner_try_allocate_in]
  minirust_call_h (tryAllocateIn_summary o prog gp fp vp ns.TryAllocateIn hT pT false cap hc hc')
    entering 5
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append, allocData, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · minirust_lookup_close hpost

minirust_library WithCapacityZeroedIn from "rust/lib.json" fn 102 uses TryAllocateIn

def rawVecInnerWithCapacityZeroedInFrame (ns : WithCapacityZeroedIn.Names) (k : Nat)
    (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := WithCapacityZeroedIn.RawVecInner_with_capacity_zeroed_in ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`RawVecInner::with_capacity_zeroed_in(cap, Global, Layout::new::<i64>())`**,
`0 < cap < 2^59`: as `with_capacity_in`, the `8 * cap` bytes are zeros. -/
theorem rawVecInnerWithCapacityZeroedIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WithCapacityZeroedIn.Names) (hb : WithCapacityZeroedIn.Body prog ns)
    (hp : WithCapacityZeroedIn.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      0 < x2 → x2 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % 8 = 0 ∧ 0 < ah ∧ ah + 8 * cap < 18446744073709551616 ∧
            Fresh pre ah (8 * cap)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (u64Bytes cap ++ (ptrBytes kh ah).toArray) [kh]
            (fun allocs => allocs[kh]? = some
              ⟨(List.replicate (8 * cap).toNat (AbstractByte.Init 0 none)).toArray, ah, 8, .Heap,
                true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cap, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes 8, x3, 8, .Stack, true, ()⟩])
          acc (rawVecInnerWithCapacityZeroedInFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf ::
            callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h3 h3' h3''
  subst hk
  have hT := hb.TryAllocateIn; have pT := hp.TryAllocateIn
  have := hT.RawVecInner_try_allocate_in; have := pT.RawVecInner_try_allocate_in
  revert hT pT
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hT pT
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, rawVecInnerWithCapacityZeroedInFrame, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [TryAllocateIn.RawVecInner_try_allocate_in]
  minirust_call_h (tryAllocateIn_summary o prog gp fp vp ns.TryAllocateIn hT pT true cap hc hc')
    entering 5
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append, allocData, ↓reduceIte] at hpost ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · minirust_lookup_close hpost

end MiniRust.Library
