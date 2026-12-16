import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.Bytes
import MiniRustLean.Proof.Call
import MiniRustLean.Proof.CallHeap

/-!
# `Layout` arithmetic of `Vec<i64>`'s growth, in every program

`alloc::raw_vec::layout_array(cap, Layout::new::<i64>())` (fn 168 of `rust/lib.json`), which
`RawVec`'s growth calls for the new buffer's layout, through `Layout::repeat_packed` (fn 204),
`usize::checked_mul` (fn 220) and `Layout::from_size_alignment` (fn 221). Each summary is for
the `i64` instance (size 8, align 8) without overflow. A `Layout` is 16 bytes, the alignment at
offset 0 and the size at offset 8; `Result<Layout, LayoutError>` uses alignment 0 as its `Err`
niche, while `layout_array`'s `Result<Layout, TryReserveError>` is 24 bytes with its tag at 0.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `usize::checked_mul(self, rhs)`.
minirust_library CheckedMul from "rust/lib.json" fn 220

/-- `checked_mul`'s frame right after the `Call` (block 6 is its start block). -/
def checkedMulFrame (ns : CheckedMul.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CheckedMul.num_checked_mul ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`8usize.checked_mul(n)`** without overflow: `Some(8 * n)`. -/
theorem checkedMul8_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CheckedMul.Names) (hb : CheckedMul.Body prog ns) (hp : CheckedMul.Ptrs fp ns)
    (n : Int) (hn : 0 ≤ n) (hn' : n ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          ((u64Bytes 1).toList ++ (u64Bytes (8 * n)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩])
          acc (checkedMulFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [checkedMulFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  minirust_return

-- `Layout::from_size_alignment(size, align)`.
minirust_library FromSizeAlignment from "rust/lib.json" fn 221

/-- `from_size_alignment`'s frame right after the `Call` (block 5 is its start block). -/
def fromSizeAlignmentFrame (ns : FromSizeAlignment.Names) (k : Nat) (x0 x1 x2 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := FromSizeAlignment.Layout_from_size_alignment ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`Layout::from_size_alignment(size, 8)`** for `size ≤ isize::MAX - 7`: `Ok(Layout)`, the
alignment then the size (the `Err` niche is alignment 0). -/
theorem fromSizeAlignment8_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromSizeAlignment.Names) (hb : FromSizeAlignment.Body prog ns)
    (hp : FromSizeAlignment.Ptrs fp ns)
    (sz : Int) (hs : 0 ≤ sz) (hs' : sz ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          ((u64Bytes 8).toList ++ (u64Bytes sz).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes sz, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8, x2, 8, .Stack, true, ()⟩])
          acc (fromSizeAlignmentFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [fromSizeAlignmentFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  minirust_return

-- `Layout::repeat_packed(&self, n)`.
minirust_library RepeatPacked from "rust/lib.json" fn 204 uses CheckedMul, FromSizeAlignment

/-- `repeat_packed`'s frame right after the `Call` (block 6 is its start block). -/
def repeatPackedFrame (ns : RepeatPacked.Names) (k : Nat) (x0 x1 x2 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RepeatPacked.Layout_repeat_packed ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`layout.repeat_packed(n)`** for the layout of `i64` (size 8, align 8, the allocation `kl`)
and `8 * n ≤ isize::MAX - 7`: `Ok(Layout { size: 8 * n, align: 8 })`. -/
theorem repeatPacked8_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RepeatPacked.Names) (hb : RepeatPacked.Body prog ns) (hp : RepeatPacked.Ptrs fp ns)
    (n : Int) (hn : 0 ≤ n) (hn' : n ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kl : Nat) (al : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → kl ≠ r →
      pre[kl]? = some ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, al, 8, .Stack, true, ()⟩ →
      al % 8 = 0 → 0 < al → al + 16 < 18446744073709551616 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          ((u64Bytes 8).toList ++ (u64Bytes (8 * n)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kl al).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩])
          acc (repeatPackedFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kl al hk hslot hlr hL hl0 hl1 hl2
    hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  have hM := hb.CheckedMul; have pM := hp.CheckedMul
  have hF := hb.FromSizeAlignment; have pF := hp.FromSizeAlignment
  have := hM.num_checked_mul; have := pM.num_checked_mul
  have := hF.Layout_from_size_alignment; have := pF.Layout_from_size_alignment
  revert hM pM hF pF
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hM pM hF pF
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  have hkl : kl < pre.length := (List.getElem?_eq_some_iff.mp hL).1
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hL
  have hL' : ∀ hh : kl < pre.length, pre[kl] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hL)
  simp only [repeatPackedFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [CheckedMul.num_checked_mul]
  minirust_call (checkedMul8_summary o prog gp fp vp ns.CheckedMul hM pM n hn hn') entering 3
  simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [FromSizeAlignment.Layout_from_size_alignment]
  minirust_call (fromSizeAlignment8_summary o prog gp fp vp ns.FromSizeAlignment hF pF (8 * n)
    (by omega) (by omega)) entering 3
  simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_cons, List.forall_mem_append, and_self, true_and]
    refine ⟨?_, ?_⟩ <;> assumption)

-- `alloc::raw_vec::layout_array(cap, elem_layout)`.
minirust_library LayoutArray from "rust/lib.json" fn 168 uses RepeatPacked

/-- `layout_array`'s frame right after the `Call` (block 15 is its start block). -/
def layoutArrayFrame (ns : LayoutArray.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := LayoutArray.raw_vec_layout_array ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨15⟩
    next_stmt := 0
    extra := () }

/-- **`layout_array(cap, Layout::new::<i64>())`** for `cap < 2^60`: `Ok(Layout { size: 8 * cap,
align: 8 })` (a 24-byte `Result<Layout, TryReserveError>`, tag 0 at offset 0). -/
theorem layoutArray_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : LayoutArray.Names) (hb : LayoutArray.Body prog ns) (hp : LayoutArray.Ptrs fp ns)
    (cap : Int) (hc : 0 ≤ cap) (hc' : cap ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          ((u64Bytes 0).toList ++ (u64Bytes 8).toList ++ (u64Bytes (8 * cap)).toList).toArray cf callers
          nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cap, x1, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (layoutArrayFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  have hA := hb.RepeatPacked; have pA := hp.RepeatPacked
  have := hA.Layout_repeat_packed; have := pA.Layout_repeat_packed
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ :=
    RetSlot.elim24 hslot
  simp only [layoutArrayFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [RepeatPacked.Layout_repeat_packed]
  minirust_call (repeatPacked8_summary o prog gp fp vp ns.RepeatPacked hA pA cap hc hc') entering 3
    as junk hjunk
  simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_implies,
      implies_true, and_self, true_and, and_true]
    exact hjunk)

end MiniRust.Library
