import MiniRustLean.Library.UncheckedLayout

/-!
# `alloc::raw_vec::layout_array`, in every program

The layout of `n` elements, for any element layout, with the functions of `Layout` that compute it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `usize::checked_mul(self, rhs)`.
minirust_library CheckedMul from "rust/lib.json" fn 220

/-- **`<usize>::checked_mul(x, y)`** without overflow: `Some(x * y)`. -/
theorem checkedMul_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CheckedMul.Names) (hb : CheckedMul.Body prog ns) (hp : CheckedMul.Ptrs fp ns) (x y : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx2 : x < 18446744073709551616) (hy2 : y < 18446744073709551616)
    (hxy : 0 ≤ x * y) (hxy2 : x * y < 18446744073709551616) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 1).toList ++ (u64Bytes (x * y)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes x, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes y, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CheckedMul.num_checked_mul ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

-- `Layout::from_size_alignment(size, align)`.
minirust_library FromSizeAlignment from "rust/lib.json" fn 221

/-- **`Layout::from_size_alignment(size, align)`** for a size that fits: `Ok(Layout)`. -/
theorem fromSizeAlignment_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromSizeAlignment.Names) (hb : FromSizeAlignment.Body prog ns) (hp : FromSizeAlignment.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) (hs : 0 ≤ s) (hs2 : s ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (layoutBytes al s).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes s, x1, 8, .Stack, true, ()⟩,
                   ⟨(alignBytes al).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := FromSizeAlignment.Layout_from_size_alignment ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

-- `Layout::repeat_packed(&self, n)`.
minirust_library RepeatPacked from "rust/lib.json" fn 204 uses CheckedMul, FromSizeAlignment

/-- **`layout.repeat_packed(n)`** for the layout of an element type: `Ok(layout of sz * n bytes)`. -/
theorem repeatPacked_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RepeatPacked.Names) (hb : RepeatPacked.Body prog ns) (hp : RepeatPacked.Ptrs fp ns) (sz al : Nat) (hsz2 : (sz : Int) ≤ 9223372036854775807)
    (hal : ElemAlign al) (n : Int) (hn0 : 0 ≤ n) (hn1 : n < 9223372036854775808) (hn2 : 0 ≤ sz * n) (hn3 : sz * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kl : Nat) (alr : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kl]? = some ⟨(layoutBytes al sz).toArray, alr, 8, .Stack, true, ()⟩ →
      LocalAddr alr 8 16 →
      kl ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (layoutBytes al (sz * n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kl alr).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩])
          acc ({ func := RepeatPacked.Layout_repeat_packed ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kl alr hk hslot hr h0 h1 h2 hL hla hlr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  simp only [u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hL
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [CheckedMul.num_checked_mul]
  minirust_call2 (checkedMul_summary o prog gp fp vp ns.CheckedMul h_CheckedMul p_CheckedMul sz n (by omega) (by omega) (by omega) (by omega) hn2 (by omega)) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [FromSizeAlignment.Layout_from_size_alignment]
  minirust_call2 (fromSizeAlignment_summary o prog gp fp vp ns.FromSizeAlignment h_FromSizeAlignment p_FromSizeAlignment al hal (sz * n) hn2 hn3) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

-- `alloc::raw_vec::layout_array(cap, elem_layout)`.
minirust_library LayoutArray from "rust/lib.json" fn 168 uses RepeatPacked

/-- **`layout_array(n, elem_layout)`**: `Ok(layout of sz * n bytes)`. -/
theorem layoutArray_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : LayoutArray.Names) (hb : LayoutArray.Body prog ns) (hp : LayoutArray.Ptrs fp ns) (sz al : Nat) (hsz2 : (sz : Int) ≤ 9223372036854775807)
    (hal : ElemAlign al) (n : Int) (hn0 : 0 ≤ n) (hn1 : n < 9223372036854775808) (hn2 : 0 ≤ sz * n) (hn3 : sz * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 0).toList ++ layoutBytes al (sz * n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := LayoutArray.raw_vec_layout_array ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨15⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RepeatPacked.Layout_repeat_packed]
  minirust_call2 (repeatPacked_summary o prog gp fp vp ns.RepeatPacked h_RepeatPacked p_RepeatPacked sz al hsz2 hal n hn0 hn1 hn2 hn3) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
