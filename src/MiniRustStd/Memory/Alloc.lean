import MiniRustStd.Memory.AllocZeroed
import MiniRustStd.Memory.NonNull

/-!
# `<Global as Allocator>::allocate` and `allocate_zeroed`

The allocation path of `Box` and `Vec`, for any alignment and size, function by function: `alloc`, `alloc_zeroed` (`MiniRustStd/Memory/AllocZeroed.lean` has
its loop), `alloc_impl_runtime`, `Global::allocate`, `Global::allocate_zeroed`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- The bytes of a new allocation of `n` bytes: zeros (`alloc_zeroed`) or uninitialised. -/
def allocData (zeroed : Bool) (n : Nat) : Array (AbstractByte BasicProvenance) :=
  if zeroed then (List.replicate n (AbstractByte.Init 0 none)).toArray else Array.replicate n .Uninit

/-- **`std::alloc::alloc(layout)`**, for any alignment `al` and size `s`: a pointer to a new live heap allocation `kh`
of `s` uninitialised bytes; the memory of the caller is unchanged. -/
theorem allocAl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AllocAlloc.Names) (hb : AllocAlloc.Body prog ns) (hp : AllocAlloc.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) (hs : 0 < s) (hs2 : s ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % al = 0 ∧ 0 < ah ∧ ah + s < U64_MOD ∧ Fresh pre ah (s)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨Array.replicate s.toNat .Uninit, ah, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al s).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (AllocAlloc.alloc_alloc ns) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out  hk hslot hr h0 h1 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨?kh, ?ah, ?hk, ?ha, ?hx⟩
    case hx =>
      unfold CallExitH
      refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
      case eq => rfl
      case cj => simp [CallJunk.cons_iff]
      case post => simp
    case hk => omega
    case ha => exact ⟨by assumption, by omega, by omega, Fresh.of_noOverlap (by assumption) (by omega)⟩

/-- **`std::alloc::alloc_zeroed(layout)`**, for any alignment `al` and size `s`: as `alloc`, with zeros. -/
theorem allocZeroedAl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AllocZeroed.Names) (hb : AllocZeroed.Body prog ns) (hp : AllocZeroed.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) (hs : 0 < s) (hs2 : s ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % al = 0 ∧ 0 < ah ∧ ah + s < U64_MOD ∧ Fresh pre ah (s)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨(List.replicate s.toNat (AbstractByte.Init 0 none)).toArray, ah, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al s).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (AllocZeroed.alloc_alloc_zeroed ns) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out  hk hslot hr h0 h1 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RustAllocZeroed.alloc___rust_alloc_zeroed]
  minirust_call_h (rustAllocZeroedAl_summary o prog gp fp vp ns.RustAllocZeroed h_RustAllocZeroed p_RustAllocZeroed al hal s hs hs2) entering 3
  obtain ⟨ah, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨?kh, ah, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hx =>
    unfold CallExitH
    refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
    case eq => rfl
    case cj => minirust_call_junk hcj
    case post => minirust_lookup_close hpost
  case hk => omega

/-- **`Global::alloc_impl_runtime(layout, zeroed)`**, for any alignment `al` and size `s`: `Ok(ptr)`, a new live heap
allocation `kh` of `s` bytes, zeros or uninitialised. -/
theorem allocImplAl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AllocImplRuntime.Names) (hb : AllocImplRuntime.Body prog ns) (hp : AllocImplRuntime.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) (hs : 0 < s) (hs2 : s ≤ VEC_BYTES_MAX)
    (zeroed : Bool) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 1 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % al = 0 ∧ 0 < ah ∧ ah + s < U64_MOD ∧ Fresh pre ah (s)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah ++ (u64Bytes s).toList).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨allocData zeroed s.toNat, ah, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al s).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[.Init (cond zeroed 1 0) none], x2, 1, .Stack, true, ()⟩])
          acc ({ func := AllocImplRuntime.Global_alloc_impl_runtime ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨21⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  cases zeroed
  all_goals
    simp only [Bool.cond_true, Bool.cond_false, allocData, Bool.false_eq_true, ↓reduceIte] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  case' false =>
    minirust_steps_to [AllocAlloc.alloc_alloc]
    minirust_call_h (allocAl_summary o prog gp fp vp ns.AllocAlloc h_AllocAlloc p_AllocAlloc al hal s hs hs2) entering 2
  case' true =>
    minirust_steps_to [AllocZeroed.alloc_alloc_zeroed]
    minirust_call_h (allocZeroedAl_summary o prog gp fp vp ns.AllocZeroed h_AllocZeroed p_AllocZeroed al hal s hs hs2) entering 2
  all_goals
    obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_fresh hfr
    simp only [soloMachine, ptrBytes, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to [NonNullNew.NonNull_new]
    minirust_call (nonNullNew_summary o prog gp fp vp ns.NonNullNew h_NonNullNew p_NonNullNew kh ah (by omega) (by omega)) entering 2
    simp only [soloMachine, ptrBytes] at ⊢
    minirust_steps_to [SliceFromRaw.NonNull_slice_from_raw_parts]
    minirust_call (sliceFromRaw_summary o prog gp fp vp ns.SliceFromRaw h_SliceFromRaw p_SliceFromRaw kh ah s (by omega) (by omega) (by omega) (by omega)) entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨kh, ah, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · minirust_call_junk hcj
    · minirust_lookup_close hpost

/-- **`<Global as Allocator>::allocate(&Global, layout)`**, for any alignment `al` and size `s`. -/
theorem globalAllocateAl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalAllocate.Names) (hb : GlobalAllocate.Body prog ns) (hp : GlobalAllocate.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) (hs : 0 < s) (hs2 : s ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kg : Nat) (ag : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      0 < ag →
      ag < U64_MOD →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % al = 0 ∧ 0 < ah ∧ ah + s < U64_MOD ∧ Fresh pre ah (s)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah ++ (u64Bytes s).toList).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨Array.replicate s.toNat .Uninit, ah, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al s).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := GlobalAllocate.Global_allocate ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kg ag hk hslot hr h0 h1 h2 hag hag2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [AllocImplRuntime.Global_alloc_impl_runtime]
  minirust_call_h (allocImplAl_summary o prog gp fp vp ns.AllocImplRuntime h_AllocImplRuntime p_AllocImplRuntime al hal s hs hs2 false) entering 3
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [allocData, ↓reduceIte, Bool.false_eq_true] at hpost
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`<Global as Allocator>::allocate_zeroed(&Global, layout)`**, for any alignment `al` and size `s`. -/
theorem globalAllocateZAl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalAllocateZ.Names) (hb : GlobalAllocateZ.Body prog ns) (hp : GlobalAllocateZ.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) (hs : 0 < s) (hs2 : s ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kg : Nat) (ag : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      0 < ag →
      ag < U64_MOD →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % al = 0 ∧ 0 < ah ∧ ah + s < U64_MOD ∧ Fresh pre ah (s)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah ++ (u64Bytes s).toList).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨(List.replicate s.toNat (AbstractByte.Init 0 none)).toArray, ah, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al s).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := GlobalAllocateZ.Global_allocate_zeroed ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kg ag hk hslot hr h0 h1 h2 hag hag2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [AllocImplRuntime.Global_alloc_impl_runtime]
  minirust_call_h (allocImplAl_summary o prog gp fp vp ns.AllocImplRuntime h_AllocImplRuntime p_AllocImplRuntime al hal s hs hs2 true) entering 3
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [allocData, ↓reduceIte, Bool.false_eq_true] at hpost
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => minirust_call_junk hcj
  case post => minirust_lookup_close hpost

end MiniRust.Library
