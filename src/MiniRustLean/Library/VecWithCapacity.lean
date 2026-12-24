import MiniRustLean.Library.LayoutArray
import MiniRustLean.Library.AllocAl
import MiniRustLean.Proof.VecLayout

/-!
# `Vec::<T>::with_capacity`, for every `T`

An empty `Vec` with a new buffer, or without one for the capacity 0.

The element type is described by its size `sz` and alignment `al`, the memory of the `Vec` by `vecHdr` and
`VecBuf` (`Proof/VecLayout.lean`). The `Vec` may lie anywhere in an allocation `kx` (`dl` before it, `dr` after
it): a local, a field, a box.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `RawVecInner::try_allocate_in(n, init, alloc, elem_layout)`.
minirust_library TryAllocateIn from "rust/vec3.json" fn 395 uses LayoutArray, GlobalAllocate
-- `RawVecInner::with_capacity_in(n, alloc, elem_layout)`.
minirust_library WithCapacityInner from "rust/vec3.json" fn 318 uses TryAllocateIn
-- `Vec::<T>::with_capacity(n)`.
minirust_generic_library VecWithCapacity from "rust/vec3.json" fn 16 also 36, 56 uses WithCapacityInner

/-- **`RawVecInner::try_allocate_in(n, AllocInit::Uninitialized, Global, elem_layout)`**, `0 < n`: `Ok` of the
capacity and the pointer to a new live heap allocation `kn` of `sz * n` uninitialised bytes. -/
theorem tryAllocateIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : TryAllocateIn.Names) (hb : TryAllocateIn.Body prog ns) (hp : TryAllocateIn.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 1 1 →
      LocalAddr x3 1 0 →
      LocalAddr x4 8 16 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 ((u64Bytes 0).toList ++ (u64Bytes n).toList ++ ptrBytes kn an).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨Array.replicate (sz * n).toNat .Uninit, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x1, 8, .Stack, true, ()⟩,
                   ⟨#[.Init 0 none], x2, 1, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x4, 8, .Stack, true, ()⟩])
          acc ({ func := TryAllocateIn.RawVecInner_try_allocate_in ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨30⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 h4 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [LayoutArray.raw_vec_layout_array]
  minirust_call2 (layoutArray_summary o prog gp fp vp ns.LayoutArray h_LayoutArray p_LayoutArray sz al (by omega) hal n (by omega) (by omega) n0 (by omega)) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [GlobalAllocate.Global_allocate]
  minirust_call_h (globalAllocateAl_summary o prog gp fp vp ns.GlobalAllocate h_GlobalAllocate p_GlobalAllocate al hal (sz * n) (by omega) (by omega)) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`RawVecInner::try_allocate_in(0, AllocInit::Uninitialized, Global, elem_layout)`**: `Ok` of capacity 0 and the
dangling pointer, no allocation. -/
theorem tryAllocateIn_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : TryAllocateIn.Names) (hb : TryAllocateIn.Body prog ns) (hp : TryAllocateIn.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 1 1 →
      LocalAddr x3 1 0 →
      LocalAddr x4 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ (u64Bytes al).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x1, 8, .Stack, true, ()⟩,
                   ⟨#[.Init 0 none], x2, 1, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x4, 8, .Stack, true, ()⟩])
          acc ({ func := TryAllocateIn.RawVecInner_try_allocate_in ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨30⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 h4 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [LayoutArray.raw_vec_layout_array]
  minirust_call2 (layoutArray_summary o prog gp fp vp ns.LayoutArray h_LayoutArray p_LayoutArray sz al (by omega) hal 0 (by omega) (by omega) (by simp) (by simp)) entering 3
  simp only [Int.mul_zero] at ⊢
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`RawVecInner::with_capacity_in(n, Global, elem_layout)`**, `0 < n`: the capacity and the pointer to a new live heap
allocation `kn` of `sz * n` uninitialised bytes. -/
theorem withCapacityInner_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WithCapacityInner.Names) (hb : WithCapacityInner.Body prog ns) (hp : WithCapacityInner.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 1 0 →
      LocalAddr x3 8 16 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 ((u64Bytes n).toList ++ ptrBytes kn an).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨Array.replicate (sz * n).toNat .Uninit, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := WithCapacityInner.RawVecInner_with_capacity_in ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨9⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [TryAllocateIn.RawVecInner_try_allocate_in]
  minirust_call_h (tryAllocateIn_summary o prog gp fp vp ns.TryAllocateIn h_TryAllocateIn p_TryAllocateIn sz al hsz hsz2 hal n hn0 hn) entering 5
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`RawVecInner::with_capacity_in(0, Global, elem_layout)`**: capacity 0, the dangling pointer, no allocation. -/
theorem withCapacityInner_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WithCapacityInner.Names) (hb : WithCapacityInner.Body prog ns) (hp : WithCapacityInner.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 1 0 →
      LocalAddr x3 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((u64Bytes 0).toList ++ (u64Bytes al).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := WithCapacityInner.RawVecInner_with_capacity_in ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨9⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [TryAllocateIn.RawVecInner_try_allocate_in]
  minirust_call2 (tryAllocateIn_zero_summary o prog gp fp vp ns.TryAllocateIn h_TryAllocateIn p_TryAllocateIn sz al hsz hsz2 hal) entering 5
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`Vec::<T>::with_capacity(n)`**, `0 < n`: an empty `Vec` whose buffer is a new live heap allocation `kn` of `sz * n`
uninitialised bytes. -/
theorem vecWithCapacity_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecWithCapacity.Names) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)  (hb : VecWithCapacity.Body prog ns sz al) (hp : VecWithCapacity.Ptrs fp ns) (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (vecPtr al (some (kn, an))) 0).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨Array.replicate (sz * n).toNat .Uninit, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecWithCapacity.Vec_with_capacity ns sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out  hk hslot hr h0 h1 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [WithCapacityInner.RawVecInner_with_capacity_in]
  minirust_call_h (withCapacityInner_summary o prog gp fp vp ns.WithCapacityInner h_WithCapacityInner p_WithCapacityInner sz al hsz hsz2 hal n hn0 hn) entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [vecHdr, vecPtr] at ⊢
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · minirust_lookup_close hpost

/-- **`Vec::<T>::with_capacity(0)`**: the empty `Vec` without a buffer. -/
theorem vecWithCapacity_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecWithCapacity.Names) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)  (hb : VecWithCapacity.Body prog ns sz al) (hp : VecWithCapacity.Ptrs fp ns)  :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr al none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (VecWithCapacity.Vec_with_capacity ns sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out  hk hslot hr h0 h1 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [WithCapacityInner.RawVecInner_with_capacity_in]
  minirust_call2 (withCapacityInner_zero_summary o prog gp fp vp ns.WithCapacityInner h_WithCapacityInner p_WithCapacityInner sz al hsz hsz2 hal) entering 4
  simp only [vecHdr, vecPtr] at ⊢
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
