import MiniRustLean.Library.Realloc
import MiniRustLean.Library.NonNull

/-!
# Growing a heap buffer: `<Global as Allocator>::grow`, in every program

`Global::grow` (fn 198 of `rust/lib.json`, with `Global::grow_impl` inline) calls
`Global::grow_impl_runtime` (fn 227), which reallocates the buffer with `realloc_nonnull`
(fn 232: `__rust_realloc`, `Library/Realloc.lean`) and wraps the new pointer as a
`NonNull<[u8]>`. For a live heap allocation `kh` holding `d` and a new size `d.length < nsz`
of the same alignment 8, the call returns `Ok` of a new live heap allocation `kn` holding `d`
followed by uninitialised bytes, and leaves `kh` dead (`CallExitH`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `alloc::realloc_nonnull(ptr, layout, new_size)`.
minirust_library ReallocNonnull from "rust/lib.json" fn 232 uses RustRealloc

/-- `realloc_nonnull`'s frame right after the `Call` (locals 0–3: return slot, `ptr`, `layout`,
`new_size`; block 4 is its start block). -/
def reallocNonnullFrame (ns : ReallocNonnull.Names) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := ReallocNonnull.alloc_realloc_nonnull ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **`realloc_nonnull(ptr, Layout { size: d.length, align: 8 }, nsz)`** for a live heap
allocation `kh` holding `d` and `d.length < nsz < 2^62`: the pointer to a new live heap
allocation `kn` of `nsz` bytes holding `d` followed by uninitialised bytes; `kh` dead. -/
theorem reallocNonnull_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ReallocNonnull.Names) (hb : ReallocNonnull.Body prog ns) (hp : ReallocNonnull.Ptrs fp ns)
    (kh : Nat) (ah : Int) (d : List (AbstractByte BasicProvenance)) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → r ≠ kh →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      pre[kh]? = some ⟨d.toArray, ah, 8, .Heap, true, ()⟩ →
      ah % 8 = 0 → 0 < ah → ah + d.length < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 8 < 18446744073709551616 →
      Reaches o (fun m => ∃ kn an, k ≤ kn ∧ (an % 8 = 0 ∧ 0 < an ∧ an + nsz < 18446744073709551616) ∧
          CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, 8, .Heap, false, ()⟩) r raddr 8
            (ptrBytes kn an).toArray [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(d ++ List.replicate (nsz.toNat - d.length)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes d.length).toList).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes nsz, x3, 8, .Stack, true, ()⟩])
          acc (reallocNonnullFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hrk hr hr' hr'' hK hh0 hh1
    hh2 h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3''
  subst hk
  have hA := hb.RustRealloc; have pA := hp.RustRealloc
  have := hA.alloc___rust_realloc; have := pA.alloc___rust_realloc
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  simp only [reallocNonnullFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [RustRealloc.alloc___rust_realloc]
  minirust_call_h (realloc_summary o prog gp fp vp ns.RustRealloc hA pA kh ah d nsz hd0 hdn hn)
    entering 5
  obtain ⟨an, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + 19, an, by omega, ⟨ha0, ha1, ha2⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · -- the leak condition: this frame's locals are dead, `__rust_realloc`'s junk as it left it
    simp only [CallJunk.cons_iff, true_and, and_true, reduceCtorEq, false_and, or_false]
    convert hcj using 2
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
  · -- the new allocation
    show (_ ++ _)[_]? = _
    rw [getElem?_append_of_eq (j := 19) (by simp)]
    simp only [List.getElem?_cons_succ]
    rw [getElem?_append_of_eq (j := 5) (by simp)] at hpost
    exact hpost

-- `Global::grow_impl_runtime(&self, ptr, old_layout, new_layout, zeroed)`.
minirust_library GrowImplRuntime from "rust/lib.json" fn 227 uses ReallocNonnull, NonNullNew,
  SliceFromRaw

/-- `grow_impl_runtime`'s frame right after the `Call` (locals 0–5: return slot, `self`, `ptr`,
`old_layout`, `new_layout`, `zeroed`; block 46 is its start block). -/
def growImplRuntimeFrame (ns : GrowImplRuntime.Names) (k : Nat) (x0 x1 x2 x3 x4 x5 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := GrowImplRuntime.Global_grow_impl_runtime ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨k + 5⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨46⟩
    next_stmt := 0
    extra := () }

/-- **`Global.grow_impl_runtime(ptr, old, new, false)`** with `old = Layout { size: d.length,
align: 8 }` and `new = Layout { size: nsz, align: 8 }`, for a live heap allocation `kh` holding
`d` and `d.length < nsz < 2^62`: `Ok(NonNull<[u8]>)` of a new heap allocation `kn` of `nsz`
bytes that holds `d` followed by uninitialised bytes; `kh` dead. -/
theorem growImplRuntime_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowImplRuntime.Names) (hb : GrowImplRuntime.Body prog ns)
    (hp : GrowImplRuntime.Ptrs fp ns)
    (kh : Nat) (ah : Int) (d : List (AbstractByte BasicProvenance)) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 x5 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kg : Nat) (ag : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → r ≠ kh →
      0 < ag → ag < 18446744073709551616 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      pre[kh]? = some ⟨d.toArray, ah, 8, .Heap, true, ()⟩ →
      ah % 8 = 0 → 0 < ah → ah + d.length < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 16 < 18446744073709551616 →
      x4 % 8 = 0 → 0 < x4 → x4 + 16 < 18446744073709551616 →
      0 < x5 → x5 + 1 < 18446744073709551616 →
      Reaches o (fun m => ∃ kn an, k ≤ kn ∧ (an % 8 = 0 ∧ 0 < an ∧ an + nsz < 18446744073709551616) ∧
          CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, 8, .Heap, false, ()⟩) r raddr 8
            (ptrBytes kn an ++ (u64Bytes nsz).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(d ++ List.replicate (nsz.toNat - d.length)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes d.length).toList).toArray, x3, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes nsz).toList).toArray, x4, 8, .Stack, true, ()⟩,
                   ⟨#[.Init 0 none], x5, 1, .Stack, true, ()⟩])
          acc (growImplRuntimeFrame ns k x0 x1 x2 x3 x4 x5 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 x5 acc cf callers nb ub c out kg ag hk hslot hrk hag hag'
    hr hr' hr'' hK hh0 hh1 hh2 h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' h4 h4' h4'' h5 h5'
  subst hk
  have hA := hb.ReallocNonnull; have pA := hp.ReallocNonnull
  have hN := hb.NonNullNew; have pN := hp.NonNullNew
  have hS := hb.SliceFromRaw; have pS := hp.SliceFromRaw
  have := hA.alloc_realloc_nonnull; have := pA.alloc_realloc_nonnull
  have := hN.NonNull_new; have := pN.NonNull_new
  have := hS.NonNull_slice_from_raw_parts; have := pS.NonNull_slice_from_raw_parts
  revert hA pA hN pN hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA hN pN hS pS
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  simp only [growImplRuntimeFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [ReallocNonnull.alloc_realloc_nonnull]
  minirust_call_h (reallocNonnull_summary o prog gp fp vp ns.ReallocNonnull hA pA kh ah d nsz hd0
    hdn hn) entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [NonNullNew.NonNull_new]
  minirust_call (nonNullNew_summary o prog gp fp vp ns.NonNullNew hN pN kn an ha1 (by omega))
    entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [SliceFromRaw.NonNull_slice_from_raw_parts]
  minirust_call (sliceFromRaw_summary o prog gp fp vp ns.SliceFromRaw hS pS kn an nsz ha1 (by omega)
    (by omega) (by omega)) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj
    simp only [CallJunk.append_iff, CallJunk.cons_iff, List.length_set]
    simp only [true_and, and_true, reduceCtorEq, false_and, or_false]
    and_intros <;> first
      | exact CallJunk.of_dead ‹_›
      | convert hcj using 2
  case post =>
    obtain ⟨j, rfl⟩ : ∃ j, kn = pre.length + 76 + j := ⟨kn - (pre.length + 76), by omega⟩
    rw [getElem?_append_of_eq (j := j)
      (by simp only [List.length_append, List.length_set, List.length_cons, List.length_nil])] at hpost
    have hj := (List.getElem?_eq_some_iff.1 hpost).1
    show (_ ++ _)[_]? = _
    rw [getElem?_append_of_eq (j := j + 76) (by simp only [List.length_set]; omega)]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left hj, hpost]

-- `<Global as Allocator>::grow(&self, ptr, old_layout, new_layout)` (with `Global::grow_impl`,
-- fn 217, inline).
minirust_library GlobalGrow from "rust/lib.json" fn 198 uses GrowImplRuntime

/-- `Global::grow`'s frame right after the `Call` (locals 0–4: return slot, `&self`, `ptr`,
`old_layout`, `new_layout`; block 2 is its start block). -/
def globalGrowFrame (ns : GlobalGrow.Names) (k : Nat) (x0 x1 x2 x3 x4 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := GlobalGrow.Global_grow ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`Global.grow(ptr, Layout { size: d.length, align: 8 }, Layout { size: nsz, align: 8 })`**
for a live heap allocation `kh` holding `d` and `d.length < nsz`: `Ok(NonNull<[u8]>)` of a new
heap allocation `kn` that holds `d` followed by uninitialised bytes, `kh` dead. -/
theorem globalGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalGrow.Names) (hb : GlobalGrow.Body prog ns) (hp : GlobalGrow.Ptrs fp ns)
    (kh : Nat) (ah : Int) (d : List (AbstractByte BasicProvenance)) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kg : Nat) (ag : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → r ≠ kh →
      0 < ag → ag < 18446744073709551616 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      pre[kh]? = some ⟨d.toArray, ah, 8, .Heap, true, ()⟩ →
      ah % 8 = 0 → 0 < ah → ah + d.length < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 16 < 18446744073709551616 →
      x4 % 8 = 0 → 0 < x4 → x4 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ kn an, k ≤ kn ∧ (an % 8 = 0 ∧ 0 < an ∧ an + nsz < 18446744073709551616) ∧
          CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, 8, .Heap, false, ()⟩) r raddr 8
            (ptrBytes kn an ++ (u64Bytes nsz).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(d ++ List.replicate (nsz.toNat - d.length)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes d.length).toList).toArray, x3, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes nsz).toList).toArray, x4, 8, .Stack, true, ()⟩])
          acc (globalGrowFrame ns k x0 x1 x2 x3 x4 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kg ag hk hslot hrk hag hag'
    hr hr' hr'' hK hh0 hh1 hh2 h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' h4 h4' h4''
  subst hk
  have hI := hb.GrowImplRuntime; have pI := hp.GrowImplRuntime
  have := hI.Global_grow_impl_runtime; have := pI.Global_grow_impl_runtime
  revert hI pI
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hI pI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  simp only [globalGrowFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [GrowImplRuntime.Global_grow_impl_runtime]
  minirust_call_h (growImplRuntime_summary o prog gp fp vp ns.GrowImplRuntime hI pI kh ah d nsz
    hd0 hdn hn) entering 6
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj
    simp only [CallJunk.cons_iff, List.length_set]
    simp only [true_and, and_true, reduceCtorEq, false_and, or_false]
    convert hcj using 2
  case post =>
    obtain ⟨j, rfl⟩ : ∃ j, kn = pre.length + 21 + j := ⟨kn - (pre.length + 21), by omega⟩
    rw [getElem?_append_of_eq (j := j)
      (by simp only [List.length_append, List.length_set, List.length_cons, List.length_nil])] at hpost
    show (_ ++ _)[_]? = _
    rw [getElem?_append_of_eq (j := j + 21) (by simp only [List.length_set]; omega)]
    simp only [List.getElem?_cons_succ]
    rw [hpost]

end MiniRust.Library
