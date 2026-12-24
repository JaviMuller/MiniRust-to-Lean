import MiniRustLean.Library.Realloc
import MiniRustLean.Library.NonNull
import MiniRustLean.Proof.DecodeFields

/-!
# Growing a heap buffer: `<Global as Allocator>::grow`, in every program

`Global::grow` calls `Global::grow_impl_runtime`, which reallocates the buffer (`__rust_realloc`,
`Library/Realloc.lean`) and wraps the new pointer. For a live heap allocation `kh` holding `d` and a larger size
of the same alignment, the call returns a new live heap allocation `kn` holding `d`, then uninitialised bytes,
and leaves `kh` dead (`CallExitH`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `realloc_nonnull(ptr, layout, new_size)`.
minirust_library ReallocNonnull from "rust/lib.json" fn 232 uses RustRealloc

-- `Global::grow_impl_runtime(&self, ptr, old_layout, new_layout, zeroed)`.
minirust_library GrowImplRuntime from "rust/lib.json" fn 227 uses ReallocNonnull, NonNullNew, SliceFromRaw

-- `<Global as Allocator>::grow` (with `Global::grow_impl`, fn 217, inline).
minirust_library GlobalGrow from "rust/lib.json" fn 198 uses GrowImplRuntime

/-- **`realloc_nonnull(ptr, layout, new_size)`** of a live heap allocation `kh` holding `d`: a pointer to a new one that
holds `d`, then uninitialised bytes; `kh` is dead. -/
theorem reallocNonnull_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ReallocNonnull.Names) (hb : ReallocNonnull.Body prog ns) (hp : ReallocNonnull.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (kh : Nat) (ah : Int) (d : Bytes) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      LocalAddr x3 8 8 →
      r ≠ kh →
      pre[kh]? = some ⟨d.toArray, ah, al, .Heap, true, ()⟩ →
      ah % al = 0 →
      0 < ah →
      ah + d.length < 18446744073709551616 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + nsz < 18446744073709551616 ∧ Fresh pre an nsz) ∧
          CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, al, .Heap, false, ()⟩) r raddr 8 (ptrBytes kn an).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al d.length).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes nsz, x3, 8, .Stack, true, ()⟩])
          acc ({ func := ReallocNonnull.alloc_realloc_nonnull ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 hrk hK hh0 hh1 hh2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [RustRealloc.alloc___rust_realloc]
  minirust_call_h (realloc_summary o prog gp fp vp ns.RustRealloc h_RustRealloc p_RustRealloc al hal kh ah d nsz hd0 hdn hn) entering 5
  obtain ⟨an, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨?kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hx =>
    unfold CallExitH
    refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
    case eq => rfl
    case cj => minirust_call_junk hcj
    case post => minirust_lookup_close hpost
  case hk => omega

/-- **`Global::grow_impl_runtime(ptr, old_layout, new_layout, false)`** of a live heap allocation `kh` holding `d`. -/
theorem growImplRuntime_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowImplRuntime.Names) (hb : GrowImplRuntime.Body prog ns) (hp : GrowImplRuntime.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (kh : Nat) (ah : Int) (d : Bytes) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 x5 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kg : Nat) (ag : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 16 →
      LocalAddr x4 8 16 →
      LocalAddr x5 1 1 →
      0 < ag →
      ag < 18446744073709551616 →
      r ≠ kh →
      pre[kh]? = some ⟨d.toArray, ah, al, .Heap, true, ()⟩ →
      ah % al = 0 →
      0 < ah →
      ah + d.length < 18446744073709551616 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + nsz < 18446744073709551616 ∧ Fresh pre an nsz) ∧
          CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, al, .Heap, false, ()⟩) r raddr 8 (ptrBytes kn an ++ (u64Bytes nsz).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al d.length).toArray, x3, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al nsz).toArray, x4, 8, .Stack, true, ()⟩,
                   ⟨#[.Init 0 none], x5, 1, .Stack, true, ()⟩])
          acc ({ func := GrowImplRuntime.Global_grow_impl_runtime ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨k + 5⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨46⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 x5 acc cf callers nb ub c out kg ag hk hslot hr h0 h1 h2 h3 h4 h5 hag hag2 hrk hK hh0 hh1 hh2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [ReallocNonnull.alloc_realloc_nonnull]
  minirust_call_h (reallocNonnull_summary o prog gp fp vp ns.ReallocNonnull h_ReallocNonnull p_ReallocNonnull al hal kh ah d nsz hd0 hdn hn) entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [NonNullNew.NonNull_new]
  minirust_call (nonNullNew_summary o prog gp fp vp ns.NonNullNew h_NonNullNew p_NonNullNew kn an ha1 (by omega)) entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [SliceFromRaw.NonNull_slice_from_raw_parts]
  minirust_call (sliceFromRaw_summary o prog gp fp vp ns.SliceFromRaw h_SliceFromRaw p_SliceFromRaw kn an nsz ha1 (by omega) (by omega) (by omega)) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => minirust_call_junk hcj
  case post => minirust_lookup_close hpost

open scoped MiniRust.Simps.DecodeFields

/-- **`<Global as Allocator>::grow(ptr, old_layout, new_layout)`** of a live heap allocation `kh` holding `d`. -/
theorem globalGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalGrow.Names) (hb : GlobalGrow.Body prog ns) (hp : GlobalGrow.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (kh : Nat) (ah : Int) (d : Bytes) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kg : Nat) (ag : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 16 →
      LocalAddr x4 8 16 →
      0 < ag →
      ag < 18446744073709551616 →
      r ≠ kh →
      pre[kh]? = some ⟨d.toArray, ah, al, .Heap, true, ()⟩ →
      ah % al = 0 →
      0 < ah →
      ah + d.length < 18446744073709551616 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + nsz < 18446744073709551616 ∧ Fresh pre an nsz) ∧
          CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, al, .Heap, false, ()⟩) r raddr 8 (ptrBytes kn an ++ (u64Bytes nsz).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al d.length).toArray, x3, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al nsz).toArray, x4, 8, .Stack, true, ()⟩])
          acc ({ func := GlobalGrow.Global_grow ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kg ag hk hslot hr h0 h1 h2 h3 h4 hag hag2 hrk hK hh0 hh1 hh2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  minirust_facts
  simp only [callFrame1, soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [GrowImplRuntime.Global_grow_impl_runtime]
  minirust_call_h (growImplRuntime_summary o prog gp fp vp ns.GrowImplRuntime h_GrowImplRuntime p_GrowImplRuntime al hal kh ah d nsz hd0 hdn hn) entering 6
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => minirust_call_junk hcj
  case post => minirust_lookup_close hpost

end MiniRust.Library
