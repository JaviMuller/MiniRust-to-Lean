import MiniRustLean.Library.AllocImpl

/-!
# `<Global as Allocator>::allocate` and `allocate_zeroed`, in every program

The summary of `<Global as Allocator>::allocate(&self, layout)` (bundle `GlobalAllocate`, fn 49
of `rust/lib.json`), the allocation of `Box::new` (`box_new_uninit`) and of `Vec`'s growth, with
alignment 8 and any size `sz` in `(0, 2^62)`, and of `allocate_zeroed` (bundle `GlobalAllocateZ`,
fn 170, `vec![0; n]`), which passes `zeroed = true`. `allocate` calls `Global::alloc_impl(layout,
false)`, which calls `alloc_impl_runtime`; that call uses `allocImplRuntime_summary`
(`Library/AllocImpl.lean`), the rest is executed.

`&self` is a reference to `Global`, a zero-sized type: any pointer `(kg, ag)`. The place it
points to is never accessed (`upstream/minirust/spec/mem/basic.md`, `check_ptr`: a zero-sized
access is always allowed).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `<Global as Allocator>::allocate`'s frame right after the `Call` (block 2 is its start
block): the return place `x0`, the arguments `self` at `x1` and `layout` at `x2`, allocations
`k` to `k + 2`. -/
def globalAllocateFrame (ns : GlobalAllocate.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := GlobalAllocate.Global_allocate ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`<Global as Allocator>::allocate(&Global, layout)` with alignment 8 and size `sz`**: the
call returns `Ok(ptr)` with `ptr` a `NonNull<[u8]>` of length `sz` to a new live heap allocation
`kh` of `sz` uninitialized bytes at an address `ah` aligned to 8; every allocation of the caller
is unchanged and every other allocation the call made is dead. -/
theorem globalAllocate_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalAllocate.Names) (hb : GlobalAllocate.Body prog ns)
    (hp : GlobalAllocate.Ptrs fp ns)
    (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kg : Nat) (ag : Int),
      pre.length = k → RetSlot pre r raddr 16 8 →
      0 < ag → ag < 18446744073709551616 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (ah % 8 = 0 ∧ 0 < ah ∧ ah + sz < 18446744073709551616 ∧
            Fresh pre ah sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 ((ptrBytes kh ah).toArray ++ u64Bytes sz) [kh]
            (fun allocs => allocs[kh]? =
              some ⟨Array.replicate sz.toNat .Uninit, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x2, 8, .Stack, true, ()⟩])
          acc (globalAllocateFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kg ag hk hslot hag hag' hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  have hA := hb.AllocImplRuntime; have pA := hp.AllocImplRuntime
  have := hA.Global_alloc_impl_runtime; have := pA.Global_alloc_impl_runtime
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, globalAllocateFrame, ptrBytes, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_steps_to [AllocImplRuntime.Global_alloc_impl_runtime]
  minirust_call_h (allocImplRuntime_summary o prog gp fp vp ns.AllocImplRuntime hA pA false sz hsz
    hsz') entering 3
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [allocData, Bool.false_eq_true, ↓reduceIte] at hpost
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- `<Global as Allocator>::allocate_zeroed`'s frame right after the `Call` (block 2 is its start
block): the return place `x0`, the arguments `self` at `x1` and `layout` at `x2`, allocations
`k` to `k + 2`. -/
def globalAllocateZFrame (ns : GlobalAllocateZ.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := GlobalAllocateZ.Global_allocate_zeroed ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`<Global as Allocator>::allocate_zeroed(&Global, layout)` with alignment 8 and size
`sz`**: as `globalAllocate_summary`, the `sz` bytes of the new allocation `kh` are zeros. -/
theorem globalAllocateZ_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalAllocateZ.Names) (hb : GlobalAllocateZ.Body prog ns)
    (hp : GlobalAllocateZ.Ptrs fp ns)
    (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kg : Nat) (ag : Int),
      pre.length = k → RetSlot pre r raddr 16 8 →
      0 < ag → ag < 18446744073709551616 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (ah % 8 = 0 ∧ 0 < ah ∧ ah + sz < 18446744073709551616 ∧
            Fresh pre ah sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 ((ptrBytes kh ah).toArray ++ u64Bytes sz) [kh]
            (fun allocs => allocs[kh]? =
              some ⟨(List.replicate sz.toNat (AbstractByte.Init 0 none)).toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x2, 8, .Stack, true, ()⟩])
          acc (globalAllocateZFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kg ag hk hslot hag hag' hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2''
  subst hk
  have hA := hb.AllocImplRuntime; have pA := hp.AllocImplRuntime
  have := hA.Global_alloc_impl_runtime; have := pA.Global_alloc_impl_runtime
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, globalAllocateZFrame, ptrBytes, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_steps_to [AllocImplRuntime.Global_alloc_impl_runtime]
  minirust_call_h (allocImplRuntime_summary o prog gp fp vp ns.AllocImplRuntime hA pA true sz hsz
    hsz') entering 3
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [allocData, ↓reduceIte] at hpost
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
    List.nil_append] at ⊢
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
