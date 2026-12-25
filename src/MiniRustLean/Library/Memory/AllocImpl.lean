import MiniRustLean.Proof.Compose
import MiniRustLean.Library.Memory.Alloc
import MiniRustLean.Library.Memory.AllocZeroed
import MiniRustLean.Library.Memory.NonNull

/-!
# `Global::alloc_impl_runtime`, in every program

The summary of `std::alloc::Global::alloc_impl_runtime(layout, zeroed)` (bundle
`AllocImplRuntime`, fn 111 of `rust/lib.json`) with alignment 8 and any size `sz` in
`(0, 2^62)`: the body of `<Global as Allocator>::allocate` (`zeroed = false`), through which
`Box::new` and `Vec`'s growth allocate, and of `allocate_zeroed` (`zeroed = true`, `vec![0; n]`).
It composes four summaries by `minirust_call`: `alloc_summary` (`Library/Memory/Alloc.lean`) or, when
`zeroed`, `allocZeroedCall_summary` (`Library/Memory/AllocZeroed.lean`), both of which leave the new
heap allocation live (`minirust_call_h`), then `nonNullNew_summary` and `sliceFromRaw_summary`
(`Library/Memory/NonNull.lean`). The rest of the body (`Layout::size`, `ok_or`, the `?` operator on the
`Result`) is executed.
-/

namespace MiniRust.Library
open MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `Global::alloc_impl_runtime`'s frame right after the `Call` (block 21 is its start block): the
return place `x0`, the arguments `layout` at `x1` and `zeroed` at `x2`, allocations `k` to `k + 2`. -/
def allocImplRuntimeFrame (ns : AllocImplRuntime.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := AllocImplRuntime.Global_alloc_impl_runtime ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨21⟩
    next_stmt := 0
    extra := () }

/-- The bytes of a new allocation of `n` bytes: zeros (`alloc_zeroed`) or uninitialised. -/
def allocData (zeroed : Bool) (n : Nat) : Array (AbstractByte BasicProvenance) :=
  if zeroed then (List.replicate n (AbstractByte.Init 0 none)).toArray else Array.replicate n .Uninit

/-- **`Global::alloc_impl_runtime(layout, zeroed)` with alignment 8 and size `sz`**: the call
returns `Ok(ptr)` with `ptr` a `NonNull<[u8]>` of length `sz` (the 16 bytes pointer, then `sz`)
to a new live heap allocation `kh` of `sz` bytes (`allocData zeroed`: zeros or uninitialised) at
an address `ah` aligned to 8; every allocation of the caller is unchanged and every other
allocation the call made is dead. -/
theorem allocImplRuntime_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AllocImplRuntime.Names) (hb : AllocImplRuntime.Body prog ns)
    (hp : AllocImplRuntime.Ptrs fp ns)
    (zeroed : Bool) (sz : Int) (hsz : 0 < sz) (hsz' : sz < OBJECT_BYTES_SUP) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 1 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (ah % 8 = 0 ∧ 0 < ah ∧ ah + sz < U64_MOD ∧
            Fresh pre ah sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 ((ptrBytes kh ah).toArray ++ u64Bytes sz) [kh]
            (fun allocs => allocs[kh]? =
              some ⟨allocData zeroed sz.toNat, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x1, 8, .Stack, true, ()⟩,
                   ⟨#[.Init (cond zeroed 1 0) none], x2, 1, .Stack, true, ()⟩])
          acc (allocImplRuntimeFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  obtain ⟨hr, hr', hr''⟩ := hr
  obtain ⟨h0, h0', h0''⟩ := h0
  obtain ⟨h1, h1', h1''⟩ := h1
  obtain ⟨-, h2, h2'⟩ := h2
  subst hk
  have hA := hb.AllocAlloc; have hN := hb.NonNullNew; have hS := hb.SliceFromRaw
  have pA := hp.AllocAlloc; have pN := hp.NonNullNew; have pS := hp.SliceFromRaw
  have hZ := hb.AllocZeroed; have pZ := hp.AllocZeroed
  have := hA.alloc_alloc; have := hN.NonNull_new; have := hS.NonNull_slice_from_raw_parts
  have := pA.alloc_alloc; have := pN.NonNull_new; have := pS.NonNull_slice_from_raw_parts
  have := hZ.alloc_alloc_zeroed; have := pZ.alloc_alloc_zeroed
  revert hA hN hS pA pN pS hZ pZ
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA hN hS pA pN pS hZ pZ
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  cases zeroed
  all_goals
    simp only [soloMachine, allocImplRuntimeFrame, Bool.cond_true, Bool.cond_false, allocData,
      Bool.false_eq_true, ↓reduceIte, u64Bytes, List.append_toArray,
      List.cons_append, List.nil_append, Array.replicate, List.replicate_succ,
      List.replicate_zero] at ⊢
  -- the allocation: `alloc` or, when `zeroed`, `alloc_zeroed`
  case' false =>
    minirust_steps_to [AllocAlloc.alloc_alloc]
    minirust_call_h (alloc_summary o prog gp fp vp ns.AllocAlloc hA pA sz hsz hsz') entering 2
  case' true =>
    minirust_steps_to [AllocZeroed.alloc_alloc_zeroed]
    minirust_call_h (allocZeroedCall_summary o prog gp fp vp ns.AllocZeroed hZ pZ sz hsz hsz')
      entering 2
  all_goals
    obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_fresh hfr
    simp only [soloMachine, ptrBytes, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to [NonNullNew.NonNull_new]
    minirust_call (nonNullNew_summary o prog gp fp vp ns.NonNullNew hN pN kh ah (by omega)
      (by omega)) entering 2
    simp only [soloMachine, ptrBytes] at ⊢
    minirust_steps_to [SliceFromRaw.NonNull_slice_from_raw_parts]
    minirust_call (sliceFromRaw_summary o prog gp fp vp ns.SliceFromRaw hS pS kh ah sz (by omega)
      (by omega) (by omega) (by omega)) entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append,
      List.nil_append] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨kh, ah, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · minirust_call_junk hcj
    · minirust_lookup_close hpost
end MiniRust.Library
