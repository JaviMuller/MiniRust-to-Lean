import MiniRustLean.Library.Alloc
import MiniRustLean.Library.NonNull

/-!
# `Global::alloc_impl_runtime`, in every program

The summary of `std::alloc::Global::alloc_impl_runtime(layout, zeroed)` (bundle
`AllocImplRuntime`, fn 111 of `rust/lib.json`) with `zeroed = false`, alignment 8 and any size
`sz` in `(0, 2^62)`: the body of `<Global as Allocator>::allocate`, through which `Box::new` and
`Vec`'s growth allocate. It composes three summaries by `minirust_call`: `alloc_summary`
(`Library/Alloc.lean`, which leaves the new heap allocation live, `minirust_call_h`),
`nonNullNew_summary` and `sliceFromRaw_summary` (`Library/NonNull.lean`). The rest of the body
(`Layout::size`, `ok_or`, the `?` operator on the `Result`) is executed.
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

/-- **`Global::alloc_impl_runtime(layout, false)` with alignment 8 and size `sz`**: the call
returns `Ok(ptr)` with `ptr` a `NonNull<[u8]>` of length `sz` (the 16 bytes pointer, then `sz`)
to a new live heap allocation `kh` of `sz` uninitialized bytes at an address `ah` aligned to 8;
every allocation of the caller is unchanged and every other allocation the call made is dead. -/
theorem allocImplRuntime_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AllocImplRuntime.Names) (hb : AllocImplRuntime.Body prog ns)
    (hp : AllocImplRuntime.Ptrs fp ns)
    (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 16 < 18446744073709551616 →
      0 < x2 → x2 + 1 < 18446744073709551616 →
      Reaches o (fun m => ∃ kh ah, k ≤ kh ∧ (ah % 8 = 0 ∧ 0 < ah ∧ ah + sz < 18446744073709551616) ∧
          CallExitH prog gp fp vp pre r raddr 8 ((ptrBytes kh ah).toArray ++ u64Bytes sz) [kh]
            (fun allocs => allocs[kh]? =
              some ⟨Array.replicate sz.toNat .Uninit, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x1, 8, .Stack, true, ()⟩,
                   ⟨#[.Init 0 none], x2, 1, .Stack, true, ()⟩])
          acc (allocImplRuntimeFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' h2 h2'
  subst hk
  have hA := hb.AllocAlloc; have hN := hb.NonNullNew; have hS := hb.SliceFromRaw
  have pA := hp.AllocAlloc; have pN := hp.NonNullNew; have pS := hp.SliceFromRaw
  have := hA.alloc_alloc; have := hN.NonNull_new; have := hS.NonNull_slice_from_raw_parts
  have := pA.alloc_alloc; have := pN.NonNull_new; have := pS.NonNull_slice_from_raw_parts
  revert hA hN hS pA pN pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA hN hS pA pN pS
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, allocImplRuntimeFrame, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_steps_to [AllocAlloc.alloc_alloc]
  minirust_call_h (alloc_summary o prog gp fp vp ns.AllocAlloc hA pA sz hsz hsz') entering 2
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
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
  refine ⟨kh, ah, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hcj
    simp only [CallJunk.append_iff, CallJunk.cons_iff]
    simp only [true_and, and_true, reduceCtorEq, false_and, or_false]
    and_intros <;> first
      | exact CallJunk.of_dead ‹_›
      | convert hcj using 2
  case post =>
    obtain ⟨j, rfl⟩ : ∃ j, kh = pre.length + 13 + j := ⟨kh - (pre.length + 13), by omega⟩
    rw [getElem?_append_of_eq (j := j) (by simp)] at hpost
    have hj := (List.getElem?_eq_some_iff.1 hpost).1
    show (_ ++ _)[_]? = _
    rw [getElem?_append_of_eq (j := j + 13) (by simp; omega)]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left hj, hpost]
    rfl

end MiniRust.Library
