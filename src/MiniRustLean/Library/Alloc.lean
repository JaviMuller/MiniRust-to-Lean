import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Proof.Bytes

/-!
# `std::alloc::alloc`, in every program

The summary of `std::alloc::alloc(layout)` (bundle `AllocAlloc`, fn 139 of `rust/lib.json`), the
call through which `Box::new` and `Vec`'s growth allocate (`__rust_alloc`, MiniRust's
`Allocate` intrinsic). It holds in every program that contains the bundle's bodies. The layout is
`align` 8 and any size `sz` in `(0, 2^62)`: the layouts of VerificationGym's nodes and `i64`
buffers.

It is the first summary of an allocating call: it ends in `CallExitH` (`Proof/CallHeap.lean`),
where the call leaves one live allocation, the new heap allocation `kh` (an allocation id after
the caller's), and every other allocation it made is dead (the leak condition).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `std::alloc::alloc`'s frame right after the `Call` (block 5 is its start block): the return
place `x0` and the argument `layout` at `x1`, allocations `k` and `k + 1`. -/
def allocFrame (ns : AllocAlloc.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := AllocAlloc.alloc_alloc ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`std::alloc::alloc` with alignment 8 and size `sz`**: the call returns, in the caller's
return place `r`, a pointer to a new live heap allocation `kh` of `sz` uninitialized bytes at an
address `ah` aligned to 8; every allocation of the caller is unchanged, and every other
allocation the call made is dead. -/
theorem alloc_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AllocAlloc.Names) (hb : AllocAlloc.Body prog ns) (hp : AllocAlloc.Ptrs fp ns)
    (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (ah % 8 = 0 ∧ 0 < ah ∧ ah + sz < 18446744073709551616 ∧
            Fresh pre ah sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨Array.replicate sz.toNat .Uninit, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x1, 8, .Stack, true, ()⟩])
          acc (allocFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [soloMachine, allocFrame, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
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
    case ha => exact ⟨by omega, by omega, by omega, Fresh.of_noOverlap (by assumption) (by omega)⟩

end MiniRust.Library
