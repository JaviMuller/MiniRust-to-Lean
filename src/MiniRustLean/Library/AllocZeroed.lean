import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Proof.Bytes

/-!
# `alloc_zeroed` and `__rust_alloc_zeroed`, in every program

`minimize` provides `__rust_alloc_zeroed(size, align)` (patch 11) as MiniRust code: allocate,
then write `0u8` at every offset `i < size`. Its loop is proved by the loop rule
(`Reaches.cycleEx`) with the invariant `AllocZeroedInv` (after `i` bytes, the allocation holds `i`
zeros, then `Uninit`): one iteration (`allocZeroed_loop_step`) and the exit
(`allocZeroed_loop_exit`) are separate theorems. `std::alloc::alloc_zeroed(layout)` calls it with
the layout's size and alignment (`allocZeroedCall_summary`); `Global::alloc_impl_runtime` calls
that when `zeroed` (`Library/AllocImpl.lean`), the allocation of `vec![0; n]`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix

/-- `__rust_alloc_zeroed`'s frame right after the `Call` (block 0 is its start block): the return
place and the arguments `size`, `align` at `x0`, `x1`, `x2`. -/
def allocZeroedFrame (ns : RustAllocZeroed.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RustAllocZeroed.alloc___rust_alloc_zeroed ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨0⟩
    next_stmt := 0
    extra := () }

/-- `__rust_alloc_zeroed`'s frame at its loop's head (block 2), the counter (local 3) at `a3`. -/
def allocZeroedLoopFrame (ns : RustAllocZeroed.Names) (k : Nat) (x0 x1 x2 a3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RustAllocZeroed.alloc___rust_alloc_zeroed ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨a3, some (⟨k + 4⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- The loop's invariant after `i` bytes: the new allocation (`pre.length + 3`, at `an`) holds `i`
zeros, then `Uninit`; the counter is `i`. -/
def AllocZeroedInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : RustAllocZeroed.Names)
    (pre : List Allocation) (sz : Int) (x0 x1 x2 an a3 : Int) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat)
    (raddr : Int) (out : String) (i : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (acc : List Access) (c : Nat), i ≤ sz.toNat ∧
    m = soloMachine prog gp fp vp
      (pre ++ [⟨(ptrBytes (pre.length + 3) an).toArray, x0, 8, .Stack, true, ()⟩,
               ⟨u64Bytes sz, x1, 8, .Stack, true, ()⟩,
               ⟨u64Bytes 8, x2, 8, .Stack, true, ()⟩,
               ⟨(List.replicate i (AbstractByte.Init 0 none) ++
                  List.replicate (sz.toNat - i) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
                 an, 8, .Heap, true, ()⟩,
               ⟨u64Bytes i, a3, 8, .Stack, true, ()⟩])
      acc (allocZeroedLoopFrame ns pre.length x0 x1 x2 a3 nb ub r raddr :: cf :: callers) out c

/-- Writing `a` at `i` into `i` copies of `a`, then `n - i` of `u` (the store's `set`, already
moved past the prefix by the step's `simp`). -/
theorem replicate_append_set_zero {α} (a u : α) (n i : Nat) (hi : i < n) :
    List.replicate i a ++ (List.replicate (n - i) u).set 0 a =
      List.replicate (i + 1) a ++ List.replicate (n - (i + 1)) u := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.replicate_succ, List.set_cons_zero,
    List.replicate_succ', List.append_assoc, List.singleton_append]

/-- One iteration of the loop. -/
theorem allocZeroed_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustAllocZeroed.Names) (hb : RustAllocZeroed.Body prog ns)
    (hp : RustAllocZeroed.Ptrs fp ns) (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904)
    (pre : List Allocation) (x0 x1 x2 an a3 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hn0 : an % 8 = 0) (hn1 : 0 < an) (hn2 : an + sz < 18446744073709551616)
    (i : Nat) (hi : i < sz.toNat) (m : Machine BasicMemory)
    (hm : AllocZeroedInv prog gp fp vp ns pre sz x0 x1 x2 an a3 cf callers nb ub r raddr out i m) :
    Reaches o (fun (m' : Machine BasicMemory) => ∃ j, AllocZeroedInv prog gp fp vp ns pre sz x0 x1 x2
        an a3 cf callers nb ub r raddr out j m' ∧ sz.toNat - j < sz.toNat - i)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  simp only [allocZeroedLoopFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  iterate 4 minirust_step
  -- back at the loop head: byte `i` zeroed, the counter `i + 1`
  rw [replicate_append_set_zero _ _ _ _ hi]
  exact Reaches.here ⟨i + 1, ⟨_, _, by omega, rfl⟩, by omega⟩

/-- The loop's exit: the new pointer returned. -/
theorem allocZeroed_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustAllocZeroed.Names) (hb : RustAllocZeroed.Body prog ns)
    (hp : RustAllocZeroed.Ptrs fp ns) (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904)
    (pre : List Allocation) (x0 x1 x2 an a3 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 8 8) (hr : raddr % 8 = 0) (h0 : x0 % 8 = 0)
    (hn0 : an % 8 = 0) (hn1 : 0 < an) (hn2 : an + sz < 18446744073709551616)
    (m : Machine BasicMemory)
    (hm : AllocZeroedInv prog gp fp vp ns pre sz x0 x1 x2 an a3 cf callers nb ub r raddr out
      sz.toNat m) :
    Reaches o (CallExitH prog gp fp vp pre r raddr 8
        (ptrBytes (pre.length + 3) an).toArray [pre.length + 3]
        (fun allocs => allocs[pre.length + 3]? = some
          ⟨(List.replicate sz.toNat (AbstractByte.Init 0 none)).toArray, an, 8, .Heap, true, ()⟩)
        cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [allocZeroedLoopFrame, soloMachine, ptrBytes, u64Bytes, Nat.sub_self,
    List.replicate_zero, List.append_nil] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · -- the leak condition: the new allocation is `pre.length + 3`, the locals are dead
    simp only [CallJunk.cons_iff, CallJunk.nil, List.mem_singleton]
    simp
  · -- the new allocation holds `size` zeros
    minirust_lookup

/-- **`__rust_alloc_zeroed(size, 8)`** (patch 11: allocate, then zero every byte) with
`0 < size < 2^62`: returns a pointer to a new live heap allocation `k + 3` of `size` zeros. -/
theorem allocZeroed_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustAllocZeroed.Names) (hb : RustAllocZeroed.Body prog ns)
    (hp : RustAllocZeroed.Ptrs fp ns) (sz : Int) (hsz : 0 < sz) (hsz' : sz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (fun m => ∃ (an : Int), (an % 8 = 0 ∧ 0 < an ∧ an + sz < 18446744073709551616 ∧
            Fresh pre an sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes (k + 3) an).toArray [k + 3]
            (fun allocs => allocs[k + 3]? = some
              ⟨(List.replicate sz.toNat (AbstractByte.Init 0 none)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes sz, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8, x2, 8, .Stack, true, ()⟩])
          acc (allocZeroedFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1'
    h1'' h2 h2' h2''
  subst hk
  have hb' := hb; have hp' := hp
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [allocZeroedFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  -- `Allocate`, then the counter: at the loop head, nothing written
  iterate 4 minirust_step
  have hfr : Fresh pre a_c_1 sz := Fresh.of_noOverlap (by assumption) (by omega)
  -- the loop (`AllocZeroedInv`, variant: the bytes left), then the exit
  refine Reaches.cycleEx (AllocZeroedInv prog gp fp vp ns pre sz x0 x1 x2 a_c_1 a_c_3
    cf callers nb ub r raddr out) (fun j => sz.toNat - j) ?_ (by minirust_inv_depth AllocZeroedInv)
    0 _ ?_
  · intro j m hm
    by_cases hj : j < sz.toNat
    · exact (allocZeroed_loop_step o prog gp fp vp ns hb' hp' sz hsz hsz' pre x0 x1 x2 a_c_1 a_c_3
        cf callers nb ub r raddr out (by omega) (by omega) (by omega) j hj m hm).mono
        (fun _ h => .inl h) (fun _ _ h => h)
    · have hjd : j = sz.toNat := by obtain ⟨_, _, h, _⟩ := hm; omega
      subst hjd
      exact (allocZeroed_loop_exit o prog gp fp vp ns hb' hp' sz hsz hsz' pre x0 x1 x2 a_c_1 a_c_3
        cf callers nb ub r raddr out hslot hr h0 (by omega) (by omega) (by omega) _ hm).mono
        (fun _ h => .inr ⟨a_c_1, ⟨by omega, by omega, by omega, hfr⟩, h⟩) (fun _ _ h => h)
  · exact ⟨_, _, Nat.zero_le _, rfl⟩

/-- `std::alloc::alloc_zeroed`'s frame right after the `Call` (block 5 is its start block): the
return place `x0` and the argument `layout` at `x1`, allocations `k` and `k + 1`. -/
def allocZeroedCallFrame (ns : AllocZeroed.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := AllocZeroed.alloc_alloc_zeroed ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`std::alloc::alloc_zeroed` with alignment 8 and size `sz`**: as `alloc_summary`, the new
live heap allocation `kh` holds `sz` zeros. -/
theorem allocZeroedCall_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AllocZeroed.Names) (hb : AllocZeroed.Body prog ns) (hp : AllocZeroed.Ptrs fp ns)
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
            (fun allocs => allocs[kh]? = some
              ⟨(List.replicate sz.toNat (AbstractByte.Init 0 none)).toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x1, 8, .Stack, true, ()⟩])
          acc (allocZeroedCallFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1''
  subst hk
  have hZ := hb.RustAllocZeroed; have pZ := hp.RustAllocZeroed
  have := hZ.alloc___rust_alloc_zeroed; have := pZ.alloc___rust_alloc_zeroed
  revert hZ pZ
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hZ pZ
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [soloMachine, allocZeroedCallFrame, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_steps_to [RustAllocZeroed.alloc___rust_alloc_zeroed]
  minirust_call_h (allocZeroed_summary o prog gp fp vp ns.RustAllocZeroed hZ pZ sz hsz hsz') entering 3
  obtain ⟨an, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨?kh, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hx =>
    unfold CallExitH
    refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
    case eq => rfl
    case cj => minirust_call_junk hcj
    case post => minirust_lookup_close hpost
  case hk => omega

end MiniRust.Library
