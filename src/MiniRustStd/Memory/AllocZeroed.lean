import MiniRustTools.Calls.Basic
import MiniRustStd.Memory.UncheckedLayout

/-!
# `__rust_alloc_zeroed`

The allocation of zeroed memory, for any alignment and size: `minimize` replaces it by an allocation and a loop that writes the zeros (patch 11).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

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

/-- Writing `a` at `i` into `i` copies of `a`, then `n - i` of `u` (the store's `set`, already
moved past the prefix by the step's `simp`). -/
theorem replicate_append_set_zero {α} (a u : α) (n i : Nat) (hi : i < n) :
    List.replicate i a ++ (List.replicate (n - i) u).set 0 a =
      List.replicate (i + 1) a ++ List.replicate (n - (i + 1)) u := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.replicate_succ, List.set_cons_zero,
    List.replicate_succ', List.append_assoc, List.singleton_append]

/-- The loop's invariant after `i` bytes: the new allocation (`pre.length + 3`, at `an`) holds `i`
zeros, then `Uninit`; the counter is `i`. -/
def AllocZeroedAlInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : RustAllocZeroed.Names)
    (al : Nat) (pre : List Allocation) (sz : Int) (x0 x1 x2 an a3 : Int) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat)
    (raddr : Int) (out : String) (i : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (acc : List Access) (c : Nat), i ≤ sz.toNat ∧
    m = soloMachine prog gp fp vp
      (pre ++ [⟨(ptrBytes (pre.length + 3) an).toArray, x0, 8, .Stack, true, ()⟩,
               ⟨u64Bytes sz, x1, 8, .Stack, true, ()⟩,
               ⟨(alignBytes al).toArray, x2, 8, .Stack, true, ()⟩,
               ⟨(List.replicate i (AbstractByte.Init 0 none) ++
                  List.replicate (sz.toNat - i) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
                 an, al, .Heap, true, ()⟩,
               ⟨u64Bytes i, a3, 8, .Stack, true, ()⟩])
      acc (allocZeroedLoopFrame ns pre.length x0 x1 x2 a3 nb ub r raddr :: cf :: callers) out c

/-- One iteration of the loop. -/
theorem rustAllocZeroedAl_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustAllocZeroed.Names) (hb : RustAllocZeroed.Body prog ns)
    (hp : RustAllocZeroed.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (sz : Int) (hsz : 0 < sz) (hsz' : sz ≤ VEC_BYTES_MAX)
    (pre : List Allocation) (x0 x1 x2 an a3 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hn0 : an % al = 0) (hn1 : 0 < an) (hn2 : an + sz < U64_MOD)
    (i : Nat) (hi : i < sz.toNat) (m : Machine BasicMemory)
    (hm : AllocZeroedAlInv prog gp fp vp ns al pre sz x0 x1 x2 an a3 cf callers nb ub r raddr out i m) :
    Reaches o (fun (m' : Machine BasicMemory) => ∃ j, AllocZeroedAlInv prog gp fp vp ns al pre sz x0 x1 x2
        an a3 cf callers nb ub r raddr out j m' ∧ sz.toNat - j < sz.toNat - i)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  simp only [allocZeroedLoopFrame, soloMachine, ptrBytes, alignBytes, u64Bytes] at ⊢
  iterate 4 minirust_step
  -- back at the loop head: byte `i` zeroed, the counter `i + 1`
  rw [replicate_append_set_zero _ _ _ _ hi]
  exact Reaches.here ⟨i + 1, ⟨_, _, by omega, rfl⟩, by omega⟩

/-- The loop's exit: the new pointer returned. -/
theorem rustAllocZeroedAl_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustAllocZeroed.Names) (hb : RustAllocZeroed.Body prog ns)
    (hp : RustAllocZeroed.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (sz : Int) (hsz : 0 < sz) (hsz' : sz ≤ VEC_BYTES_MAX)
    (pre : List Allocation) (x0 x1 x2 an a3 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 8 8) (hr : raddr % 8 = 0) (h0 : x0 % 8 = 0)
    (hn0 : an % al = 0) (hn1 : 0 < an) (hn2 : an + sz < U64_MOD)
    (m : Machine BasicMemory)
    (hm : AllocZeroedAlInv prog gp fp vp ns al pre sz x0 x1 x2 an a3 cf callers nb ub r raddr out
      sz.toNat m) :
    Reaches o (CallExitH prog gp fp vp pre r raddr 8
        (ptrBytes (pre.length + 3) an).toArray [pre.length + 3]
        (fun allocs => allocs[pre.length + 3]? = some
          ⟨(List.replicate sz.toNat (AbstractByte.Init 0 none)).toArray, an, al, .Heap, true, ()⟩)
        cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [allocZeroedLoopFrame, soloMachine, ptrBytes, alignBytes, u64Bytes, Nat.sub_self,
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
`0 < size ≤ 2^63 - 8`: returns a pointer to a new live heap allocation `k + 3` of `size` zeros. -/
theorem rustAllocZeroedAl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustAllocZeroed.Names) (hb : RustAllocZeroed.Body prog ns)
    (hp : RustAllocZeroed.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (sz : Int) (hsz : 0 < sz) (hsz' : sz ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      Reaches o (fun m => ∃ (an : Int), (an % al = 0 ∧ 0 < an ∧ an + sz < U64_MOD ∧
            Fresh pre an sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes (k + 3) an).toArray [k + 3]
            (fun allocs => allocs[k + 3]? = some
              ⟨(List.replicate sz.toNat (AbstractByte.Init 0 none)).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes sz, x1, 8, .Stack, true, ()⟩,
                   ⟨(alignBytes al).toArray, x2, 8, .Stack, true, ()⟩])
          acc (allocZeroedFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  obtain ⟨hr, hr', hr''⟩ := hr
  obtain ⟨h0, h0', h0''⟩ := h0
  obtain ⟨h1, h1', h1''⟩ := h1
  obtain ⟨h2, h2', h2''⟩ := h2
  subst hk
  have hb' := hb; have hp' := hp
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [allocZeroedFrame, soloMachine, ptrBytes, alignBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  -- `Allocate`, then the counter: at the loop head, nothing written
  iterate 4 minirust_step
  have hfr : Fresh pre a_c_1 sz := Fresh.of_noOverlap (by assumption) (by first | omega | assumption)
  -- the loop (`AllocZeroedAlInv`, variant: the bytes left), then the exit
  refine Reaches.cycleEx (AllocZeroedAlInv prog gp fp vp ns al pre sz x0 x1 x2 a_c_1 a_c_3
    cf callers nb ub r raddr out) (fun j => sz.toNat - j) ?_ (by minirust_inv_depth AllocZeroedAlInv)
    0 _ ?_
  · intro j m hm
    by_cases hj : j < sz.toNat
    · exact (rustAllocZeroedAl_loop_step o prog gp fp vp ns hb' hp' al hal sz hsz hsz' pre x0 x1 x2 a_c_1 a_c_3
        cf callers nb ub r raddr out (by first | omega | assumption) (by first | omega | assumption) (by first | omega | assumption) j hj m hm).mono
        (fun _ h => .inl h) (fun _ _ h => h)
    · have hjd : j = sz.toNat := by obtain ⟨_, _, h, _⟩ := hm; omega
      subst hjd
      exact (rustAllocZeroedAl_loop_exit o prog gp fp vp ns hb' hp' al hal sz hsz hsz' pre x0 x1 x2 a_c_1 a_c_3
        cf callers nb ub r raddr out hslot hr h0 (by first | omega | assumption) (by first | omega | assumption) (by first | omega | assumption) _ hm).mono
        (fun _ h => .inr ⟨a_c_1, ⟨by first | omega | assumption, by omega, by omega, hfr⟩, h⟩) (fun _ _ h => h)
  · exact ⟨_, _, Nat.zero_le _, rfl⟩

end MiniRust.Library
