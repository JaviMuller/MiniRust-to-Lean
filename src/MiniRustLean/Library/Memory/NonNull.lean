import MiniRustLean.Proof.Compose
import MiniRustLean.Library.Bundles.Basic
import MiniRustLean.Proof.Call
import MiniRustLean.Proof.Bytes

/-!
# `NonNull::<u8>::new` and `NonNull::<[u8]>::slice_from_raw_parts`, in every program

Two calls of the allocation path (`Global::alloc_impl_runtime`, bundles `NonNullNew` and
`SliceFromRaw`, fns 140 and 137 of `rust/lib.json`), on a non-null pointer: `new` returns it as
`Some`, `slice_from_raw_parts` pairs it with a length. Neither reads memory, so the pointer's
allocation `kp` may be anything (live or not, any kind).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `NonNull::<u8>::new`'s frame right after the `Call` (block 6 is its start block). -/
def nonNullNewFrame (ns : NonNullNew.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := NonNullNew.NonNull_new ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`NonNull::<u8>::new` on a non-null pointer** (address `ap ≠ 0`, provenance `kp`): returns
`Some(ptr)`, i.e. the same 8 bytes (the null niche), and leaves no allocation live. -/
theorem nonNullNew_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : NonNullNew.Names) (hb : NonNullNew.Body prog ns) (hp : NonNullNew.Ptrs fp ns)
    (kp : Nat) (ap : Int) (hap : 0 < ap) (hap' : ap < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kp ap).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (nonNullNewFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  obtain ⟨hr, hr', hr''⟩ := hr
  obtain ⟨h0, h0', h0''⟩ := h0
  obtain ⟨h1, h1', h1''⟩ := h1
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [soloMachine, nonNullNewFrame, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

/-- `NonNull::<[u8]>::slice_from_raw_parts`'s frame right after the `Call` (block 4 is its start
block). -/
def sliceFromRawFrame (ns : SliceFromRaw.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := SliceFromRaw.NonNull_slice_from_raw_parts ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **`NonNull::<[u8]>::slice_from_raw_parts` on a non-null pointer and a length `n`**: returns
the wide pointer, the pointer's 8 bytes then `n`, and leaves no allocation live. -/
theorem sliceFromRaw_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFromRaw.Names) (hb : SliceFromRaw.Body prog ns) (hp : SliceFromRaw.Ptrs fp ns)
    (kp : Nat) (ap n : Int) (hap : 0 < ap) (hap' : ap < U64_MOD) (hn : 0 ≤ n)
    (hn' : n < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 ((ptrBytes kp ap).toArray ++ u64Bytes n)
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩])
          acc (sliceFromRawFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  obtain ⟨hr, hr', hr''⟩ := hr
  obtain ⟨h0, h0', h0''⟩ := h0
  obtain ⟨h1, h1', h1''⟩ := h1
  obtain ⟨h2, h2', h2''⟩ := h2
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, sliceFromRawFrame, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

end MiniRust.Library
