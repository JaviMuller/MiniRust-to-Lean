import MiniRustStd.Bundles.Vec
import MiniRustTools.Types.VecLayout

/-!
# `usize::unchecked_mul` and `Layout::from_size_align_unchecked`

Two pieces of the layout computations of `RawVecInner`, for any size and any alignment up to 8.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- The 8 bytes of an alignment, as symbolic execution writes them where it knows `al < 256`. -/
def alignBytes (al : Nat) : Bytes :=
  [.Init (UInt8.ofNat al) none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none,
    .Init 0 none]

/-- The bytes of a `Layout`: alignment, then size. -/
def layoutBytes (al : Nat) (s : Int) : Bytes := alignBytes al ++ (u64Bytes s).toList

/-- The layout of alignment 8, as the machine writes it. -/
theorem layoutBytes_eight (s : Int) : u64Bytes 8 ++ u64Bytes s = (layoutBytes 8 s).toArray := rfl

/-- **`<usize>::unchecked_mul(x, y)`** of a product below 2^64. -/
theorem uncheckedMul_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : UncheckedMul.Names) (hb : UncheckedMul.Body prog ns) (hp : UncheckedMul.Ptrs fp ns) (x y : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx2 : x < U64_MOD) (hy2 : y < U64_MOD)
    (hxy : 0 ≤ x * y) (hxy2 : x * y < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (x * y)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes x, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes y, x2, 8, .Stack, true, ()⟩])
          acc ({ func := UncheckedMul.num_unchecked_mul ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

/-- **`Layout::from_size_align_unchecked(size, align)`**. -/
theorem layoutFromSizeAlign_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : LayoutFromSizeAlign.Names) (hb : LayoutFromSizeAlign.Body prog ns) (hp : LayoutFromSizeAlign.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) (hs : 0 ≤ s)
    (hs2 : s < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (layoutBytes al s).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes s, x1, 8, .Stack, true, ()⟩,
                   ⟨(alignBytes al).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := LayoutFromSizeAlign.Layout_from_size_align_unchecked ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  minirust_facts
  simp only [soloMachine, layoutBytes, alignBytes, List.cons_append, List.nil_append, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

end MiniRust.Library
