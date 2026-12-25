import MiniRustStd.Bundles.Filter
import MiniRustStd.Iter.FilterCount
import MiniRustStd.Iter.GrowRow
import MiniRustStd.Slice.IterNextAt

/-!
# `s.iter().copied().filter(p)`: the search for the next element

`next` of the filter runs `slice::Iter::try_fold` with a closure that stops at the first element the predicate accepts. `FilterMem` is the memory at the
head of that loop, `filterFrame` and `filterLocals` the loop's frame and locals there. `RefPredTo.run` gives a call of the predicate in the form of the
execution.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **A call of the predicate** on an `i64`, the environment being the field at offset 16 of the allocation `ke` (the closure in a `Filter`), in a memory
`P` that starts with `pre`. -/
theorem RefPredTo.run {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {n : FnName} {es ea : Nat} {eb x : Bytes}
    {pre : List Allocation} {b : Bool} (h : RefPredTo o prog gp fp vp n es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb x pre b) (hx : x.length = 8) :
    (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (fn2 .Bool (mutRefTy es ea) (sharedRefTy 8 8) ls bl st) ∧
    ∀ (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (ib : Bytes) (kx : Nat) (ax : Int)
      (P : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      P.length = k → RetSlot P r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Starts pre P → pre.length ≤ r → ke ≠ r → kx ≠ r → pre.length ≤ ke → pre.length ≤ kx → ke ≠ kx →
      P[ke]? = some ⟨(ib ++ eb).toArray, ae, ab, kd, true, ()⟩ → ib.length = 16 → (ae + 16) % ea = 0 → LocalAddr ae 1 (16 + eb.length) →
      P[kx]? = some ⟨x.toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 8 →
      Reaches o (CallExit prog gp fp vp P r raddr 1 #[.Init (if b then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ [⟨#[.Uninit], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes ke (ae + 16)).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx ax).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (fn2 .Bool (mutRefTy es ea) (sharedRefTy 8 8) ls bl st) st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hp, _, ls, bl, st, rfl, hn, H⟩ := h
  refine ⟨hp, ls, bl, st, hn, ?_⟩
  intro ke ae ab kd ib kx ax P k r raddr x0 x1 x2 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19
  have e := g7.eq
  have := H (P.drop pre.length) ke ae ab kd ib [] kx ax 8 .Stack [] [] g11 g12 g13
    (by rw [e]; exact ⟨by rw [List.append_nil]; exact g14, by rw [g15]; exact g16, by rw [g15]; exact g17⟩)
    (by
      rw [e]
      refine ⟨by simpa using g18, by simpa using g19.1, ?_⟩
      obtain ⟨-, q2, q3⟩ := g19
      exact ⟨by omega, q2, by simp only [List.length_nil, hx]; exact q3⟩)
    [] k r raddr x0 x1 x2 acc cf callers nb ub c out
  rw [e] at this
  simp only [List.append_nil, List.length_nil, Int.natCast_zero, Int.add_zero, Nat.cast_zero, g15] at this
  exact this g1 ⟨g8, g9, g10⟩ g2 g3 g4 g5 g6

/-- The `Filter` over a slice iterator from `a` to `e`, in the allocation `kx`: the iterator, then the predicate's environment. -/
abbrev filterCell (ks : Nat) (a e : Int) (eb : Bytes) (ax : Int) (ab : Nat) (kd : AllocationKind) : Allocation :=
  ⟨(ptrBytes ks a ++ (ptrBytes ks e ++ eb)).toArray, ax, ab, kd, true, ()⟩

/-- **The memory `P` in the search**: it starts with the caller's `pre`, where the slice is (`sl`, the elements left `S`, `sr`); the filter is in `kx`, the
place of the result is `r`. -/
structure FilterMem (pre P : List Allocation) (k ks : Nat) (a e : Int) (eb : Bytes) (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind)
    (sl S sr : Bytes) (sa : Int) (als : Nat) (kks : AllocationKind) (r : Nat) (raddr : Int) : Prop where
  starts : Starts pre P
  len : P.length = k
  cell : P[kx]? = some (filterCell ks a e eb ax ab kd)
  slice : P[ks]? = some ⟨(sl ++ (S ++ sr)).toArray, sa, als, kks, true, ()⟩
  ret : RetSlot P r raddr 16 8

/-- What stays the same during the search: the addresses, and which allocations are distinct. -/
structure FilterAt (pre : List Allocation) (k ks : Nat) (eb : Bytes) (es ea : Nat) (kx : Nat) (ax : Int) (total : Nat) (sa : Int)
    (r : Nat) (raddr : Int) : Prop where
  hks : ks < pre.length
  hkx : pre.length ≤ kx
  hkxl : kx < k
  hr : pre.length ≤ r
  hrx : kx ≠ r
  heb : eb.length = es
  hax : ax % 8 = 0
  hax' : LocalAddr ax 1 (16 + es)
  hea : ElemAlign ea
  hesa : es % ea = 0
  hes : 16 + es ≤ I64_MAX
  hsa : LocalAddr sa 1 total
  htot : total ≤ I64_MAX
  hraddr : LocalAddr raddr 8 16

/-- The frame of `try_fold` at the head of its loop. -/
def filterFrame (f : Function) (k : Nat) (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (nb : BbName) (ub : Option BbName)
    (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + 5⟩, ())⟩),
      (⟨18⟩, ⟨a18, some (⟨k + 6⟩, ())⟩), (⟨20⟩, ⟨a20, some (⟨k + 7⟩, ())⟩), (⟨23⟩, ⟨a23, some (⟨k + 8⟩, ())⟩),
      (⟨25⟩, ⟨a25, some (⟨k + 9⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨k + 10⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨k + 11⟩, ())⟩),
      (⟨5⟩, ⟨a5, some (⟨k + 12⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its locals there; `d9`, `d18`: the discriminants read in the round before. -/
def filterLocals (kx : Nat) (ax : Int) (d9 d18 : Array (AbstractByte BasicProvenance))
    (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (junk : List Allocation) : List Allocation :=
  ⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩ :: ⟨#[], x2, 1, .Stack, true, ()⟩ ::
  ⟨(ptrBytes kx (ax + 16)).toArray, x3, 8, .Stack, true, ()⟩ :: ⟨#[], a6, 1, .Stack, true, ()⟩ :: ⟨d9, a9, 8, .Stack, true, ()⟩ ::
  ⟨d18, a18, 8, .Stack, true, ()⟩ :: ⟨#[], a20, 1, .Stack, true, ()⟩ :: ⟨#[], a23, 1, .Stack, true, ()⟩ :: ⟨#[], a25, 1, .Stack, true, ()⟩ ::
  ⟨#[.Init 1 none], a27, 1, .Stack, true, ()⟩ :: ⟨#[], a4, 1, .Stack, true, ()⟩ :: ⟨#[], a5, 1, .Stack, true, ()⟩ :: junk

/-- The addresses of the loop's locals. -/
def FilterAddr (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) : Prop :=
  LocalAddr x0 8 16 ∧ LocalAddr x1 8 8 ∧ LocalAddr x2 1 0 ∧ LocalAddr x3 8 8 ∧ LocalAddr a6 1 0 ∧ LocalAddr a9 8 8 ∧ LocalAddr a18 8 8 ∧
  LocalAddr a20 1 0 ∧ LocalAddr a23 1 0 ∧ LocalAddr a25 1 0 ∧ LocalAddr a27 1 1 ∧ LocalAddr a4 1 0 ∧ LocalAddr a5 1 0

end MiniRust.Library
