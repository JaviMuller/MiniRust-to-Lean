import MiniRustStd.Iter.ExtendGrowInv
import MiniRustStd.Vec.ConvertToVecDInv
/-!
# `Vec::<T>::from_iter(iter)` with growth: the machine after the allocation

`FromStart`: the first element is read and the buffer allocated. The proof is in `Iter/FromIterGrow{Start,Rest}.lean` and `Iter/CollectGrow.lean`.
`T` is `i64` or `u64` (`usize`): its sign is the parameter `sg`.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `from_iter`'s frame behind `with_capacity` (block 8). -/
def fromFrame (sg : Signedness) (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (k i7 i8 i11 i14 i15 : Nat) (a0 a1 a5 a6 a27 a28 a2 a3 a7 a8 a11 a14 a15 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := FromIterNext.Vec_from_iter ns isz mf sg 8 (.Int ⟨sg, 8⟩) VEC_WORDS_MAX
    locals := [(⟨0⟩, ⟨a0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨a1, some (⟨k + 1⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 2⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 3⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨k + 4⟩, ())⟩), (⟨28⟩, ⟨a28, some (⟨k + 5⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨k + 6⟩, ())⟩), (⟨3⟩, ⟨a3, some (⟨k + 7⟩, ())⟩), (⟨7⟩, ⟨a7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨a8, some (⟨i8⟩, ())⟩), (⟨11⟩, ⟨a11, some (⟨i11⟩, ())⟩), (⟨14⟩, ⟨a14, some (⟨i14⟩, ())⟩), (⟨15⟩, ⟨a15, some (⟨i15⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨8⟩, next_stmt := 0, extra := () }

/-- The addresses of the locals. -/
structure FromAddrs (isz : Nat) (a0 a1 a5 a6 a27 a28 a2 a3 a7 a8 a11 a14 a15 : Int) : Prop where
  ha0 : LocalAddr a0 8 24
  ha1 : LocalAddr a1 8 isz
  ha5 : LocalAddr a5 8 8
  ha6 : LocalAddr a6 1 0
  ha27 : LocalAddr a27 1 1
  ha28 : LocalAddr a28 1 1
  ha2 : LocalAddr a2 8 24
  ha3 : LocalAddr a3 8 16
  ha7 : LocalAddr a7 8 8
  ha8 : LocalAddr a8 8 8
  ha11 : LocalAddr a11 8 8
  ha14 : LocalAddr a14 8 24
  ha15 : LocalAddr a15 8 8

def fromSlots (k i7 i8 i11 i14 i15 : Nat) : List Nat := [k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7, i7, i8, i11, i14, i15]

/-- The machine behind `with_capacity`: the first element `v` is read, the buffer `kb` for `cap` elements is new. -/
def FromStart (sg : Signedness) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (pre : List Allocation) (k : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (ib : Bytes) (cap : Nat) (v : Int)
    (m : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (acc : List Access) (c kb : Nat) (ab : Int) (d : Bytes) (i7 i8 i11 i14 i15 : Nat) (a0 a1 a5 a6 a27 a28 a2 a3 a7 a8 a11 a14 a15 : Int),
    m = soloMachine prog gp fp vp A acc (fromFrame sg ns isz mf k i7 i8 i11 i14 i15 a0 a1 a5 a6 a27 a28 a2 a3 a7 a8 a11 a14 a15 nb ub r raddr :: cf :: callers) out c ∧
    FromAddrs isz a0 a1 a5 a6 a27 a28 a2 a3 a7 a8 a11 a14 a15 ∧ (k + 7 < i7 ∧ i7 < i8 ∧ i8 < i11 ∧ i11 < i14 ∧ i14 < i15 ∧ i15 < kb ∧ kb < A.length) ∧
    d.length = 8 * cap ∧ LocalAddr ab 8 (8 * cap) ∧ (∀ i < k, A[i]? = pre[i]?) ∧
    RetSlot A k a0 24 8 ∧ A[k + 1]? = some ⟨ib.toArray, a1, 8, .Stack, true, ()⟩ ∧
    RetSlot A (k + 2) a5 8 8 ∧ A[k + 3]? = some ⟨#[], a6, 1, .Stack, true, ()⟩ ∧
    A[k + 4]? = some ⟨#[.Init 1 none], a27, 1, .Stack, true, ()⟩ ∧ A[k + 5]? = some ⟨#[.Init 1 none], a28, 1, .Stack, true, ()⟩ ∧
    RetSlot A (k + 6) a2 24 8 ∧ RetSlot A (k + 7) a3 16 8 ∧
    A[i7]? = some ⟨(i64Bytes v).toArray, a7, 8, .Stack, true, ()⟩ ∧ RetSlot A i8 a8 8 8 ∧ RetSlot A i11 a11 8 8 ∧
    A[i14]? = some ⟨(vecHdr cap (ptrBytes kb ab) 0).toArray, a14, 8, .Stack, true, ()⟩ ∧ RetSlot A i15 a15 8 8 ∧
    A[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ ∧ NewBut k (fromSlots k i7 i8 i11 i14 i15) [kb] A

/-- What the collecting functions return: a `Vec` with the elements `g 0`, …, `g (n - 1)`, its header in the result, its buffer (if `n` is not 0) a new
allocation; `ids`: the heap allocations of the call; all but the buffer are freed. -/
def CollectPost (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (r : Nat) (raddr : Int) (g : Nat → Int) (n : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (cap : Nat) (p : Option (Nat × Int)) (d : Bytes) (ids : List Nat),
    n ≤ cap ∧ cap ≤ 2 * n + 4 ∧ d.take (8 * n) = elemsI64 g 0 n ∧ (∀ i ∈ ids, pre.length ≤ i) ∧
    (∀ kb ab, p = some (kb, ab) → kb ∈ ids ∧ 0 < ab ∧ ab < U64_MOD ∧ ab % 8 = 0) ∧
    CallExitH prog gp fp vp pre r raddr 8 (vecHdr cap (vecPtr 8 p) n).toArray ids
      (fun A => VecBuf 8 8 A cap p d ∧
        ∀ i ∈ ids, (∀ ab, p ≠ some (i, ab)) → ∃ b, A[i]? = some b ∧ b.live = false ∧ b.kind = .Heap) cf callers nb out m

end MiniRust.Library.ExtendGrow
