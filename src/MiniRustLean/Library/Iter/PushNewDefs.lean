import MiniRustLean.Library.Vec.Push
import MiniRustLean.Library.Vec.Deref
import MiniRustLean.Library.Vec.DropAny
import MiniRustLean.Library.Vec.ToVecZero
import MiniRustLean.Library.Bundles.FoldVec
import MiniRustLean.Proof.ClosureHeap
import MiniRustLean.Proof.ClosurePred
import MiniRustLean.Proof.EntryVec
import MiniRustLean.Proof.CallHeapSplit

/-!
# The closure that appends an element which the accumulator does not hold yet

The reference program is `rust/pushnew.rs`.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

-- `|mut acc, &x| if acc.contains(&x) { acc } else { acc.push(x); acc }`; `contains` is left open.
minirust_generic_library PushNew from "../rust/pushnew.json" fn 16 uses VecDeref, VecPush leaving 31, 3

/-- `&[T]`, for elements of `sz` bytes aligned to `al`. -/
abbrev sliceRefTy (sz al : Nat) : Ty := .Ptr (.Ref .Immutable ⟨.Slice sz al, true, .Slice [], true, true⟩)

/-- **The function `n` is `<[i64]>::contains`**: called on the elements `l` of a `Vec`'s buffer and a reference to a local that holds `x`, it returns whether `x` is
one of them and changes nothing. -/
def ContainsI64 (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (n : FnName) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn2 .Bool (sliceRefTy 8 8) (sharedRefTy 8 8) ls bl st ∧ FnIn prog n f ∧
  ∀ (A : List Allocation) (l : List Int) (x : Int) (q : Option (Nat × Int)) (cap : Nat) (D : Bytes) (kX : Nat) (aX : Int),
    (∀ y ∈ l, I64 y) → I64 x → VecBuf 8 8 A cap q D → l.length ≤ cap → D.take (8 * l.length) = l.flatMap i64Bytes →
    A[kX]? = some ⟨(i64Bytes x).toArray, aX, 8, .Stack, true, ()⟩ → LocalAddr aX 8 8 →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      A.length = k → RetSlot A r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 8 8 → kX ≠ r →
      Reaches o (CallExit prog gp fp vp A r raddr 1 (boolBytes (l.contains x)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (A ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
              ⟨(vecPtr 8 q ++ (u64Bytes l.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨(ptrBytes kX aX).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

/-- The closure's frame after its call of `contains`, at the statement `s` of block `b`. -/
def pushNewFrame (f : Function) (k : Nat) (x0 x1 x2 x3 a4 a5 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (b s : Nat) :
    StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 5⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := s
    extra := () }

/-- The closure's locals after its call of `contains`: the return value, the environment, the accumulator `H`, the item, `x`, and whether it was found; then dead ones. -/
def pushNewLocals (eb H ib : Bytes) (x : Int) (b : Bool) (x0 x1 x2 x3 a4 a5 : Int) (J : List Allocation) : List Allocation :=
  ⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨eb.toArray, x1, 8, .Stack, true, ()⟩ :: ⟨H.toArray, x2, 8, .Stack, true, ()⟩ ::
   ⟨ib.toArray, x3, 8, .Stack, true, ()⟩ :: ⟨(i64Bytes x).toArray, a4, 8, .Stack, true, ()⟩ :: ⟨(boolBytes b).toArray, a5, 1, .Stack, true, ()⟩ :: J

theorem bytes_twentyfour' {l : Bytes} (h : l.length = 24) :
    ∃ a b c d e f g i a' b' c' d' e' f' g' i' a1 b1 c1 d1 e1 f1 g1 i1,
      l = [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1] := by
  match l, h with
  | [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1], _ =>
    exact ⟨a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1, rfl⟩

end MiniRust.Library
