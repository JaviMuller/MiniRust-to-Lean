import MiniRustStd.Bundles.StrWide
import MiniRustStd.Common
import MiniRustStd.Slice.Has

/-!
# The search for a needle in a short haystack: definitions

`haystack.windows(n).any(|w| w == needle)`: whether a part of the haystack is the needle (`hasSub`), and the loop's frame and memory.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- Whether `nd` is one of the parts of `hs`. -/
def hasSub (nd : List UInt8) : List UInt8 → Bool
  | [] => false
  | b :: t => decide ((b :: t).take nd.length = nd) || hasSub nd t

/-- How many positions the search has passed when it ends. -/
def winUsed (nd : List UInt8) : List UInt8 → Nat
  | [] => 0
  | b :: t => if (b :: t).length < nd.length then 0 else if (b :: t).take nd.length = nd then 1 else winUsed nd t + 1

theorem hasSub_short {nd : List UInt8} : ∀ {hs : List UInt8}, hs.length < nd.length → hasSub nd hs = false
  | [], _ => rfl
  | b :: t, h => by
    rw [hasSub, hasSub_short (by simp only [List.length_cons] at h; omega), Bool.or_false, decide_eq_false_iff_not]
    intro e
    have := congrArg List.length e
    rw [List.length_take] at this; omega

theorem winUsed_short {nd : List UInt8} : ∀ {hs : List UInt8}, hs.length < nd.length → winUsed nd hs = 0
  | [], _ => rfl
  | b :: t, h => by rw [winUsed, ite_eq_left h]

theorem hasSub_iff {nd : List UInt8} (hn : nd ≠ []) : ∀ {hs : List UInt8}, hasSub nd hs = true ↔ nd <:+: hs
  | [] => by simp [hasSub, hn]
  | b :: t => by
    rw [hasSub, Bool.or_eq_true, decide_eq_true_eq, hasSub_iff hn, List.infix_cons_iff, List.prefix_iff_eq_take]
    exact or_congr_left eq_comm

theorem hasSub_long {nd : List UInt8} (hn : nd ≠ []) {hs : List UInt8} (h : hs.length ≤ nd.length) : hasSub nd hs = decide (nd = hs) := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · rw [hasSub_short h]; symm; rw [decide_eq_false_iff_not]; intro e; subst e; omega
  · rcases hs with _ | ⟨b, t⟩
    · exact absurd (List.length_eq_zero_iff.mp h.symm) hn
    · rw [hasSub, hasSub_short (by simp only [List.length_cons] at h; omega), Bool.or_false, ← h, List.take_length]
      exact decide_eq_decide.mpr eq_comm

/-- The loop's frame at its head (block 1). -/
def winFrame (ns : WinLoop.Names) (k r : Nat) (raddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (nb : BbName) (ub : Option BbName) :
    StackFrame BasicMemory :=
  { func := WinLoop.Windows_try_fold ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + 5⟩, ())⟩), (⟨18⟩, ⟨a18, some (⟨k + 6⟩, ())⟩), (⟨20⟩, ⟨a20, some (⟨k + 7⟩, ())⟩),
      (⟨23⟩, ⟨a23, some (⟨k + 8⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨k + 9⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨k + 10⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨k + 11⟩, ())⟩),
      (⟨5⟩, ⟨a5, some (⟨k + 12⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its allocations there: the iterator is behind `(kx, ax)`, the needle's slice behind `(ke, ae)`; `J` is dead. -/
def winLocals (kx : Nat) (ax : Int) (ke : Nat) (ae : Int) (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (d9 d18 : Array (AbstractByte BasicProvenance))
    (J : List Allocation) : List Allocation :=
  ⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩ :: ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩ :: ⟨#[], x2, 1, .Stack, true, ()⟩ ::
  ⟨(ptrBytes ke ae).toArray, x3, 8, .Stack, true, ()⟩ :: ⟨#[], a6, 1, .Stack, true, ()⟩ :: ⟨d9, a9, 8, .Stack, true, ()⟩ ::
  ⟨d18, a18, 8, .Stack, true, ()⟩ :: ⟨#[], a20, 1, .Stack, true, ()⟩ :: ⟨#[], a23, 1, .Stack, true, ()⟩ :: ⟨#[], a25, 1, .Stack, true, ()⟩ ::
  ⟨#[.Init 1 none], a27, 1, .Stack, true, ()⟩ :: ⟨#[], a4, 1, .Stack, true, ()⟩ :: ⟨#[], a5, 1, .Stack, true, ()⟩ :: J

/-- `Windows<u8>`: the slice left and the length of a window. -/
def winBytes (kh : Nat) (p m n : Int) : Bytes := ptrBytes kh p ++ ((u64Bytes m).toList ++ (u64Bytes n).toList)

end MiniRust.Library
