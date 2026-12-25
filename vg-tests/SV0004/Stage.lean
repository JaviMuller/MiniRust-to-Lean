import MiniRustTools.Speed.Stage
import SV0004.Base

/-! SV-0004: the tactics of one stage of a long execution (`MiniRustTools/Speed/Stage.lean`). -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The writes in the goal's memory put in place, and the dead allocations merged. -/
macro "tidy_mem" : tactic => `(tactic| (
  repeat rw [List.set_append_right (h := by omega)]
  try minirust_store))

/-- The counts as `t + k`. -/
macro "cast_simp" "at" h:Lean.Parser.Tactic.locationHyp : tactic => `(tactic| simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Int.add_assoc, Int.reduceAdd] at $h)

/-- The writes to the caller's allocations in one order, one to each. -/
macro "norm_sets" : tactic => `(tactic| (try simp only [$(Lean.mkIdent `w1):ident, $(Lean.mkIdent `w2):ident, $(Lean.mkIdent `w3):ident, List.set_set] at ⊢))

-- A return place behind a new heap allocation.
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (unfold RetSlot; minirust_lookup; (try simp); done))

/-- Eight bytes, each written. -/
theorem set_eight {α : Type _} {l : List α} (h : l.length = 8) (b0 b1 b2 b3 b4 b5 b6 b7 : α) :
    (((((((l.set 0 b0).set 1 b1).set 2 b2).set 3 b3).set 4 b4).set 5 b5).set 6 b6).set 7 b7 = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem off_sub (a b : Int) : a + b - a = b := by omega
theorem set_i64 {d : Int} {l : Bytes} {n : Nat} {b} (h : 8 ≤ n) : (i64Bytes d ++ l).set n b = i64Bytes d ++ l.set (n - 8) b := by
  rw [List.set_append_right _ _ (by rw [i64Bytes_length]; exact h), i64Bytes_length]
theorem set_lnk {p : Option (Nat × Int)} {l : Bytes} {n : Nat} {b} (h : 8 ≤ n) : (lnk p ++ l).set n b = lnk p ++ l.set (n - 8) b := by
  rw [List.set_append_right _ _ (by rw [lnk_length]; exact h), lnk_length]
/-- A pointer written over a link. -/
theorem set_ptr_lnk {l : Bytes} (h : l.length = 8) (k : Nat) (a : Int) :
    (((((((l.set 0 (.Init (UInt8.ofNat (a.toNat % 256)) (some ⟨(⟨k⟩, ()), 0⟩))).set 1 (.Init (UInt8.ofNat (a.toNat / 256 % 256)) (some ⟨(⟨k⟩, ()), 1⟩))).set 2
      (.Init (UInt8.ofNat (a.toNat / 65536 % 256)) (some ⟨(⟨k⟩, ()), 2⟩))).set 3 (.Init (UInt8.ofNat (a.toNat / 16777216 % 256)) (some ⟨(⟨k⟩, ()), 3⟩))).set 4
      (.Init (UInt8.ofNat (a.toNat / U32_MOD % 256)) (some ⟨(⟨k⟩, ()), 4⟩))).set 5 (.Init (UInt8.ofNat (a.toNat / 1099511627776 % 256)) (some ⟨(⟨k⟩, ()), 5⟩))).set 6
      (.Init (UInt8.ofNat (a.toNat / 281474976710656 % 256)) (some ⟨(⟨k⟩, ()), 6⟩))).set 7 (.Init (UInt8.ofNat (a.toNat / 72057594037927936)) (some ⟨(⟨k⟩, ()), 7⟩)) =
      lnk (some (k, a)) := set_eight h _ _ _ _ _ _ _ _

/-- A link of a node written at its address. -/
macro "norm_links" : tactic => `(tactic| (try simp only [off_sub, Int.reduceToNat, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLeDiff, set_i64, set_lnk, set_ptr_lnk (lnk_length _)] at ⊢))

/-- `minirust_walk_at`, with the address of a field of a field as one sum and the function's own writes in place before the call. -/
macro "walk_call " "[" f:ident "] " h:term " entering " k:num : tactic => `(tactic| (
  try simp only [soloMachine, ptrBytes] at ⊢
  minirust_walk_to [$f]
  try simp only [Int.add_assoc, Int.reduceAdd] at ⊢
  tidy_mem
  norm_sets
  norm_links
  minirust_call' $h entering $k
  check_ok
  try simp only [soloMachine, ptrBytes] at ⊢
  minirust_tidy))

end MiniRust.VGTest.SV0004
