import Lean
import SV0004.Base

/-! SV-0004: a long execution cut into stages (`Stage`), each a module, and the tactics of one stage. -/

/-!
# A long execution in stages

`noncomputable def A : Stage G := by intro …; stage => tacs` runs `tacs` and stops: the goal that is left, with all its hypotheses, becomes the
statement `A.1`, and `A.2 : A.1 → G`; the context starts empty there. The next declaration goes on, in the same module or in the next one: `theorem B : A.1 := by stage_intro A; tacs`
(or `def B : Stage A.1`), and `A.2 B : G`. Lean releases the memory of a proof's execution at the end of its declaration.
-/

namespace MiniRust

/-- A statement that `G` follows from. -/
def Stage (G : Prop) : Type := { S : Prop // S → G }

open Lean Elab Tactic Meta

/-- `quiet => tacs`: `tacs` without info trees and without a saved state for every tactic. Lean keeps both until the end of the
declaration, with the whole goal at every step. -/
elab "quiet" " => " t:tacticSeq : tactic =>
  Term.withoutTacticIncrementality true <| withEnableInfoTree false <| evalTactic t

/-- Stops the proof when an earlier step logged an error (a call with a side condition left goes on with unknowns). -/
elab "check_ok" : tactic => do
  if (← Lean.Core.getMessageLog).hasErrors then throwError "stopped after the first error"

/-- Proves `Stage G` by `tacs`, which leave one goal: the statement. -/
elab "stage" " => " t:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← whnf (← g.getType)
    let .app (.app (.const ``Subtype _) _) p := tgt | throwError "stage: not a Stage"
    let .lam _ _ (.forallE _ _ G _) _ := p | throwError "stage: not a Stage"
    let top ← mkFreshExprSyntheticOpaqueMVar G
    setGoals [top.mvarId!]
    Term.withoutTacticIncrementality true <| withEnableInfoTree false <| evalTactic t
    let gs ← getUnsolvedGoals
    let [g'] := gs | throwError "stage: {gs.length} goals are left, not one"
    -- the goal left, closed over its whole context
    let (T, xs) ← g'.withContext do
      let mut xs := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail then
          if d.isLet then throwError "stage: a local definition {d.userName}"
          xs := xs.push d.toExpr
      return (← instantiateMVars (← mkForallFVars xs (← instantiateMVars (← g'.getType))), xs)
    if T.hasMVar then throwError "stage: the goal has unknowns"
    if T.hasFVar then throwError "stage: the goal depends on a variable outside its context"
    let pf ← withLocalDeclD `h T fun h => do
      g'.assign (mkAppN h xs)
      mkLambdaFVars #[h] (← instantiateMVars top)
    g.assign (mkApp4 (.const ``Subtype.mk [1]) (mkSort 0) p T pf)
  setGoals []

/-- Starts the next stage: the statement `A.1`, its hypotheses under their names. -/
elab "stage_intro " a:ident : tactic => do
  let c ← realizeGlobalConstNoOverloadWithInfo a
  let g ← getMainGoal
  let T ← instantiateMVars (← g.getType)
  let e ← match T with
    | .proj _ 0 e => pure e
    | _ => if T.isAppOfArity ``Subtype.val 3 then pure T.appArg! else throwError "stage_intro: not the statement of a stage"
  unless e.getAppFn.isConstOf c do throwError "stage_intro: not the statement of {c}"
  let e ← whnfD e
  unless e.isAppOfArity ``Subtype.mk 4 do throwError "stage_intro: {c} has no statement"
  let g ← (← g.change (e.getArg! 2)).cleanup
  let mut n := 0
  let mut t := e.getArg! 2
  repeat
    match t with
    | .forallE _ _ b _ => n := n + 1; t := b
    | .mdata _ b => t := b
    | _ => break
  let (_, g) ← g.introNP n
  replaceMainGoal [g]

end MiniRust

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
      (.Init (UInt8.ofNat (a.toNat / 4294967296 % 256)) (some ⟨(⟨k⟩, ()), 4⟩))).set 5 (.Init (UInt8.ofNat (a.toNat / 1099511627776 % 256)) (some ⟨(⟨k⟩, ()), 5⟩))).set 6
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
