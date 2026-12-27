import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.Lookup
import MiniRustTools.Calls.Own

/-!
# Tactics for functions that own heap values

For `Own` (`MiniRustTools/Calls/Own.lean`) in a proof by symbolic execution: at a call (`own_call`), after it (`norm_exit`, `seg_split`, `split_new`,
`pos_canon`), at a drop (`own_here`) and at the return (`at_exit`, `own_return`, `own_return_seg`).
-/

namespace MiniRust
open Lean Elab Tactic Meta
/-- The position of the allocation of address `a` in the list `l`, as the tactics write positions: `pre.length + (J.length + 3)` for the
allocation behind `pre`, three literal ones and `J`. -/
partial def posOf (a l : Expr) : MetaM (Option Expr) := do
  let l := l.consumeMData
  if l.isAppOfArity ``List.cons 3 then
    let hd ← whnfR (l.getArg! 1)
    if hd.isAppOf ``Allocation.mk && hd.getAppArgs.any (· == a) then return some (mkNatLit 0)
    let some e ← posOf a (l.getArg! 2) | return none
    if let some n := e.nat? then return some (mkNatLit (n + 1))
    if e.isAppOfArity ``HAdd.hAdd 6 then
      if let some n := (e.getArg! 5).nat? then return some (← mkAdd (e.getArg! 4) (mkNatLit (n + 1)))
    return some (← mkAdd e (mkNatLit 1))
  if l.isAppOfArity ``HAppend.hAppend 6 then
    let some e ← posOf a (l.getArg! 5) | return none
    let n ← mkAppM ``List.length #[l.getArg! 4]
    if e.nat? == some 0 then return some n
    return some (← mkAdd n e)
  return none
/-- `h : k = …`, the position of the allocation of address `a`, in the form of `posOf`. -/
elab "pos_canon " h:ident a:ident : tactic => withMainContext do
  let av := (← getLocalDeclFromUserName a.getId).toExpr
  let tgt ← instantiateMVars (← getMainTarget)
  let ls := (tgt.find? fun e => e.isAppOfArity ``HAppend.hAppend 6 && (e.getArg! 0).isAppOf ``List && !(e.getArg! 0).appArg!.isAppOf ``AbstractByte && (e.getArg! 5).hasAnyFVar (· == av.fvarId!))
  let some l := ls | throwError "pos_canon: no list of allocations with {av}"
  let some e ← posOf av l | throwError "pos_canon: {av} is not the address of an allocation of the list{indentExpr l}"
  let some (_, k, _) := (← instantiateMVars (← inferType (← getLocalDeclFromUserName h.getId).toExpr)).eq? | throwError "pos_canon: not an equation"
  let t ← Term.exprToSyntax (← mkEq k e)
  evalTactic (← `(tactic| replace $h : $t := by omega))

/-- The smallest different parts of `a` and `b` (up to reducible unfolding). -/
partial def diffs (a b : Expr) (n : Nat) : MetaM (Array (Expr × Expr)) := do
  let a ← instantiateMVars a; let b ← instantiateMVars b
  if ← withAssignableSyntheticOpaque (withReducible (isDefEq a b)) then return #[]
  if n > 0 && a.getAppFn.constName? == b.getAppFn.constName? && a.getAppFn.isConst && a.getAppNumArgs == b.getAppNumArgs then
    let mut r := #[]
    for x in a.getAppArgs, y in b.getAppArgs do r := r ++ (← diffs x y (n - 1))
    if r.size > 0 then return r
  return #[(a, b)]
/-- `rfl`, or the parts where the two sides differ. -/
elab "rfl_or_diff" : tactic => withMainContext do
  let some (_, a, b) := (← instantiateMVars (← getMainTarget)).eq? | throwError "not an equation"
  let r ← diffs a b 60
  if r.isEmpty then evalTactic (← `(tactic| with_reducible rfl))
  else
    -- numbers written in two ways: `omega` proves them equal
    let mut done : Array Expr := #[]
    for (x, y) in r do
      if (← whnfR (← inferType x)).isConstOf ``Nat && !done.contains y then
        let xs ← Term.exprToSyntax x; let ys ← Term.exprToSyntax y
        if ← (do evalTactic (← `(tactic| rw [show ($ys : Nat) = $xs from by omega])); pure true) <|> pure false then done := done.push y
    if (← getUnsolvedGoals).isEmpty then return
    if done.size > 0 then
      let some (_, a, b) := (← instantiateMVars (← getMainTarget)).eq? | throwError "not an equation"
      if (← diffs a b 60).isEmpty then return ← evalTactic (← `(tactic| with_reducible rfl))
    let mut m := m!"DIFF"
    for (x, y) in r do m := m ++ m!"\n{x}\n  =?=\n{y}"
    throwError m!"{m}\nSTUCK\n{(← getMainGoal)}"

/-- The parts of the list `l` before and behind its element `y`. -/
partial def splitList (y l : Expr) : MetaM (Option (Expr × Expr)) := do
  let l ← instantiateMVars l.consumeMData
  if l.isAppOfArity ``List.cons 3 then
    if ← withReducible (isDefEq (l.getArg! 1) y) then return some (← mkAppOptM ``List.nil #[l.getArg! 0], l.getArg! 2)
    let some (m, n) ← splitList y (l.getArg! 2) | return none
    return some (← mkAppM ``List.cons #[l.getArg! 1, m], n)
  if l.isAppOfArity ``HAppend.hAppend 6 then
    let some (m, n) ← splitList y (l.getArg! 5) | return none
    return some (← mkAppM ``HAppend.hAppend #[l.getArg! 4, m], n)
  return none
/-- Proves `l = ?m ++ y :: ?n`. -/
elab "split_list" : tactic => withMainContext do
  let some (_, l, r) := (← instantiateMVars (← getMainTarget)).eq? | throwError "split_list: not an equation"
  unless r.isAppOfArity ``HAppend.hAppend 6 && (r.getArg! 5).isAppOfArity ``List.cons 3 do throwError "split_list: no list with an element to find"
  let some (m, n) ← splitList ((r.getArg! 5).getArg! 1) l | throwError "split_list: the element is not in the list"
  unless ← withAssignableSyntheticOpaque (isDefEq (r.getArg! 4) m <&&> isDefEq ((r.getArg! 5).getArg! 2) n) do throwError "split_list: the parts are not free"
  evalTactic (← `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append]))

/-- `minirust_split_new`, with the equation of the junk substituted. -/
macro "split_new " hcj:ident hpost:ident hkn:ident : tactic => `(tactic| (
    have hsplit := CallJunk.split $hcj (by simp) $hpost (by simpa using $hkn)
    clear $hcj $hpost $hkn
    obtain ⟨j₁, j₂, hj, $hkn, hd₁, hd₂⟩ := hsplit
    subst hj
    simp at $hkn:ident
    have hnoheap₁ := CallExit.junk_noHeap hd₁
    have hnoheap₂ := CallExit.junk_noHeap hd₂))

/-- Keeps the hypothesis `o` through a walk, which clears the facts that name dead locals; `show_own o` gives it back. -/
macro "hide_own " o:ident : tactic => `(tactic| replace $o := PLift.up $o)
macro "show_own " o:ident : tactic => `(tactic| replace $o := PLift.down $o)

/-- The lists of a call's exit, with the write in place. -/
macro "norm_exit" "at" hs:(ppSpace colGt ident)+ : tactic => `(tactic| simp (disch := omega) only [List.set_append_right, List.set_append_left, Nat.add_sub_cancel_left,
  Nat.sub_self, List.set_cons_succ, List.set_cons_zero, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub] at $hs*)
/-- The same for the goal. -/
macro "norm_goal" : tactic => `(tactic| simp (disch := omega) only [List.set_append_right, List.set_append_left, Nat.add_sub_cancel_left,
  Nat.sub_self, List.set_cons_succ, List.set_cons_zero, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub])

/-- `SameHeap` of two memories of known shape: the same segments and heap allocations, stack allocations changed or added. -/
macro "same_heap" : tactic => `(tactic| (
  repeat first
    | exact SameHeap.refl _
    | (apply SameHeap.app)
    | (refine SameHeap.cons rfl rfl ?_)
    | (refine SameHeap.cons_same ?_)
    | (refine SameHeap.nil_cons rfl ?_)
    | exact SameHeap.nil_all (by assumption)
    | (refine SameHeap.nil_app (by assumption) ?_)
    | (with_reducible refine SameHeap.to_app ?_)))
/-- `NoStack` of a list of known shape. -/
macro "no_stack" : tactic => `(tactic| (
  repeat first
    | exact NoStack.nil
    | assumption
    | exact NoStack.of_dead (by assumption)
    | (refine NoStack.cons rfl ?_)
    | (refine NoStack.consH rfl ?_)
    | (refine NoStack.app (by first | assumption | exact NoStack.of_dead (by assumption)) ?_)))

/-- The return (`CallExitO`) of a function that owns `o`: its result is in the caller's place `r`, its own stack allocations are dead. -/
macro "own_return " o:ident ppSpace hR:ident ppSpace hrl:ident : tactic => `(tactic| (
  iterate 5 (apply Exists.intro)
  refine ⟨rfl, ?_, rfl⟩
  refine Own.exit' (Own.ret $o $hR ?_ ?_ ?_ ?_) ?_ ?_
  · first | (simp; done) | assumption
  · intro i hi hne
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_append_left hi, List.getElem?_set_ne (Ne.symm hne)]
  · rw [List.getElem?_append_left (by simpa using $hrl), List.getElem?_set_self $hrl]
  · refine SameHeap.ret $hR rfl (by rfl) ?_
    same_heap
  · simp
  · no_stack))

/-- At the function's return: the exit condition; otherwise the step that is stuck. -/
elab "at_exit" : tactic => do
  if topFrameAbstract (← instantiateMVars (← getMainTarget)) then
    evalTactic (← `(tactic| (refine Reaches.here (M := BasicMemory) ?_; try minirust_exec)))
  else throwError "at_exit: the function has not returned"

/-- `own_here o`: the values that `o` owns, in the memory of the goal's machine. -/
elab "own_here " o:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some a := tgt.find? (fun e => e.isAppOf ``AllocList.ofArray && e.getAppNumArgs > 0) | throwError "own_here: no memory in the goal"
  let .app (.app (.const ``List.toArray _) _) Z := a.appArg! | throwError "own_here: the memory is not a list"
  let Zs ← Term.exprToSyntax Z
  evalTactic (← `(tactic| (
    replace $o := Own.step (Y := $Zs) $o (fun i hi => ?hk) ?hs
    case hs => same_heap
    case hk => first | rfl | (simp only [List.getElem?_append_left hi]; done) | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]))))

/-- The shape of the memory after a drop: `h : Remains c 0 X M` for a known `X` and a variable `M`. The caller's segment keeps its `Remains` (`hP`).
The positions in the goal, in `h` and in `o` name the new segments. -/
macro "seg_split " h:ident " caller " hP:ident " with " o:ident : tactic => `(tactic| (
  have h1 := Remains.app $h
  clear $h
  obtain ⟨M1, M2, hE, $hP, $h⟩ := h1
  subst hE
  (have hl := ($hP).1; (try simp only [← hl]); (try simp only [← hl] at $h:ident); (try simp only [← hl] at $o:ident); clear hl)
  repeat first
    | (have h1 := Remains.cons $h (by rfl)
       clear $h
       obtain ⟨M3, hE, $h⟩ := h1
       subst hE)
    | (have h1 := Remains.app $h
       clear $h
       obtain ⟨M4, M5, hE, hN, $h⟩ := h1
       subst hE
       (have hl := hN.1; (try simp only [← hl]); (try simp only [← hl] at $h:ident); (try simp only [← hl] at $o:ident); clear hl)
       replace hN := Remains.noStack hN (by first | assumption | exact NoStack.of_dead (by assumption) | (no_stack; done)))
  first
    | (have hE := Remains.nil $h; subst hE; clear $h)
    | (replace $h := Remains.noStack $h (by first | assumption | exact NoStack.of_dead (by assumption) | (no_stack; done)))))

/-- `seg_split` when no other fact names positions. -/
macro "seg_split " h:ident " caller " hP:ident : tactic => `(tactic| seg_split $h caller $hP with $h)

/-- `own_return` after a drop: `hP : Remains c' 0 pre pre'` for the caller's memory. -/
macro "own_return_seg " o:ident ppSpace hR:ident ppSpace hP:ident : tactic => `(tactic| (
  have hP' := Remains.slot $hP $hR rfl
  have hPl := ($hP).1
  iterate 5 (apply Exists.intro)
  refine ⟨rfl, ?_, rfl⟩
  refine Own.exit' (Own.ret $o $hR ?_ ?_ ?_ ?_) ?_ ?_
  · first | (simp; done) | assumption
  · intro i hi hne
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_append_left (by omega), List.getElem?_set_ne (Ne.symm hne)]
  · rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_self (by omega)]
  · refine SameHeap.ret hP' rfl (by rfl) ?_
    same_heap
  · simp only [List.length_set]; omega
  · no_stack))

/-- `own_call o k`: at a callee's entry with `k` allocations, the values that `o` owns, in the caller's memory. -/
elab "own_call " o:ident ppSpace k:num : tactic => do
  evalTactic (← `(tactic| minirust_split_allocs $k))
  withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let some a := tgt.find? (fun e => e.isAppOf ``AllocList.ofArray && e.getAppNumArgs > 0) | throwError "own_call: no memory in the goal"
    let .app (.app (.const ``List.toArray _) _) Z := a.appArg! | throwError "own_call: the memory is not a list"
    unless Z.isAppOfArity ``HAppend.hAppend 6 do throwError "own_call: no entry allocations"
    let Zs ← Term.exprToSyntax Z.appFn!.appArg!
    evalTactic (← `(tactic| (
      replace $o := Own.step (Y := $Zs) $o (fun i hi => ?hk) ?hs
      case hs => first | same_heap | (refine SameHeap.trans (Y := _ ++ []) (by rw [List.append_nil]; exact .refl _) ?_; same_heap)
      case hk => first | rfl | exact List.getElem?_append_left hi | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]))))

end MiniRust
