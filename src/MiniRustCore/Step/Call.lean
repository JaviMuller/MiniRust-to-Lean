import MiniRustCore.Logic.Call
import MiniRustCore.Step.Run

/-!
# Calls: apply a function's summary

The tactics for the call rule of `MiniRustCore/Logic/Call.lean`:

* `minirust_split_allocs k`: regroup the allocation list of the goal so that the callee's `k` entry allocations come last, as in a summary's
  entry machine.
* `minirust_call h entering k`: apply the summary `h` at a call (after the `Call` step).
* `minirust_return`: close a summary's proof at the callee's return (`CallExit`).
* `minirust_no_leak`: the leak check at the end of the program, over the junk of every call.
-/

namespace MiniRust.Tactic
open Lean Meta Elab Tactic

/-- The elements of a list literal `[a, b, …]`, with the element type (`none` if `e` is not one). -/
partial def listLit? (e : Expr) : MetaM (Option (Expr × List Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``List.nil 1 then return some (e.appArg!, [])
  if e.isAppOfArity ``List.cons 3 then
    match ← listLit? e.appArg! with
    | some (ty, xs) => return some (ty, e.appFn!.appArg! :: xs)
    | none => return none
  return none

/-- Regroup the allocation list of the goal's machine as `pre ++ [xₙ₋ₖ₊₁, …, xₙ]`: the callee's `k`
entry allocations last, as in the entry machine of a summary (`pre ++ [entry allocations]`), so
that the two unify. The list is any right spine of `::` and `++` that ends in a list literal:
`[x₁, …, xₙ]`, `h₁ :: … :: (l ++ [x₁, …, xₙ])`, or `h :: (l₁ ++ (h' :: (l₂ ++ […])))` and the like
(a caller's allocations after earlier summarised calls: the caller's, then the dead `junk` of each
call; in a loop, also the invariant's `tail`). The last `k` elements of the spine are split off. -/
elab "minirust_split_allocs " k:num : tactic => withMainContext do
  let k := k.getNat
  let tgt ← instantiateMVars (← getMainTarget)
  let some ofArr := tgt.find? (fun e => e.isAppOfArity ``AllocList.ofArray 3)
    | throwError "minirust_split_allocs: no allocation list in the goal"
  let arr := ofArr.appArg!
  unless arr.isAppOfArity ``List.toArray 2 do
    throwError "minirust_split_allocs: the allocations are not a list"
  let l := arr.appArg!
  let ty ← instantiateMVars ((← inferType l).appArg!)
  -- the spine before the final literal: `.inl x` an element, `.inr l` a list
  let mut pieces : Array (Expr ⊕ Expr) := #[]
  let mut cur := l
  let mut xs : List Expr := []
  repeat
    if cur.isAppOfArity ``List.cons 3 then
      pieces := pieces.push (.inl cur.appFn!.appArg!); cur := cur.appArg!
    else if cur.isAppOfArity ``List.nil 1 then
      break
    else if cur.isAppOfArity ``HAppend.hAppend 6 then
      pieces := pieces.push (.inr cur.appFn!.appArg!)
      if let some (_, ys) ← listLit? cur.appArg! then
        xs := ys; break
      cur := cur.appArg!
    else throwError "minirust_split_allocs: the allocations do not end with a list literal"
  -- elements just before the literal (or the whole literal `l`) belong to its end
  while xs.length < k do
    match pieces.back? with
    | some (.inl x) => pieces := pieces.pop; xs := x :: xs
    | _ => throwError "minirust_split_allocs: fewer than {k} allocations at the end"
  let mkLit (ys : List Expr) : MetaM Expr :=
    ys.foldrM (fun y acc => mkAppM ``List.cons #[y, acc]) (mkApp (mkConst ``List.nil [Level.zero]) ty)
  let l₂ ← mkLit (xs.drop (xs.length - k))
  let rest := xs.take (xs.length - k)
  -- `pre`: the spine with the rest of the literal; a last list piece `l₀` stays `l₀` (not `l₀ ++ []`)
  let (front, base) ← match rest, pieces.back? with
    | [], some (.inr l₀) => pure (pieces.pop, l₀)
    | _, _ => do pure (pieces, ← mkLit rest)
  let pre ← front.foldrM (fun p acc => match p with
    | .inl x => mkAppM ``List.cons #[x, acc]
    | .inr l' => mkAppM ``HAppend.hAppend #[l', acc]) base
  let new ← mkAppM ``HAppend.hAppend #[pre, l₂]
  -- `l = new` by reassociating
  let pfm ← mkFreshExprMVar (← mkEq l new)
  let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run pfm.mvarId! <| evalTactic
    (← `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]))
  unless gs.isEmpty do throwError "minirust_split_allocs: could not regroup the allocations"
  -- (`simp` may prove it by `rfl`, whose inferred type would forget the regrouping)
  let pf ← mkExpectedTypeHint (← instantiateMVars pfm) (← mkEq l new)
  let r ← (← getMainGoal).rewrite tgt pf
  let g ← (← getMainGoal).replaceTargetEq r.eNew r.eqProof
  replaceMainGoal (g :: r.mvarIds)

end MiniRust.Tactic

namespace MiniRust

/-- Extension point of `minirust_call_side`: a module adds dischargers for its own side
conditions with `macro_rules | `(tactic| minirust_call_side_ext) => …`. They run only after every
alternative of `minirust_call_side` fails. -/
syntax "minirust_call_side_ext" : tactic
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| fail "minirust_call: side condition left")

/-- The side conditions of a summary applied at a call (`minirust_call`, `minirust_call_h`), in
order: by unification; the caller's return slot (`RetSlot`) found among the appended allocations;
a hypothesis; a hypothesis about one of `pre`'s allocations, carried over to `pre ++ …`; a linear
fact; a `u64Bytes` argument against the literal bytes the machine holds; an allocation (or the
return slot) made after a callee's `junk`; an allocation through earlier callees' `set`s of
other slots; then the modules' extensions (`minirust_call_side_ext`). -/
syntax "minirust_call_side" : tactic
macro_rules
  | `(tactic| minirust_call_side) => `(tactic| first
      | rfl
      | (simp only [RetSlot, List.getElem?_append_left, List.getElem?_append_right,
          List.length_append, List.length_cons, List.length_nil]; (try simp); done)
      | assumption
      | (apply getElem?_append_of_some; assumption)
      | omega
      | (simp [u64Bytes]; done)
      | (simp only [RetSlot, getElem?_append_length_add, List.getElem?_cons_succ,
          List.getElem?_cons_zero]
         first | rfl | (simp [u64Bytes]; done))
      | (repeat (first
          | apply getElem?_append_of_some
          | (apply getElem?_set_of_ne_some (by omega)))
         assumption)
      | minirust_call_side_ext)

/-- **Call rule.** `minirust_call h entering k`, on a `Leads` goal right after a `Call` step (the
callee's frame is on top, its `k` entry allocations are the last ones): apply the summary `h`
(applied to the arguments that the machine does not determine, e.g. the argument values and the
side conditions on them), and continue from each machine in which the callee has returned:
`Leads.bind` (or, for a total summary on a `Reaches` goal, `Reaches.call`). The summary's side conditions about the machine (`pre.length = k`, `RetSlot`,
facts about addresses) are closed by `rfl`, `simp`, an assumption or `omega`. The continuation's
context gets (with inaccessible names) the call's junk allocations, the accesses and the choice
counter, the fact that the junk is dead, and its consequence for the leak check at the end of
the program (`minirust_no_leak`).

The caller's return place must be a whole local of the caller (one allocation, `RetSlot`); the
callee's `k` entry allocations are its return local and its arguments. Before the call, the
machine's definitions that `minirust_step` cannot see through (e.g. a named function-pointer
table) must be unfolded after it (`simp only [soloMachine, …]`). -/
syntax "minirust_call " term " entering " num : tactic

/-- `minirust_call h entering k as junk hjunk`: `minirust_call`, naming the callee's junk and the
fact that it is dead. -/
syntax "minirust_call " term " entering " num " as " ident ident : tactic

macro_rules
  | `(tactic| minirust_call $h entering $k) => `(tactic| (
      minirust_split_allocs $k
      first | apply Leads.call | (apply Reaches.call; case hd => minirust_depth_le)
      case summary =>
        apply $h <;> minirust_call_side
      intro _ hexit
      unfold CallExit at hexit
      obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
      subst hm
      have hnoheap := CallExit.junk_noHeap hjunk))
  | `(tactic| minirust_call $h entering $k as $jn $hjn) => `(tactic| (
      minirust_split_allocs $k
      first | apply Leads.call | (apply Reaches.call; case hd => minirust_depth_le)
      case summary =>
        apply $h <;> minirust_call_side
      intro _ hexit
      unfold CallExit at hexit
      obtain ⟨$jn, _, _, $hjn, hm⟩ := hexit
      subst hm))

/-- Close a summary's proof at the callee's return: the machine is the `CallExit` machine (the
junk is the callee's allocations, all dead). The target is first simplified as the machine was
(`minirust_exec`: the same rules and hypotheses), so that the two match by `rfl`: during the steps
`simp` never enters the target (`lazyLeads`). -/
macro "minirust_return" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    first
      | (simp; done)
      | simpa using ‹∀ a ∈ _, Allocation.live a = false ∧ Allocation.kind a = AllocationKind.Stack›))

/-- The leak check at the end of the program, when the allocations include the dead `junk` of
summarised calls: no live heap allocation among them, by the `hnoheap` facts `minirust_call`
introduced (one per call). -/
macro "minirust_no_leak" : tactic => `(tactic| (
    simp only [not_or, not_exists, not_and]
    repeat' apply And.intro
    all_goals assumption))

end MiniRust
