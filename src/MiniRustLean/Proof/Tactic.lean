import Lean
import MiniRustLean.Proof.Exec

/-!
# Tactics for stepping through a concrete program

* `minirust_gen_picks`: replace every oracle answer `o.pick k d hint pred` in the goal and the
  hypotheses by a fresh variable `a_k : Int`. The validity condition of the answer (a hypothesis
  produced by `minirust_exec`) is generalised with it, so nothing is lost: the oracle is
  arbitrary anyway. This keeps the machine state small. Without it, every `pick` mentions the
  memory, which mentions the earlier answers, which mention the earlier memories, and the terms
  grow exponentially (as trees; `simp` does not preserve sharing).
* `minirust_step`: one `Machine.step` of a `Leads` goal: `Leads.step`, symbolic execution of the
  step, then `minirust_gen_picks`.
* `minirust_init`: the same for `Machine.init` in a `partialCorrect_of_init` goal.

The abstraction is done with `Expr.replace` (cached by pointer) rather than `generalize`
(`kabstract` traverses terms as trees).
-/

namespace MiniRust.Tactic
open Lean Meta Elab Tactic

/-- An oracle answer `Oracle.pick o k d hint pred` without loose bound variables. -/
def isPick (e : Expr) : Bool :=
  e.isAppOfArity ``MiniRust.Oracle.pick 5 && !e.hasLooseBVars

/-- An oracle answer in `e` whose arguments contain no other oracle answer. -/
partial def innermostPick (e : Expr) : Option Expr := do
  let p ← e.find? isPick
  for a in p.getAppArgs do
    if let some q := innermostPick a then return q
  return p

/-- The name `a_k` for the answer to the `k`-th pick. -/
def pickName (p : Expr) : MetaM Name := do
  let k ← instantiateMVars p.getAppArgs[1]!
  match k.nat? with
  | some n => return Name.mkSimple s!"a_{n}"
  | none => match k.rawNatLit? with
    | some n => return Name.mkSimple s!"a_{n}"
    | none => return `a

/-- Generalise one innermost oracle answer; `none` if there is none. -/
def genOnePick (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let hyps ← (← getLCtx).getFVarIds.filterM fun h => return !(← h.getDecl).isImplementationDetail
  let mut found := innermostPick tgt
  if found.isNone then
    for h in hyps do
      if let some p := innermostPick (← instantiateMVars (← h.getType)) then
        found := some p
        break
  let some p := found | return none
  let deps ← hyps.filterM fun h => return ((← instantiateMVars (← h.getType)).find? (· == p)).isSome
  let (_, g) ← g.revert deps (preserveOrder := true)
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let name ← pickName p
    let newType ← withLocalDeclD name (mkConst ``Int) fun x =>
      mkForallFVars #[x] (t.replace fun e => if e == p then some x else none)
    let ng ← mkFreshExprSyntheticOpaqueMVar newType (← g.getTag)
    g.assign (mkApp ng p)
    let (_, g') ← ng.mvarId!.introNP (deps.size + 1)
    return some g'

/-- Generalise every oracle answer, innermost first. -/
partial def genPicks (g : MVarId) : MetaM MVarId := do
  match ← genOnePick g with
  | some g' => genPicks g'
  | none => return g

/-- Replace every oracle answer `o.pick k …` by a fresh variable `a_k`. -/
elab "minirust_gen_picks" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← genPicks g]

end MiniRust.Tactic

namespace MiniRust

/-- After `minirust_exec`: split the `if` tree of a step into one goal per branch, with the
branch conditions as hypotheses; generalise oracle answers; then simplify every branch again
with its hypotheses, which closes the impossible ones (e.g. a misaligned freshly allocated
local, when the allocation's validity condition says it is aligned). -/
macro "minirust_branches" : tactic =>
  `(tactic| (all_goals (repeat (first | intro _ | refine ⟨?_, ?_⟩));
             all_goals (minirust_gen_picks; try minirust_exec)))

/-- Symbolically execute `Machine.init` in a `partialCorrect_of_init` goal and move to the
`Leads` goal of the initial machine (straight-line form, `Exec.of_leads_false`). -/
macro "minirust_init" : tactic =>
  `(tactic| (minirust_exec; intros; minirust_gen_picks; refine Exec.of_leads_false ?_;
             intro m hm; subst hm))

/-- One `Machine.step` of a `Leads` goal. Closes the goal when the step ends the run. -/
macro "minirust_step" : tactic =>
  `(tactic| (refine Leads.step ?_; minirust_exec; minirust_branches))

end MiniRust
