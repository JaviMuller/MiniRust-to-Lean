import MiniRustCore.Step.Call
import MiniRustTools.Calls.KillAll

/-!
# Side conditions of a call

Rules of `minirust_call_side_ext`, which `minirust_call` tries when its own rules (`MiniRustCore/Step/Call.lean`) fail: a fact about an address or
a length; an allocation read through other writes, freed nodes, appended locals and a callee's junk; a fact about every element of a list.
A rule declared later is tried earlier.

`LocalAddr a align size`: a stack local's address is aligned, non-null and in range, as one hypothesis of a summary's statement (`BoxAddr` for
heap allocations).
-/

namespace MiniRust

/-- **A stack local at `a`**: aligned to `align`, non-null, and its `size` bytes below `2^64`
(what the allocation of a local guarantees, `Memory.allocate`). One hypothesis of a summary's
statement per local; `minirust_facts` gives its three facts inside the proof, and
`minirust_call_side` proves it at a call. -/
def LocalAddr (a : Int) (align size : Nat) : Prop :=
  a % align = 0 ∧ 0 < a ∧ a + size < U64_MOD

/-- `minirust_call`'s discharger for a linear fact that mentions `Address`, `Size`, `Offset` or
`Align` (`omega` alone does not see through them). Declared first, so tried after the others. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| minirust_omega)

/-- `minirust_call`'s discharger for a lookup through `killAll` of other ids
(`minirust_call_side_ext`), with `set`s of other slots and appended locals around it. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic|
      (repeat (first
          | apply getElem?_append_of_some
          | (apply getElem?_set_of_ne_some (by omega))
          | (apply killAll_getElem?_some (by assumption)))
       first | assumption | (simp only [listNode, List.append_nil] at *; assumption)))

/-- `minirust_call`'s discharger for an allocation read past the caller's allocations and a
callee's junk: `(l ++ a₀ :: … :: junk ++ …)[l.length + i]?` by the list's literal prefix. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      simp only [getElem?_append_length_add, List.getElem?_cons_succ, List.getElem?_cons_zero]
      assumption))

/-- `minirust_call`'s discharger for an allocation read past a prefix of known length: `l.set k a`
(its length is `l.length`), e.g. a local of the caller after a callee changed one of the caller's
allocations, or any list whose length lemma is in `minirust_length`. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      rw [List.getElem?_append_right (by simp only [minirust_length]; omega)]
      simp only [minirust_length, Nat.add_sub_cancel_left, List.getElem?_cons_succ,
        List.getElem?_cons_zero]
      first | rfl | (simp [ptrBytes]; done)))

/-- `minirust_call`'s discharger for the length of a byte list built from encodings
(`minirust_length`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (simp only [minirust_length]; done))

/-- `minirust_call`'s discharger for a linear fact about the lengths of byte lists
(`minirust_length`), e.g. an address bound past a node's bytes. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (simp only [minirust_length, add_zero]; omega))

/-- `minirust_call`'s discharger for a `BoxAddr` side condition: its three facts, by `omega`
after the lengths of the byte lists (`minirust_length`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      unfold BoxAddr
      simp only [minirust_length, add_zero]
      omega))

open Lean Meta in
/-- The conjuncts of a proof of `A ∧ B ∧ …` (at most `fuel` levels deep), as proofs. -/
def splitAnd : Nat → Expr → MetaM (Array Expr)
  | 0, e => return #[e]
  | fuel + 1, e => do
    let t ← whnfR (← inferType e)
    if t.isAppOfArity ``And 2 then
      return (← splitAnd fuel (← mkAppM ``And.left #[e])) ++ (← splitAnd fuel (← mkAppM ``And.right #[e]))
    return #[e]

open Lean Meta Elab Tactic in
/-- `inst_mem h` with `h : a ∈ S`: every hypothesis `∀ x ∈ S, P x` instantiated at `a` (`P a`, its
conjunctions split), so that `omega` sees the facts about `a`. -/
elab "inst_mem " h:ident : tactic => withMainContext do
  let hm ← getLocalDeclFromUserName h.getId
  let hmTy ← instantiateMVars hm.type
  let mut facts : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == hm.fvarId then continue
    let t ← instantiateMVars d.type
    let .forallE _ A (.forallE _ B _ _) _ := t | continue
    let s ← saveState
    let x ← mkFreshExprMVar A
    if ← isDefEq (B.instantiate1 x) hmTy then
      facts := facts.push (mkApp2 d.toExpr (← instantiateMVars x) hm.toExpr)
    else s.restore
  let mut all := #[]
  for f in facts do all := all ++ (← splitAnd 64 f)
  let mut g ← getMainGoal
  for f in all do
    let (_, g') ← (← g.assert `hinst (← inferType f) f).intro1P
    g := g'
  replaceMainGoal [g]

/-- `minirust_call`'s discharger for a side condition `a ∉ S` or `∀ x ∈ S, …` from the caller's
facts `∀ x ∈ S, …` (e.g. bounds `x < n`): `inst_mem`, then `omega`. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (intro hmem; inst_mem hmem; omega))

/-- The same for a conjunction of linear facts about each element (`∀ x ∈ S, P x ∧ Q x`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      intro e' he'; inst_mem he'; (repeat' constructor) <;> omega))

/-- `minirust_call`'s discharger for a callee's `LocalAddr` hypothesis: its three facts, from the
caller's facts about the address (the allocation of the callee's local). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      unfold LocalAddr
      refine ⟨?_, ?_, ?_⟩ <;> omega))

namespace Rules.SetLookup

/-- For `open scoped MiniRust.Rules.SetLookup`: an allocation read through the writes to it and to others. -/
scoped macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      simp (disch := first | omega | (simp only [List.length_set, List.length_append]; omega)) only
        [List.getElem?_append_left, List.getElem?_set_self, List.getElem?_set_ne]
      try rfl))

end Rules.SetLookup

end MiniRust
