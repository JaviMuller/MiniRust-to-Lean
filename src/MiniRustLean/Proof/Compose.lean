import MiniRustLean.Proof.Drop

/-!
# Composing summaries: the steps every summary of a function with calls repeats

A summary of a function that calls others is proved by executing its body up to each call,
applying the callee's summary there, and closing at the return. Each of these was written by
hand in the first library modules; this file has them once:

* `LocalAddr a align size`: a stack local's address is aligned, non-null and in range, as one
  hypothesis of a summary's statement (`BoxAddr` for heap allocations).
* `minirust_facts`: every fact the executor needs from a summary's hypotheses, derived at once
  (`minirust_alloc_facts`, and the three facts of each `LocalAddr`).
* `RetSlot.elim0`: the slot of a `()` result.
* `minirust_call_at [f] h entering k`: execute up to the call of `f`, apply the summary `h`, and
  unfold the machine again for the steps after the call.

The library modules proved before this file keep their hand-written forms (plan A7 converts
them); this module is imported only by the modules written after it, so that adding to it
rebuilds nothing else.
-/

namespace MiniRust

/-- **A stack local at `a`**: aligned to `align`, non-null, and its `size` bytes below `2^64`
(what the allocation of a local guarantees, `Memory.allocate`). One hypothesis of a summary's
statement per local; `minirust_facts` gives its three facts inside the proof, and
`minirust_call_side` proves it at a call. -/
def LocalAddr (a : Int) (align size : Nat) : Prop :=
  a % align = 0 ∧ 0 < a ∧ a + size < 18446744073709551616

/-- The slot of a `()` result (`RetSlot pre r addr 0 1`): an empty allocation. -/
theorem RetSlot.elim0 {pre : List Allocation} {r : Nat} {addr : Int} (h : RetSlot pre r addr 0 1) :
    r < pre.length ∧ pre[r]? = some ⟨#[], addr, 1, .Stack, true, ()⟩ := by
  obtain ⟨data, hsz, hrl, hR⟩ := h.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  exact ⟨hrl, hR⟩

/-- `minirust_call`'s discharger for a callee's `LocalAddr` hypothesis: its three facts, from the
caller's facts about the address (the allocation of the callee's local). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      unfold LocalAddr
      refine ⟨?_, ?_, ?_⟩ <;> omega))

open Lean Elab Tactic Meta in
/-- `minirust_facts`: `minirust_alloc_facts` (each allocation's lookup in the form the executor
reads, each `BoxAddr`'s three facts), and the three facts of each `LocalAddr` hypothesis. -/
elab "minirust_facts" : tactic => withMainContext do
  evalTactic (← `(tactic| minirust_alloc_facts))
  withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``LocalAddr 3 then
        let hs ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| have := ($hs).1))
        evalTactic (← `(tactic| have := ($hs).2.1))
        evalTactic (← `(tactic| have := ($hs).2.2))

/-- `minirust_call_at [f, …] h entering k`: the machine unfolded (`soloMachine`, `ptrBytes`),
execution up to the call of one of `f, …` (`minirust_steps_to`), the summary `h` applied there
with the callee's `k` entry allocations (`minirust_call'`: an exit `CallExit`, or `CallExitZ` for
drop glue), and the machine unfolded again for the steps after the call (the summary's exit machine is folded). A value the caller decodes from the
callee's result (e.g. `u64Bytes v` in its slot) is unfolded by the caller. -/
syntax "minirust_call_at " "[" ident,* "] " term " entering " num : tactic

macro_rules
  | `(tactic| minirust_call_at [$fs,*] $h entering $k) => `(tactic| (
      try simp only [soloMachine, ptrBytes] at ⊢
      minirust_steps_to [$fs,*]
      minirust_call' $h entering $k
      try simp only [soloMachine, ptrBytes] at ⊢))

/-- `minirust_call_at` for a summary with a heap exit (`minirust_call_h`): the exit is left as the
hypothesis `hexit`, for the caller to take apart before the next steps. -/
syntax "minirust_call_h_at " "[" ident,* "] " term " entering " num : tactic

macro_rules
  | `(tactic| minirust_call_h_at [$fs,*] $h entering $k) => `(tactic| (
      try simp only [soloMachine, ptrBytes] at ⊢
      minirust_steps_to [$fs,*]
      minirust_call_h $h entering $k))

open Lean Elab Tactic Meta in
/-- `minirust_open hb hp`, with `hb : B.Body prog ns …` and `hp : B.Ptrs fp ns`: the bundle's
facts in the form the executor reads. Each used bundle `X` (a field `f : X.Body prog ns.f …`) is
kept whole as `h_f` and `p_f` (a summary of `X` takes them), with its entry function's facts
added (`h_f.root`, `p_f.root`: the call of `X`'s root steps into it, or a summary applies there);
then `hb` and `hp` are taken apart (`cases`, the pointers' `∃`, `FnAt`), and the `FnIn` facts
unfolded to lookups. The preamble every composed summary repeated by hand. -/
elab "minirust_open " hb:ident ppSpace hp:ident : tactic => withMainContext do
  let env ← getEnv
  let hbTy ← whnfR (← instantiateMVars (← getLocalDeclFromUserName hb.getId).type)
  let .const bodyName _ := hbTy.getAppFn | throwError "minirust_open: {hb} is not a bundle's Body"
  let some info := getStructureInfo? env bodyName
    | throwError "minirust_open: {bodyName} is not a structure"
  let rootOf (X : Name) : MetaM String := do
    let ci ← getConstInfoDefn (X ++ `rootField)
    let .lit (.strVal r) := ci.value | throwError "minirust_open: {X}.rootField"
    return r
  let mut subs : Array (String × String) := #[]   -- (field, root of its bundle)
  for f in info.fieldNames do
    let some proj := getProjFnForField? env bodyName f | continue
    let fty := (← getConstInfo proj).type
    let some X ← forallTelescope fty fun _ t => do
        let .const n _ := t.getAppFn | return none
        return if n.lastComponentAsString == "Body" then some n.getPrefix else none
      | continue
    subs := subs.push (f.toString, ← rootOf X)
  let mut names : Array Ident := #[]
  for (f, r) in subs do
    let hf := mkIdent (.mkSimple s!"h_{f}")
    let pf := mkIdent (.mkSimple s!"p_{f}")
    let hbf := mkIdent (hb.getId ++ .mkSimple f)
    let hpf := mkIdent (hp.getId ++ .mkSimple f)
    let hfr := mkIdent (.str (.mkSimple s!"h_{f}") r)
    let pfr := mkIdent (.str (.mkSimple s!"p_{f}") r)
    evalTactic (← `(tactic| have $hf := $hbf))
    evalTactic (← `(tactic| have $pf := $hpf))
    evalTactic (← `(tactic| have := $hfr))
    evalTactic (← `(tactic| have := $pfr))
    names := names ++ #[hf, pf]
  unless names.isEmpty do evalTactic (← `(tactic| revert $names*))
  evalTactic (← `(tactic| cases $hb:ident))
  evalTactic (← `(tactic| cases $hp:ident))
  evalTactic (← `(tactic| casesm* (∃ _, _), FnAt _ _ _))
  evalTactic (← `(tactic| simp only [FnIn, Map.get?] at *))
  unless names.isEmpty do evalTactic (← `(tactic| intro $names*))

end MiniRust
