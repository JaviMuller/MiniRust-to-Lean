import MiniRustCore.Logic.Call

/-!
# The facts of a bundle

`minirust_open` takes the hypotheses about a bundle (`minirust_library`, `MiniRustTools/Bundles/Command.lean`) apart: where each function is, and
what it executes.
-/

namespace MiniRust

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
