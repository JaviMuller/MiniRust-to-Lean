import MiniRustStd.Drop.Owned
import MiniRustTools.Calls.OwnTactic

/-!
# The drop of an owned value inside a function

`Own.glue`: a drop glue (`DropsV`) called on the first value that a function owns (`Own`, `MiniRustTools/Calls/Own.lean`); `glue_at` applies it to
a value in a local of the function that runs.
-/

namespace MiniRust
open MiniRust.Library
open MiniRust.Entry (RepV)

/-- **The glue `n` for the value `e`**, at `ax + off` in the stack allocation `kx`: its call takes the memory `X` to `M`, which has `X`'s shape
(`Remains`), and the other values are owned as before. -/
theorem Own.glue {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {n : FnName} {sz : Nat} {r : RepV} {b : Bytes} {c : List Nat} {pre X : List Allocation}
    {es : List (RepV × Bytes)} (h : Own c pre X ((r, b) :: es)) (hD : DropsV o prog gp fp vp n sz r) {kx : Nat} {ax : Int} {d : Bytes} (off : Nat)
    (hX : X[kx]? = some ⟨d.toArray, ax, 8, .Stack, true, ()⟩) (hax : BoxAddr ax d.length) (h1 : off % 8 = 0) (h2 : off + sz ≤ d.length)
    (hb : (d.drop off).take sz = b) :
    ∃ M, DropsTo o prog gp fp vp n kx (ax + off) X M ∧ (∃ c', Remains c' 0 X M) ∧
      ∀ J, (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → Own c pre (M ++ J) es := by
  obtain ⟨c', g1, g2, g3, g4, g5⟩ := h.dropped
  refine ⟨_, hD kx ax .Stack d off X c' hX hax h1 h2 (by rw [hb]; exact g1) g2 (fun hk => ?_), ⟨c', g4⟩, g5⟩
  obtain ⟨a, e1, e2⟩ := g3 kx hk
  rw [hX] at e1; cases e1; cases e2

open Lean Elab Tactic Meta in
/-- `glue_at o hD n off with M hG hS hO`: the drop glue (`hD : DropsV …`) for the first value of `o`, at offset `off` of the local `_n`
(`Own.glue`): the memory `M` after it, the glue's run `hG`, the shape `hS` of `M`, and the other values `hO`. -/
elab "glue_at " o:ident ppSpace hD:term:max ppSpace n:num ppSpace off:num " with " M:ident ppSpace hG:ident ppSpace hS:ident ppSpace hO:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? (fun e => e.isAppOfArity ``Prod.mk 4 && (e.getArg! 2).isAppOf ``LocalName.mk &&
      ((e.getArg! 2).appArg!.nat? <|> (e.getArg! 2).appArg!.rawNatLit?) == some n.getNat) | throwError "glue_at: no local _{n.getNat}"
  let p := (e.getArg! 3).getAppArgs
  let ax := p[p.size - 2]!
  let some k := p[p.size - 1]!.find? (fun e => e.isAppOf ``AllocId.mk) | throwError "glue_at: no allocation in {e}"
  let axs ← Term.exprToSyntax ax
  let ks ← Term.exprToSyntax k.appArg!
  evalTactic (← `(tactic| (
    obtain ⟨$M, $hG, ⟨_, $hS⟩, $hO⟩ := Own.glue $o $hD (kx := $ks) (ax := $axs) $off (by minirust_lookup; rfl)
      (by simp only [List.length_cons, List.length_nil, List.length_append, Nat.reduceAdd, BoxAddr]; omega) (by omega) (by simp) (by simp))))

end MiniRust
