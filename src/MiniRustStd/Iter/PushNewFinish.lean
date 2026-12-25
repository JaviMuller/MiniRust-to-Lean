import MiniRustStd.Iter.PushNewDefs
import MiniRustTools.Types.Literals

/-!
# The end of the closure of `distinct`

The accumulator is moved to the return place.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The closure's last blocks: the accumulator `H` is moved to the return place and the locals die. -/
theorem pushNew_finish (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PushNew.Names) (hb : PushNew.Body prog ns) (hp : PushNew.Ptrs fp ns)
    (b s : Nat) (hbs : (b = 3 ∧ s = 4) ∨ (b = 5 ∧ s = 3)) (A J : List Allocation) (H eb ib : Bytes) (x : Int) (fnd : Bool) (hH : H.length = 24) (heb : eb.length = 8) (hib : ib.length = 8) (v : Val BasicMemory)
    (hv : ∀ L, TypedAt L Entry.vecTy v H) (k r : Nat) (raddr x0 x1 x2 x3 a4 a5 : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (hk : A.length = k) (hslot : RetSlot A r raddr 24 8)
    (hr : LocalAddr raddr 8 24) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 24) (h3 : LocalAddr x3 8 8) (h4 : LocalAddr a4 8 8) (h5 : LocalAddr a5 1 1)
    (Q : Machine BasicMemory → Prop)
    (hQ : ∀ (D : List Allocation) (acc : List Access) (c : Nat), D.length = 6 → (∀ a ∈ D, a.live = false ∧ a.kind = .Stack) →
      Q (soloMachine prog gp fp vp (A.set r ⟨H.toArray, raddr, 8, .Stack, true, ()⟩ ++ (D ++ J)) acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)) :
    ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (A ++ pushNewLocals eb H ib x fnd x0 x1 x2 x3 a4 a5 J) acc
        (pushNewFrame (PushNew.distinct__closure_0_ ns) k x0 x1 x2 x3 a4 a5 nb ub r raddr b s :: cf :: callers) out c) := by
  minirust_open hb hp
  subst hk
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := hslot.elim24
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := Bytes.twentyfour hH
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hv A
  have hchk' := fun L => (hv L).check
  clear hv
  replace hQ : Unit → _ := fun _ => hQ
  have hbl : (boolBytes fnd).length = 1 := rfl
  dsimp only [Entry.vecTy] at *
  rcases hbs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    minirust_facts
    simp only [pushNewLocals, pushNewFrame, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      refine hQ () [_, _, _, _, _, _] _ _ rfl ?_
      minirust_junk_parts

end MiniRust.Library
