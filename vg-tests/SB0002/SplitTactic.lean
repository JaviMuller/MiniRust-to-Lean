import MiniRustLean.Proof.ClosureCall
import SB0002.SplitBase

/-! SB-0002: tactics for owned values with many locals. -/

/-! Owned values in the memory of a long run: the comparison of two memories of known shape without unification of the cells. -/
namespace MiniRust
open MiniRust.Library
open MiniRust.Entry (RepV)

theorem keep_app {A X Y : List Allocation} {n : Nat} (h : A.length = n) : ∀ i, i < n → (A ++ Y)[i]? = (A ++ X)[i]? := fun i hi => by
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

theorem SameHeap.nil_dead {J : List Allocation} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : SameHeap [] J := by
  simpa using SameHeap.nil_app hJ (.refl [])

open Lean Elab Tactic Meta in
/-- The proof of `SameHeap X Y` for two memories of known shape. -/
partial def sameHeapProof (X Y : Expr) : MetaM Expr := do
  let X := X.consumeMData; let Y := Y.consumeMData
  if X == Y then return ← mkAppM ``SameHeap.refl #[X]
  let stack (x : Expr) : MetaM (Option Expr) := do
    let k ← mkAppM ``Allocation.kind #[x]
    let st := mkConst ``AllocationKind.Stack
    let ok ← if x.isAppOfArity ``Allocation.mk 8 then withReducible (isDefEq (x.getArg! 5) st) else isDefEq k st
    if ok then return some (← mkExpectedTypeHint (← mkEqRefl st) (← mkEq k st)) else return none
  match X.app3? ``List.cons, Y.app3? ``List.cons with
  | some (_, x, X'), some (_, y, Y') =>
    if x == y then return mkAppN (mkConst ``SameHeap.cons_same) #[x, X', Y', ← sameHeapProof X' Y']
    let some hx ← stack x | throwError "same_heap2: not a stack allocation {x}"
    let some hy ← stack y | throwError "same_heap2: not a stack allocation {y}"
    return mkAppN (mkConst ``SameHeap.cons) #[x, y, X', Y', hx, hy, ← sameHeapProof X' Y']
  | _, _ =>
    let app? (e : Expr) : Option (Expr × Expr) := if e.isAppOfArity ``HAppend.hAppend 6 then some (e.getArg! 4, e.getArg! 5) else none
    match app? X, app? Y with
    | some (A, X'), some (B, Y') =>
      if A == B then
        return mkAppN (mkConst ``SameHeap.app) #[A, X', Y', ← sameHeapProof X' Y']
      throwError "same_heap2: different lists {A} and {B}"
    | none, some (B, Y') =>
      let nil ← mkAppOptM ``List.nil #[some (← inferType X).appArg!]
      if X == B then
        return mkAppN (mkConst ``SameHeap.to_app) #[B, Y', ← sameHeapProof nil Y']
      if X.isAppOf ``List.nil then
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let T := mkAppN (mkConst ``SameHeap.nil_app) #[B, Y']
          let .forallE _ hJ _ _ ← inferType T | continue
          if ← withReducible (isDefEq d.type hJ) then return mkAppN T #[d.toExpr, ← sameHeapProof X Y']
        throwError "same_heap2: nothing says that {B} is dead"
      throwError "same_heap2: {X} against {Y}"
    | _, _ =>
      if X.isAppOf ``List.nil then
        if let some (_, y, Y') := Y.app3? ``List.cons then
          let some hy ← stack y | throwError "same_heap2: not a stack allocation {y}"
          return mkAppN (mkConst ``SameHeap.nil_cons) #[y, Y', hy, ← sameHeapProof X Y']
        let T := mkAppN (mkConst ``SameHeap.nil_dead) #[Y]
        let .forallE _ hJ _ _ ← inferType T | throwError "same_heap2"
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if ← withReducible (isDefEq d.type hJ) then return mkApp T d.toExpr
      throwError "same_heap2: {X} against {Y}"

open Lean Elab Tactic Meta in
elab "same_heap2" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``SameHeap 2 do throwError "same_heap2: not a SameHeap"
  g.assign (← sameHeapProof (t.getArg! 0) (t.getArg! 1))
  replaceMainGoal []

open Lean Meta in
/-- `hN`, or `rfl` where it says nothing (`pre.length = pre.length` became `True`). -/
def lenProof (hN : Ident) (A : Expr) : MetaM Expr := do
  if let some d := (← getLCtx).findFromUserName? hN.getId then
    if (← instantiateMVars d.type).isAppOfArity ``Eq 3 then return d.toExpr
  mkEqRefl (← mkAppM ``List.length #[A])

open Lean Elab Tactic Meta in
/-- `own_mem2 o hN`: the values that `o` owns, in the memory of the goal's machine, or (with `call k`) in the caller's part of it at a callee's entry with `k` allocations;
`hN : N.length = pre.length` for the caller's part `N` of both. -/
def ownMem (o hN : Ident) (atCall : Bool) : TacticM Unit := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some a := tgt.find? (fun e => e.isAppOf ``AllocList.ofArray && e.getAppNumArgs > 0) | throwError "own_mem2: no memory in the goal"
  let .app (.app (.const ``List.toArray _) _) Z := a.appArg! | throwError "own_mem2: the memory is not a list"
  let Z ← if atCall then
      if Z.isAppOfArity ``HAppend.hAppend 6 then pure (Z.getArg! 4) else throwError "own_mem2: no entry allocations"
    else pure Z
  let d ← getLocalDeclFromUserName o.getId
  let T ← instantiateMVars d.type
  unless T.isAppOfArity ``Own 4 do throwError "own_mem2: not an Own"
  let X := T.getArg! 2
  let hs ← sameHeapProof X Z
  let pre := T.getArg! 1
  let app (e : Expr) := e.isAppOfArity ``HAppend.hAppend 6
  unless app X && app Z && X.getArg! 4 == Z.getArg! 4 do throwError "own_mem2: the caller's parts differ"
  let hk ← mkAppOptM ``keep_app #[some (X.getArg! 4), some (X.getArg! 5), some (Z.getArg! 5), none, some (← lenProof hN (X.getArg! 4))]
  let p ← mkAppOptM ``Own.step #[some (T.getArg! 0), some pre, some X, some Z, some (T.getArg! 3), some d.toExpr, some hk, some hs]
  let g ← getMainGoal
  let (_, g) ← (← g.assert o.getId (mkAppN T.getAppFn (T.getAppArgs.set! 2 Z)) p).intro1P
  let g ← g.tryClear d.fvarId
  replaceMainGoal [g]

open Lean Elab Tactic in
elab "own_mem2 " o:ident ppSpace hN:ident : tactic => ownMem o hN false
open Lean Elab Tactic in
elab "own_call2 " o:ident ppSpace hN:ident ppSpace k:num : tactic => do
  evalTactic (← `(tactic| minirust_split_allocs $k)); ownMem o hN true

/-! ## The memory after a call -/

/-- All of `L` are stack allocations. -/
inductive AllStack : List Allocation → Prop
  | nil : AllStack []
  | cons {x : Allocation} {L : List Allocation} (hx : x.kind = .Stack) (h : AllStack L) : AllStack (x :: L)

theorem Seg.stackApp {c : List Nat} {L : List Allocation} (hL : AllStack L) : ∀ {n : Nat} {X M : List Allocation}, Seg c n (L ++ X) M →
    ∃ M', M = L ++ M' ∧ Seg c (n + L.length) X M' := by
  induction hL with
  | nil => intro n X M h; exact ⟨M, rfl, h⟩
  | @cons x L hx _ ih =>
    intro n X M h
    obtain ⟨M1, rfl, h1⟩ := Seg.cons h hx
    obtain ⟨M2, rfl, h2⟩ := ih h1
    exact ⟨M2, rfl, by rw [List.length_cons, show n + (L.length + 1) = n + 1 + L.length by omega]; exact h2⟩

open Lean Elab Tactic Meta in
/-- `seg_prefix h h1`: from `h : Seg c n (x₀ :: … :: X) M` with stack allocations `xᵢ`, `h1 : ∃ M', M = x₀ :: … :: M' ∧ Seg c _ X M'`. -/
elab "seg_prefix " h:ident ppSpace h1:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let T ← instantiateMVars d.type
  unless T.isAppOfArity ``Seg 4 do throwError "seg_prefix: not a Seg"
  let st := mkConst ``AllocationKind.Stack
  let mut xs : Array Expr := #[]
  let mut X := T.getArg! 2
  repeat
    let some (_, x, X') := X.app3? ``List.cons | break
    unless x.isAppOfArity ``Allocation.mk 8 do break
    unless ← withReducible (isDefEq (x.getArg! 5) st) do break
    xs := xs.push x; X := X'
  if xs.isEmpty then throwError "seg_prefix: no stack allocation in front"
  let ty := (← inferType X).appArg!
  let nil := mkApp (mkConst ``List.nil [Level.zero]) ty
  let cons (x l : Expr) := mkAppN (mkConst ``List.cons [Level.zero]) #[ty, x, l]
  let mut L := nil
  let mut p := mkConst ``AllStack.nil
  for x in xs.reverse do
    let hx ← mkExpectedTypeHint (← mkEqRefl st) (← mkEq (← mkAppM ``Allocation.kind #[x]) st)
    p := mkAppN (mkConst ``AllStack.cons) #[x, L, hx, p]
    L := cons x L
  let M := T.getArg! 3
  let n := T.getArg! 1
  let pf := mkAppN (mkConst ``Seg.stackApp) #[T.getArg! 0, L, p, n, X, M, d.toExpr]
  let ex ← withLocalDeclD `M' (← inferType X) fun M' => do
    let r := xs.foldr cons M'
    let n' ← mkAppM ``HAdd.hAdd #[n, ← mkAppM ``List.length #[L]]
    mkAppM ``Exists #[← mkLambdaFVars #[M'] (mkAnd (← mkEq M r) (mkAppN (mkConst ``Seg) #[T.getArg! 0, n', X, M']))]
  let g ← getMainGoal
  let (_, g) ← (← g.assert h1.getId ex pf).intro1P
  replaceMainGoal [g]

/-- `segs` with whole pieces of locals at a time. -/
macro "segs2 " h:ident " caller " hP:ident : tactic => `(tactic| (
  have h1 := Seg.app $h
  clear $h
  obtain ⟨M1, M2, hE, $hP, $h⟩ := h1
  subst hE
  repeat first
    | (seg_prefix $h h1
       clear $h
       obtain ⟨M3, hE, $h⟩ := h1
       subst hE)
    | (have h1 := Seg.app $h
       clear $h
       obtain ⟨M4, M5, hE, hN, $h⟩ := h1
       subst hE
       first
         | (have hE := Seg.stack hN (fun x hx => (by assumption : ∀ a ∈ _, a.live = false ∧ a.kind = .Stack) x hx |>.2)
            subst hE
            clear hN)
         | (try rw [← hN.1]
            replace hN := Seg.noStack hN (by first | assumption | exact NoStack.of_dead (by assumption))))
  first
    | (have hE := Seg.nil $h; subst hE; clear $h)
    | (replace $h := Seg.noStack $h (by first | assumption | exact NoStack.of_dead (by assumption)))))

open Lean Elab Tactic Meta in
/-- `name_set2 k hN own`: after a drop of the box `k`, the caller's part `N.set k _` becomes a new variable; `hN : N.length = pre.length` follows it. -/
elab "name_set2 " k:ident ppSpace hN:ident ppSpace o:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let kv ← getFVarId k
  let some s := tgt.find? (fun e => e.isAppOfArity ``List.set 4 && (e.getArg! 2) == .fvar kv) | throwError "name_set2: no such set"
  let h ← lenProof hN (s.getArg! 1)
  let T ← instantiateMVars (← inferType h)
  let pf := mkAppN (mkConst ``set_length) #[s.getArg! 1, (T.getArg! 2).getArg! 1, s.getArg! 2, s.getArg! 3, h]
  let d := (← getLCtx).findFromUserName? hN.getId
  let g ← getMainGoal
  let (_, g) ← (← g.assert hN.getId (← inferType pf) pf).intro1P
  let g ← if let some d := d then g.tryClear d.fvarId else pure g
  replaceMainGoal [g]
  let S ← Term.exprToSyntax s
  evalTactic (← `(tactic| generalize $S = N' at $hN:ident $o:ident ⊢))

/-- `(R, _) ∈ es` for a list `es` of owned values, by the name `R`. -/
macro "own_has" : tactic => `(tactic| (repeat first | (with_reducible exact List.mem_cons_self) | (with_reducible refine List.mem_cons_of_mem _ ?_)))

end MiniRust

namespace MiniRust
open Lean Elab Tactic Meta in
/-- `stages A B … e`: the goal is the statement that the stage `A` starts from; `B` continues `A`, …, and `e` proves the last stage's statement. -/
elab "stages " ss:ident* " end " e:ident : tactic => withMainContext do
  let e ← realizeGlobalConstNoOverloadWithInfo e
  let mut p := mkConst e
  for a in ss.reverse do
    let a ← realizeGlobalConstNoOverloadWithInfo a
    let f ← mkAppM ``Subtype.property #[mkConst a]
    p := mkApp f p
  (← getMainGoal).assign p
  replaceMainGoal []

open MiniRust.Entry (RepV) in
theorem Own.cong {c : List Nat} {pre X X' : List Allocation} {es es' : List (RepV × Bytes)} (h : Own c pre X es) (hx : X = X') (he : es = es') : Own c pre X' es' := by subst hx he; exact h

end MiniRust
