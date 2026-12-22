import Problems.HS0070.Problem
import Problems.HS0070.rust.Impl
import VGRustAdapterEntry.RcUse
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Library.BundlesRcDrop
import MiniRustLean.Library.DropRc
import MiniRustLean.Proof.LayoutRc
import MiniRustLean.Library.BundlesRcWeak
import MiniRustLean.Library.BundlesRc
import MiniRustLean.Library.RcRef
import MiniRustLean.Library.RcClone
import MiniRustLean.Library.RcDowngrade
import MiniRustLean.Library.RcOption
import MiniRustLean.Library.RcMemDrop
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Proof.DropGlue
import MiniRustLean.Frontend.Elab

/-! A test of the VerificationGym entry lemma and of the `Rc` library summaries, not part of VerificationGym: HS-0070's
`Impl.Correct` for `rust/delete.rs` (node `a` of a doubly linked list of `Rc<RefCell<Node2>>` with `Weak` back links is
taken out), from a summary of its entry function. The program, its function names and its type table are copies of
VerificationGym's committed `Problems/HS0070/rust/{program.json,program.names,types.json}`. Check it from the Rust
adapter's folder of a VerificationGym checkout next to this repository:
`MEM=18G SECS=8000 scripts/capped.sh lake env lean <this repository>/vg-tests/HS0070/Proof.lean` (68 min; the cap of
10G does not suffice).

* `delete_step`, `delete_some`, `delete_none`: `delete` executed once per case (the node to delete is further on; it is
  the next one, with or without a successor), over the library's summaries (`Lib`) and the drops of the problem's types.
* `drop_clone`, `drop_back`, `drop_mid`, `drop_last`: what those drops do, from the general drop of an `Rc` (`rcGlue`).
* `delete_list`: `delete` on a whole list (`Dll`), by induction on the position.
* `delete_entry`: the same as the entry lemma takes it; `env`: the translation has the bodies, checked by the kernel;
  `correct`: the specification half.
* Local tactics: `minirust_prune` (clears what a long execution no longer needs), `hs_walk` (a lookup whose index is in
  another order than the list of allocations), `minirust_split` (the rest of an execution as an auxiliary theorem, so
  that its term is instantiated and checked apart; the end of `delete_some` needs more than 18 GB without it). -/

namespace MiniRust.VGTest.HS0070
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Delete from "program.json" fn 3
  leaving 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17

/-- The bytes of a link, kept folded while the code around it runs. -/
def lnk (p : Option (Nat × Int)) : Bytes := optPtrBytes p

@[minirust_simps, minirust_length] theorem lnk_length (p : Option (Nat × Int)) : (lnk p).length = 8 := by simp [lnk, optPtrBytes_length]

/-- The bytes of a node: the counts, the borrow flag, `val`, `prev`, `next`. -/
abbrev nodeB (s w : Nat) (f v : Int) (pv nx : Option (Nat × Int)) : Bytes :=
  (u64Bytes s).toList ++ ((u64Bytes w).toList ++ (i64Bytes f ++ (i64Bytes v ++ (lnk pv ++ lnk nx))))

/-- A node's allocation. -/
abbrev node (s w : Nat) (f v : Int) (pv nx : Option (Nat × Int)) (a : Int) (live : Bool := true) : Allocation :=
  ⟨(nodeB s w f v pv nx).toArray, a, 8, .Heap, live, ()⟩

/-- What `delete` calls: the library's functions, at the type `Node2` (fields `pt`). -/
structure Lib (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (ns : Delete.Names) (pt : List (Nat × Ty))
    (nD : RcDeref.Names) (nC : OptRcClone.Names) (nB : RefCellBorrow.Names) (nE : RefDeref.Names) (nR : RefDrop.Names)
    (nM : RefCellBorrowMut.Names) (nF : RefMutDeref.Names) (nS : RefMutDrop.Names) (nA : OptRcAsRef.Names) (nU : OptRcUnwrapRef.Names)
    (nG : RcDowngrade.Names) : Prop where
  bD : RcDeref.Body prog nD pt 24 32 48
  pD : RcDeref.Ptrs fp nD
  eD : nD.Rc_deref = ns.Rc_deref
  bC : OptRcClone.Body prog nC pt 24 32 48
  pC : OptRcClone.Ptrs fp nC
  eC : nC.Option_clone = ns.Option_clone
  bB : RefCellBorrow.Body prog nB pt 24 32
  pB : RefCellBorrow.Ptrs fp nB
  eB : nB.RefCell_borrow = ns.RefCell_borrow
  bE : RefDeref.Body prog nE pt 24
  pE : RefDeref.Ptrs fp nE
  eE : nE.Ref_deref = ns.Ref_deref
  bR : RefDrop.Body prog nR
  pR : RefDrop.Ptrs fp nR
  eR : nR.ptr_drop_in_place = ns.ptr_drop_in_place
  bM : RefCellBorrowMut.Body prog nM pt 24 32
  pM : RefCellBorrowMut.Ptrs fp nM
  eM : nM.RefCell_borrow_mut = ns.RefCell_borrow_mut
  bF : RefMutDeref.Body prog nF pt 24
  pF : RefMutDeref.Ptrs fp nF
  eF : nF.RefMut_deref_mut = ns.RefMut_deref_mut
  bS : RefMutDrop.Body prog nS
  pS : RefMutDrop.Ptrs fp nS
  eS : nS.ptr_drop_in_place = ns.ptr_drop_in_place_15
  bA : OptRcAsRef.Body prog nA
  pA : OptRcAsRef.Ptrs fp nA
  eA : nA.Option_as_ref = ns.Option_as_ref
  bU : OptRcUnwrapRef.Body prog nU
  pU : OptRcUnwrapRef.Ptrs fp nU
  eU : nU.Option_unwrap = ns.Option_unwrap
  bG : RcDowngrade.Body prog nG pt 24 32 48
  pG : RcDowngrade.Ptrs fp nG
  eG : nG.Rc_downgrade = ns.Rc_downgrade

/-- **`delete(&x, a)`**, `x` a cell that holds the pointer to the node `(kx, ax)`, turns the memory `pre` into `post`. -/
def DeletesTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Delete.Names)
    (kx : Nat) (ax : Int) (a : Int) (pre post : List Allocation) : Prop :=
  post.length = pre.length ∧ ∀ (L : List Allocation) (kc : Nat) (ac : Int) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      (pre ++ L).length = k → RetSlot (pre ++ L) r raddr 0 1 → (post ++ L)[r]? = (pre ++ L)[r]? →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      (pre ++ L)[kc]? = some ⟨(ptrBytes kx ax).toArray, ac, 8, .Stack, true, ()⟩ → LocalAddr ac 8 8 →
      Reaches o (CallExit prog gp fp vp (post ++ L) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kc ac).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨(i64Bytes a).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (Delete.translation_delete ns) 71 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (simp only [nodeB, List.append_assoc, List.nil_append, List.cons_append]; first | assumption | (apply getElem?_append_of_some; assumption)))

theorem opt_some (k : Nat) (a : Int) : optPtrBytes (some (k, a)) = ptrBytes k a := rfl

/-- Lengths and offsets in the instances of the library's summaries. -/
macro "node_simp" "at" h:Lean.Parser.Tactic.locationHyp : tactic => `(tactic| simp only [List.length_append, Array.length_toList, u64Bytes_size,
  i64Bytes_length, lnk_length, List.length_nil, Nat.reduceAdd, Nat.reduceMod, Nat.cast_ofNat, Int.natCast_zero, Int.add_zero, Nat.zero_add, Nat.add_zero, List.append_assoc,
  List.nil_append, List.append_nil, Int.add_assoc, Int.reduceAdd, Option.map_some, opt_some, ptrBytes_length] at $h)

/-- What a call of the drop glue `f` (start block `st`) on the pointer `(kz, az)` does, in summary form. -/
abbrev GlueRun (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (st : Nat)
    (kz : Nat) (az : Int) (pre post : List Allocation) : Prop :=
  ∀ (k : Nat) (x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (bb : BbName) (ub : Option BbName) (c : Nat) (out : String), pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
    Reaches o (CallExitZ prog gp fp vp post cf callers bb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kz az).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 f st k x0 x1 bb ub :: cf :: callers) out c)

theorem _root_.MiniRust.DropsTo.run {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {n : FnName} {kz : Nat} {az : Int}
    {pre post : List Allocation} (h : DropsTo o prog gp fp vp n kz az pre post) {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat}
    (hf : FnIn prog n (glueFn ls bl st)) : GlueRun o prog gp fp vp (glueFn ls bl st) st kz az pre post := by
  obtain ⟨-, -, f, ls', bl', st', rfl, hf', H⟩ := h
  have e := Option.some.inj (hf.symm.trans hf')
  obtain rfl : st = st' := by have := congrArg Function.start e; simpa [glueFn] using this
  rw [← e] at H
  intro k x0 x1 acc cf callers bb ub c out hk h0 h1
  simpa using H [] k x0 x1 acc cf callers bb ub c out (by simpa using hk) h0 h1

macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine getElem?_append_of_some ?_
      repeat (apply getElem?_set_of_ne_some (by omega))
      rw [List.getElem?_set_self (by first | omega | (simp only [List.length_set]; omega))]
      (try rfl)
      done))

macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine getElem?_append_of_some ?_
      repeat (apply getElem?_set_of_ne_some (by omega))
      assumption))

open Lean Elab Tactic Meta in
/-- Clear what a long execution no longer needs: the hypotheses an earlier one already states, the freshness facts of
the allocations made so far (`noOverlap`), and the facts about the addresses of allocations that are dead or that only
a callee's frame had (integer variables the goal mentions as a dead allocation's address, or not at all). -/
elab "minirust_prune" : tactic => liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  let dead ← IO.mkRef (∅ : FVarIdSet)
  let live ← IO.mkRef (∅ : FVarIdSet)
  Meta.forEachExpr' t fun e => do
    if e.isAppOfArity ``MiniRust.Allocation.mk 8 then
      let a := e.getAppArgs
      if a[3]!.isFVar then
        if a[6]!.isConstOf ``Bool.false then dead.modify (·.insert a[3]!.fvarId!) else live.modify (·.insert a[3]!.fvarId!)
    return true
  let dead ← dead.get
  let live ← live.get
  let used := (collectFVars {} t).fvarSet
  let mut gone : FVarIdSet := ∅
  for d in ← getLCtx do
    if (← whnfR d.type).isConstOf ``Int && !live.contains d.fvarId && (dead.contains d.fvarId || !used.contains d.fvarId) then
      gone := gone.insert d.fvarId
  let mut seen : Std.HashSet Expr := {}
  let mut drop := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if gone.contains d.fvarId then drop := drop.push d.fvarId; continue
    if !(← isProp ty) then continue
    let fs := (collectFVars {} ty).fvarIds
    if (!ty.isForall && seen.contains ty) || (ty.find? fun e => e.isConst && e.constName!.getString! == "noOverlap").isSome || (!fs.isEmpty && fs.all gone.contains) then
      drop := drop.push d.fvarId
    else seen := seen.insert ty
  return [← g.tryClearMany drop]

/-- A node borrowed and released around a change of another node. -/
theorem set_back {m : List Allocation} {i j : Nat} {X X' N : Allocation} (hX : m[i]? = some X) (h : i ≠ j) :
    ((m.set i X').set j N).set i X = m.set j N := by
  apply List.ext_getElem?; intro k
  simp only [List.getElem?_set, List.length_set]
  have hl := List.lt_length_of_getElem?_some hX
  by_cases h1 : i = k
  · subst h1; simp [hl, Ne.symm h, (List.getElem?_eq_some_iff.mp hX).2]
  · simp [h1]

theorem set_back0 {m : List Allocation} {i : Nat} {X X' : Allocation} (hX : m[i]? = some X) : (m.set i X').set i X = m := by
  rw [List.set_set]
  apply List.ext_getElem?; intro k
  have hl := List.lt_length_of_getElem?_some hX
  by_cases h1 : i = k
  · subst h1; rw [List.getElem?_set_self hl, hX]
  · rw [List.getElem?_set_ne h1]

theorem getElem?_cons_of_eq_zero {α : Type} {a : α} {l : List α} {i : Nat} (h : i = 0) : (a :: l)[i]? = some a := by
  subst h; rfl

theorem getElem?_cons_of_pos {α : Type} {a : α} {l : List α} {i : Nat} (h : 0 < i) : (a :: l)[i]? = l[i - 1]? := by
  cases i with
  | zero => omega
  | succ n => simp

/-- A lookup in the machine's allocations, whatever the shape of its index: walk the list, one cons or append at a
time, each step decided by `omega` over the lengths. -/
syntax "hs_walk" : tactic
macro_rules
  | `(tactic| hs_walk) => `(tactic| first
      | rw [getElem?_cons_of_eq_zero (by omega)]
      | (rw [getElem?_cons_of_pos (by omega)]; hs_walk)
      | (rw [List.getElem?_append_right (by (try simp only [List.length_set]); omega)]; (try simp only [List.length_set]); hs_walk))

-- A caller's allocation (or return slot) whose index the stepper wrote in another order than the list's: `hs_walk`.
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| ((try simp only [RetSlot]); hs_walk; (try rfl); done))

/-- A value written into a node's `next` link (its 8 bytes, at the link's offset in the `RefCell`'s value). -/
theorem set_next (a f v : Int) (p n : Option (Nat × Int)) (b0 b1 b2 b3 b4 b5 b6 b7 : AbstractByte BasicProvenance) :
    ((((((((i64Bytes f ++ (i64Bytes v ++ (lnk p ++ lnk n))).set (Int.toNat (a + 24 + 16 - a) - 8 - 8) b0).set (Int.toNat (a + 24 + 16 - a) + 1 - 8 - 8) b1).set (Int.toNat (a + 24 + 16 - a) + 2 - 8 - 8) b2).set (Int.toNat (a + 24 + 16 - a) + 3 - 8 - 8) b3).set (Int.toNat (a + 24 + 16 - a) + 4 - 8 - 8) b4).set (Int.toNat (a + 24 + 16 - a) + 5 - 8 - 8) b5).set (Int.toNat (a + 24 + 16 - a) + 6 - 8 - 8) b6).set (Int.toNat (a + 24 + 16 - a) + 7 - 8 - 8) b7 =
    i64Bytes f ++ (i64Bytes v ++ (lnk p ++ [b0, b1, b2, b3, b4, b5, b6, b7])) := by
  have e : Int.toNat (a + 24 + 16 - a) = 40 := by omega
  rw [e]
  have l1 := i64Bytes_length f; have l2 := i64Bytes_length v; have l3 := lnk_length p
  simp only [List.set_append, l1, l2, l3, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_false]
  cases n with
  | none => rfl
  | some kn => obtain ⟨k, b⟩ := kn; rfl

/-- A value written into a node's `prev` link. -/
theorem set_prev (a f v : Int) (p n : Option (Nat × Int)) (b0 b1 b2 b3 b4 b5 b6 b7 : AbstractByte BasicProvenance) :
    ((((((((i64Bytes f ++ (i64Bytes v ++ (lnk p ++ lnk n))).set (Int.toNat (a + 24 + 8 - a) - 8 - 8) b0).set (Int.toNat (a + 24 + 8 - a) + 1 - 8 - 8) b1).set (Int.toNat (a + 24 + 8 - a) + 2 - 8 - 8) b2).set (Int.toNat (a + 24 + 8 - a) + 3 - 8 - 8) b3).set (Int.toNat (a + 24 + 8 - a) + 4 - 8 - 8) b4).set (Int.toNat (a + 24 + 8 - a) + 5 - 8 - 8) b5).set (Int.toNat (a + 24 + 8 - a) + 6 - 8 - 8) b6).set (Int.toNat (a + 24 + 8 - a) + 7 - 8 - 8) b7 =
    i64Bytes f ++ (i64Bytes v ++ ([b0, b1, b2, b3, b4, b5, b6, b7] ++ lnk n)) := by
  have e : Int.toNat (a + 24 + 8 - a) = 32 := by omega
  rw [e]
  have l1 := i64Bytes_length f; have l2 := i64Bytes_length v; have l3 := lnk_length p
  simp only [List.set_append, l1, l2, l3, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_false]
  cases p with
  | none => rfl
  | some kn => obtain ⟨k, b⟩ := kn; rfl

-- A node whose link was just written, as a summary's side condition states it.
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine getElem?_append_of_some ?_
      repeat (apply getElem?_set_of_ne_some (by omega))
      rw [List.getElem?_set_self (by first | omega | (simp only [List.length_set]; omega))]
      simp only [set_next, set_prev]
      (try rfl)
      done))

open Lean Elab Tactic Meta in
/-- `minirust_split => tacs`: prove the main goal by `tacs` as an auxiliary theorem over the local context, so that its
proof term is instantiated and checked by the kernel apart from the rest of the proof (the memory of a long symbolic
execution peaks when its whole term is instantiated at the end); the metavariables of `tacs` are dropped afterwards. -/
elab "minirust_split" " => " tacs:tacticSeq : tactic => do
  let g ← getMainGoal
  let mctx ← getMCtx
  let saved ← getGoals
  let c ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasExprMVar then throwError "minirust_split: the goal has metavariables"
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    setGoals [m.mvarId!]
    evalTactic tacs
    let left ← getUnsolvedGoals
    unless left.isEmpty do throwError "minirust_split: {left.length} goals left"
    let pf ← instantiateMVars m
    mkAuxTheorem ty pf
  setMCtx mctx
  setGoals saved
  g.assign c
  replaceMainGoal []
/-! ## The three drops of `delete` -/

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {nR nO nW : FnName}

/-- `Node2`'s links: `prev`, a `Weak`, then `next`. -/
abbrev links : List (Nat × Bool) := [(8, true), (16, false)]

theorem nodeB_length (s w : Nat) (f v : Int) (pv nx : Option (Nat × Int)) : (nodeB s w f v pv nx).length = 48 := by
  simp [u64Bytes_size, i64Bytes_length, lnk_length]

theorem node_at32 (s w : Nat) (f v : Int) (pv nx : Option (Nat × Int)) (a : Int) :
    node s w f v pv nx a = ⟨(((u64Bytes s).toList ++ ((u64Bytes w).toList ++ (i64Bytes f ++ i64Bytes v))) ++ optPtrBytes pv ++ lnk nx).toArray, a, 8, .Heap, true, ()⟩ := by
  simp only [node, nodeB, List.append_assoc]; rfl

theorem node_at40 (s w : Nat) (f v : Int) (pv nx : Option (Nat × Int)) (a : Int) :
    node s w f v pv nx a = ⟨(((u64Bytes s).toList ++ ((u64Bytes w).toList ++ (i64Bytes f ++ (i64Bytes v ++ lnk pv)))) ++ optPtrBytes nx ++ []).toArray, a, 8, .Heap, true, ()⟩ := by
  simp only [node, nodeB, List.append_assoc, List.append_nil]; rfl

/-- **The clone dropped**: its node keeps other handles. -/
theorem drop_clone (G : RcGlue o prog gp fp vp links 48 nR nO nW) {kz kn : Nat} {az an : Int} {s w : Nat} {v : Int}
    {pv nx : Option (Nat × Int)} {m : List Allocation} (hz : LocalAddr az 8 8)
    (hZ : m[kz]? = some ⟨(ptrBytes kn an).toArray, az, 8, .Stack, true, ()⟩)
    (hN : m[kn]? = some (node (s + 1) w 0 v pv nx an)) (bN : BoxAddr an 48) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp nO kz az m (m.set kn (node s w 0 v pv nx an)) := by
  have hne : kn ≠ kz := fun h => by rw [← h, hN] at hZ; simp at hZ
  have bz : BoxAddr az ((0 : Nat) + 8 + 0) := by obtain ⟨h1, h2, h3⟩ := hz; exact ⟨h1, h2, by omega⟩
  have := G.optSome kz kn az an .Stack [] [] m _ (by simpa using hZ) rfl bz bN
    (G.shared kz kn az an .Stack .Stack .Heap [] [] [] [] ((u64Bytes w).toList ++ (i64Bytes 0 ++ (i64Bytes v ++ (lnk pv ++ lnk nx)))) s m
      (by simpa using hZ) rfl bz hN (by simp [u64Bytes_size, i64Bytes_length, lnk_length]) bN hs hs'
      (by rw [List.getElem?_set_ne hne]; simpa using hZ) rfl rfl)
  simpa using this

/-- **The old back link of the successor dropped.** -/
theorem drop_back (G : RcGlue o prog gp fp vp links 48 nR nO nW) {kn kd : Nat} {an ad : Int} {sn wn s w : Nat} {f vn vd : Int}
    {qx pv nx : Option (Nat × Int)} {m : List Allocation} (hnd : kn ≠ kd)
    (hN : m[kn]? = some (node sn wn f vn (some (kd, ad)) qx an)) (bN : BoxAddr an 48)
    (hD : m[kd]? = some (node s (w + 1) 0 vd pv nx ad)) (bD : BoxAddr ad 48) (hw0 : w ≠ 0) (hs : s < 18446744073709551616)
    (hw : w + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp nW kn (an + 24 + 8) m (m.set kd (node s w 0 vd pv nx ad)) := by
  have hl : ((u64Bytes sn).toList ++ ((u64Bytes wn).toList ++ (i64Bytes f ++ i64Bytes vn))).length = 32 := by
    simp [u64Bytes_size, i64Bytes_length]
  have := G.weakSome (by simp) kn kd an ad .Heap ((u64Bytes sn).toList ++ ((u64Bytes wn).toList ++ (i64Bytes f ++ i64Bytes vn))) (lnk qx)
    (i64Bytes 0 ++ (i64Bytes vd ++ (lnk pv ++ lnk nx))) s w m
    (hN.trans (congrArg some (node_at32 ..))) (by rw [hl]) (by rw [hl, lnk_length]; exact bN) hnd hD
    (by simp [i64Bytes_length, lnk_length]) bD (fun h => absurd h hw0) hs hw
  rw [hl, decide_eq_true hw0] at this
  rw [show an + 24 + 8 = an + ((32 : Nat) : Int) by omega]
  exact this

/-- **The old successor dropped, the last node**: deallocated. -/
theorem drop_last (G : RcGlue o prog gp fp vp links 48 nR nO nW) {kx kd : Nat} {ax ad : Int} {sx wx : Nat} {vx vd : Int}
    {px : Option (Nat × Int)} {m : List Allocation} (hxd : kx ≠ kd)
    (hX : m[kx]? = some (node sx (wx + 1) (-1) vx px (some (kd, ad)) ax)) (bX : BoxAddr ax 48)
    (hD : m[kd]? = some (node 1 1 0 vd (some (kx, ax)) none ad)) (bD : BoxAddr ad 48) (hwx0 : wx ≠ 0)
    (hsx : sx < 18446744073709551616) (hwx : wx + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp nO kx (ax + 24 + 16) m
      ((m.set kd (node 0 0 0 vd (some (kx, ax)) none ad false)).set kx (node sx wx (-1) vx px (some (kd, ad)) ax)) := by
  have hlx := List.lt_length_of_getElem?_some hX
  have hld := List.lt_length_of_getElem?_some hD
  have hl : ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1)).toList ++ (i64Bytes (-1) ++ (i64Bytes vx ++ lnk px)))).length = 40 := by
    simp [u64Bytes_size, i64Bytes_length, lnk_length]
  have hd : ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ i64Bytes vd))).length = 32 := by
    simp [u64Bytes_size, i64Bytes_length]
  have hd2 : ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))).length = 40 := by
    simp [u64Bytes_size, i64Bytes_length, lnk_length]
  have h1 := G.weakSome (by simp) kd kx ad ax .Heap ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ i64Bytes vd))) (lnk none)
    (i64Bytes (-1) ++ (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad))))) sx wx (m.set kd (node 0 1 0 vd (some (kx, ax)) none ad))
    ((List.getElem?_set_self hld).trans (congrArg some (node_at32 ..))) (by rw [hd]) (by rw [hd, lnk_length]; exact bD) (Ne.symm hxd)
    ((List.getElem?_set_ne (Ne.symm hxd)).trans hX) (by simp [i64Bytes_length, lnk_length]) bX (fun h => absurd h hwx0) hsx hwx
  have h2 := G.optNone kd ad .Heap ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))) []
    ((m.set kd (node 0 1 0 vd (some (kx, ax)) none ad)).set kx (node sx wx (-1) vx px (some (kd, ad)) ax))
    (((List.getElem?_set_ne hxd).trans (List.getElem?_set_self hld)).trans (congrArg some (node_at40 ..))) (by rw [hd2]) (by rw [hd2]; exact bD)
  have := G.optSome kx kd ax ad .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1)).toList ++ (i64Bytes (-1) ++ (i64Bytes vx ++ lnk px)))) [] m _
    (hX.trans (congrArg some (node_at40 ..))) (by rw [hl]) (by rw [hl]; exact bX) bD
    (G.last kx kd ax ad .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1)).toList ++ (i64Bytes (-1) ++ (i64Bytes vx ++ lnk px)))) []
      (i64Bytes 0 ++ (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk none))) (i64Bytes 0 ++ (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk none))) 0 0 m
      ((m.set kd (node 0 1 0 vd (some (kx, ax)) none ad)).set kx (node sx wx (-1) vx px (some (kd, ad)) ax))
      (hX.trans (congrArg some (node_at40 ..))) (by rw [hl]) (by rw [hl]; exact bX) hxd hD
      (by simp [i64Bytes_length, lnk_length]) bD
      ⟨⟨_, _, _, nodeB_length 0 1 0 vd (some (kx, ax)) none, List.getElem?_set_self hld⟩, _, by rw [hd, decide_eq_true hwx0] at h1; exact h1,
        ⟨_, _, _, nodeB_length 0 1 0 vd (some (kx, ax)) none, by rw [List.getElem?_set_ne hxd, List.getElem?_set_self hld]⟩, _, by rw [hd2] at h2; exact h2, rfl⟩
      ((List.getElem?_set_ne hxd).trans (List.getElem?_set_self hld)) (by simp [i64Bytes_length, lnk_length]) (by omega))
  rw [hl] at this
  rw [List.set_comm _ _ hxd, List.set_set] at this
  rw [show ax + 24 + 16 = ax + ((40 : Nat) : Int) by omega]
  exact this

/-- **The old successor dropped, with a successor `n`**: `n` is kept by the new link. -/
theorem drop_mid (G : RcGlue o prog gp fp vp links 48 nR nO nW) {kx kd kn : Nat} {ax ad an : Int} {sx wx sn wn : Nat} {vx vd vn : Int}
    {px pn qx : Option (Nat × Int)} {m : List Allocation} (hxd : kx ≠ kd) (hxn : kx ≠ kn) (hdn : kd ≠ kn)
    (hX : m[kx]? = some (node sx (wx + 1) (-1) vx px (some (kd, ad)) ax)) (bX : BoxAddr ax 48)
    (hD : m[kd]? = some (node 1 1 0 vd (some (kx, ax)) (some (kn, an)) ad)) (bD : BoxAddr ad 48)
    (hN : m[kn]? = some (node (sn + 1) wn 0 vn pn qx an)) (bN : BoxAddr an 48) (hwx0 : wx ≠ 0)
    (hsx : sx < 18446744073709551616) (hwx : wx + 1 < 18446744073709551616) (hsn : 1 ≤ sn) (hsn' : sn + 1 < 18446744073709551616) :
    DropsTo o prog gp fp vp nO kx (ax + 24 + 16) m
      (((m.set kd (node 0 0 0 vd (some (kx, ax)) (some (kn, an)) ad false)).set kx (node sx wx (-1) vx px (some (kd, ad)) ax)).set kn
        (node sn wn 0 vn pn qx an)) := by
  have hlx := List.lt_length_of_getElem?_some hX
  have hld := List.lt_length_of_getElem?_some hD
  have hl : ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1)).toList ++ (i64Bytes (-1) ++ (i64Bytes vx ++ lnk px)))).length = 40 := by
    simp [u64Bytes_size, i64Bytes_length, lnk_length]
  have hd : ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ i64Bytes vd))).length = 32 := by
    simp [u64Bytes_size, i64Bytes_length]
  have hd2 : ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))).length = 40 := by
    simp [u64Bytes_size, i64Bytes_length, lnk_length]
  have h1 := G.weakSome (by simp) kd kx ad ax .Heap ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ i64Bytes vd))) (lnk (some (kn, an)))
    (i64Bytes (-1) ++ (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad))))) sx wx (m.set kd (node 0 1 0 vd (some (kx, ax)) (some (kn, an)) ad))
    ((List.getElem?_set_self hld).trans (congrArg some (node_at32 ..))) (by rw [hd]) (by rw [hd, lnk_length]; exact bD) (Ne.symm hxd)
    ((List.getElem?_set_ne (Ne.symm hxd)).trans hX) (by simp [i64Bytes_length, lnk_length]) bX (fun h => absurd h hwx0) hsx hwx
  let m1 := (m.set kd (node 0 1 0 vd (some (kx, ax)) (some (kn, an)) ad)).set kx (node sx wx (-1) vx px (some (kd, ad)) ax)
  have hD1 : m1[kd]? = some (node 0 1 0 vd (some (kx, ax)) (some (kn, an)) ad) := by
    simp only [m1]; rw [List.getElem?_set_ne hxd, List.getElem?_set_self hld]
  have hN1 : m1[kn]? = some (node (sn + 1) wn 0 vn pn qx an) := by
    simp only [m1]; rw [List.getElem?_set_ne hxn, List.getElem?_set_ne hdn, hN]
  have hD2 : (m1.set kn (node sn wn 0 vn pn qx an))[kd]? = some (node 0 1 0 vd (some (kx, ax)) (some (kn, an)) ad) := by
    rw [List.getElem?_set_ne (Ne.symm hdn), hD1]
  have e3 : ∀ m : List Allocation, m[kd]? = some (node 0 1 0 vd (some (kx, ax)) (some (kn, an)) ad) →
      m[kd]? = some ⟨(((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))) ++ ptrBytes kn an ++ []).toArray, ad, 8, .Heap, true, ()⟩ := by
    intro m h; exact h.trans (congrArg some (node_at40 ..))
  have h2 := G.optSome kd kn ad an .Heap ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))) []
    m1 _ (e3 _ hD1) (by rw [hd2]) (by rw [hd2]; exact bD) bN
    (G.shared kd kn ad an .Heap .Heap .Heap _ [] ((u64Bytes 0).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))) []
      ((u64Bytes wn).toList ++ (i64Bytes 0 ++ (i64Bytes vn ++ (lnk pn ++ lnk qx)))) sn m1 (e3 _ hD1) (by rw [hd2]) (by rw [hd2]; exact bD) hN1
      (by simp [u64Bytes_size, i64Bytes_length, lnk_length]) bN hsn hsn' (e3 _ hD2) rfl rfl)
  have := G.optSome kx kd ax ad .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1)).toList ++ (i64Bytes (-1) ++ (i64Bytes vx ++ lnk px)))) [] m _
    (hX.trans (congrArg some (node_at40 ..))) (by rw [hl]) (by rw [hl]; exact bX) bD
    (G.last kx kd ax ad .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1)).toList ++ (i64Bytes (-1) ++ (i64Bytes vx ++ lnk px)))) []
      (i64Bytes 0 ++ (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk (some (kn, an))))) (i64Bytes 0 ++ (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk (some (kn, an))))) 0 0 m
      (m1.set kn (node sn wn 0 vn pn qx an))
      (hX.trans (congrArg some (node_at40 ..))) (by rw [hl]) (by rw [hl]; exact bX) hxd hD
      (by simp [i64Bytes_length, lnk_length]) bD
      ⟨⟨_, _, _, nodeB_length 0 1 0 vd (some (kx, ax)) (some (kn, an)), List.getElem?_set_self hld⟩, m1, by rw [hd, decide_eq_true hwx0] at h1; exact h1,
        ⟨_, _, _, nodeB_length 0 1 0 vd (some (kx, ax)) (some (kn, an)), hD1⟩, _, by rw [hd2] at h2; exact h2, rfl⟩
      hD2 (by simp [i64Bytes_length, lnk_length]) (by omega))
  rw [hl] at this
  simp only [m1] at this
  rw [List.set_comm _ _ (Ne.symm hdn), List.set_comm _ _ hxd, List.set_set] at this
  rw [show ax + 24 + 16 = ax + ((40 : Nat) : Int) by omega]
  exact this
end

/-! ## The list, node by node -/

/-- **A list of `Node2`s in memory**: node `i` holds `xs[i]`, links to nodes `i - 1` and `i + 1`, and counts the link to it,
the handles `ext`, and its successor's back link. -/
structure Dll (A : List Allocation) (ns : List (Nat × Int)) (xs : List Int) (ext : List Nat) : Prop where
  len : ns.length = xs.length
  nd : (ns.map (·.1)).Nodup
  at_ : ∀ i n, ns[i]? = some n → A[n.1]? = some (node ((if i = 0 then 0 else 1) + ext.count n.1) (if i + 1 < ns.length then 2 else 1) 0 (xs.getD i 0)
    (if i = 0 then none else ns[i - 1]?) ns[i + 1]? n.2) ∧ BoxAddr n.2 48

/-- The memory after node `i + 1` is taken out of the list and deallocated. -/
def delPost (A : List Allocation) (ns : List (Nat × Int)) (xs : List Int) (ext : List Nat) (i : Nat) (x d : Nat × Int) : List Allocation :=
  let A' := (A.set d.1 (node 0 0 0 (xs.getD (i + 1) 0) (some x) ns[i + 2]? d.2 false)).set x.1
    (node ((if i = 0 then 0 else 1) + ext.count x.1) (if i + 2 < ns.length then 2 else 1) 0 (xs.getD i 0) (if i = 0 then none else ns[i - 1]?) ns[i + 2]? x.2)
  match ns[i + 2]? with
  | none => A'
  | some n => A'.set n.1 (node (1 + ext.count n.1) (if i + 3 < ns.length then 2 else 1) 0 (xs.getD (i + 2) 0) (some x) ns[i + 3]? n.2)

theorem Dll.inj {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) {i j : Nat} {m n : Nat × Int}
    (hi : ns[i]? = some m) (hj : ns[j]? = some n) (e : m.1 = n.1) : i = j := by
  have h1 : (ns.map (·.1))[i]? = some m.1 := by simp [hi]
  have h2 : (ns.map (·.1))[j]? = some m.1 := by simp [hj, e]
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  exact (List.getElem_inj h.nd).mp (e1.trans e2.symm)

theorem Dll.lt {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) {i : Nat} {m : Nat × Int}
    (hi : ns[i]? = some m) : m.1 < A.length := List.lt_length_of_getElem?_some (h.at_ i m hi).1

theorem delPost_other {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} {i : Nat} {x d : Nat × Int} {k : Nat}
    (hx : x.1 ≠ k) (hd : d.1 ≠ k) (hn : ∀ n ∈ ns[i + 2]?, n.1 ≠ k) : (delPost A ns xs ext i x d)[k]? = A[k]? := by
  unfold delPost
  cases h : ns[i + 2]? with
  | none => simp [hx, hd]
  | some n => simp [hx, hd, hn n (by simp [h])]

@[simp] theorem delPost_length (A : List Allocation) (ns : List (Nat × Int)) (xs : List Int) (ext : List Nat) (i : Nat) (x d : Nat × Int) :
    (delPost A ns xs ext i x d).length = A.length := by
  unfold delPost; cases ns[i + 2]? <;> simp

/-- **The list without node `i + 1`.** -/
theorem Dll.del {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) {i : Nat} {x d : Nat × Int}
    (hx : ns[i]? = some x) (hd : ns[i + 1]? = some d) : Dll (delPost A ns xs ext i x d) (ns.eraseIdx (i + 1)) (xs.eraseIdx (i + 1)) ext := by
  have hil := (List.getElem?_eq_some_iff.mp hd).1
  have hxd : x.1 ≠ d.1 := fun e => by have := h.inj hx hd e; omega
  refine ⟨by rw [List.length_eraseIdx, List.length_eraseIdx, h.len], h.nd.sublist ((List.eraseIdx_sublist _ _).map _), ?_⟩
  intro j n hn
  have hlx := h.lt hx
  have hld := h.lt hd
  have hlen : (ns.eraseIdx (i + 1)).length = ns.length - 1 := by rw [List.length_eraseIdx]; simp [hil]
  rw [hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx] at hn ⊢
  by_cases h1 : j < i + 1
  · rw [ite_eq_left h1] at hn
    obtain ⟨g1, g2⟩ := h.at_ j n hn
    refine ⟨?_, g2⟩
    by_cases h2 : j = i
    · subst h2
      obtain rfl : x = n := by simpa [hx] using hn
      unfold delPost
      cases h3 : ns[j + 2]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp h3
        simp [hlx, h3, show ¬ j + 2 < ns.length by omega, show ¬ j + 1 < ns.length - 1 by omega, show ¬ j + 1 < j + 1 by omega, List.getD_eq_getElem?_getD, show j - 1 < j + 1 by omega]
      | some m =>
        have h4 := (List.getElem?_eq_some_iff.mp h3).1
        have h5 : m.1 ≠ x.1 := fun e => by have := h.inj h3 hx e; omega
        simp [hlx, h3, h4, h5, show j + 1 < ns.length - 1 by omega, show ¬ j + 1 < j + 1 by omega, List.getD_eq_getElem?_getD, show j - 1 < j + 1 by omega]
    · rw [delPost_other (fun e => h2 (h.inj hn hx e.symm)) (fun e => by have := h.inj hn hd e.symm; omega)
        (fun m hm e => by have := h.inj hn hm e.symm; omega), g1]
      simp only [List.getD_eq_getElem?_getD, h1, ite_true, show j + 1 < ns.length by omega, show j + 1 < ns.length - 1 by omega, show j - 1 < i + 1 by omega, show j + 1 < i + 1 by omega]
  · rw [ite_eq_right h1] at hn
    obtain ⟨g1, g2⟩ := h.at_ (j + 1) n hn
    refine ⟨?_, g2⟩
    have h0 : j ≠ 0 := by omega
    by_cases h2 : j = i + 1
    · subst h2
      unfold delPost
      have hln := h.lt hn
      simp only [hn]
      rw [List.getElem?_set_self (by simpa using hln)]
      simp [List.getD_eq_getElem?_getD, hx, show i + 1 + 1 < ns.length - 1 ↔ i + 3 < ns.length by omega]
    · have h3 := (List.getElem?_eq_some_iff.mp hn).1
      rw [delPost_other (fun e => by have := h.inj hn hx e.symm; omega) (fun e => by have := h.inj hn hd e.symm; omega)
        (fun m hm e => by have := h.inj hn hm e.symm; omega), g1]
      simp only [List.getD_eq_getElem?_getD, h1, h0, ite_false, show j + 1 ≠ 0 by omega, show j + 1 + 1 < ns.length ↔ j + 1 < ns.length - 1 by omega,
        show ¬ j - 1 < i + 1 by omega, show ¬ j + 1 < i + 1 by omega, show j + 1 - 1 = j - 1 + 1 by omega]

/-- One more handle `n` counted. -/
theorem Dll.clone {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) {i : Nat} {n : Nat × Int}
    (hi : ns[i + 1]? = some n) :
    Dll (A.set n.1 (node (1 + ext.count n.1 + 1) (if i + 2 < ns.length then 2 else 1) 0 (xs.getD (i + 1) 0) ns[i]? ns[i + 2]? n.2)) ns xs (n.1 :: ext) := by
  refine ⟨h.len, h.nd, fun j m hj => ?_⟩
  obtain ⟨g1, g2⟩ := h.at_ j m hj
  refine ⟨?_, g2⟩
  by_cases h1 : n.1 = m.1
  · obtain rfl := h.inj hi hj h1
    obtain rfl : n = m := by simpa [hi] using hj
    rw [List.getElem?_set_self (h.lt hi)]
    simp [Nat.add_assoc]
  · rw [List.getElem?_set_ne h1, g1, List.count_cons_of_ne h1]

/-- The handle `n`, a node before the one deleted, does not matter for the deletion. -/
theorem delPost_clone {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) {i j : Nat} {n x d : Nat × Int}
    (hi : ns[i + 1]? = some n) (hij : i + 1 ≤ j) (hx : ns[j]? = some x) (hd : ns[j + 1]? = some d) :
    let c (s : Nat) (A' : List Allocation) : List Allocation := A'.set n.1 (node s (if i + 2 < (ns.eraseIdx (j + 1)).length then 2 else 1) 0 (xs.getD (i + 1) 0) ns[i]? (ns.eraseIdx (j + 1))[i + 2]? n.2)
    let A₁ := A.set n.1 (node (1 + ext.count n.1 + 1) (if i + 2 < ns.length then 2 else 1) 0 (xs.getD (i + 1) 0) ns[i]? ns[i + 2]? n.2)
    (delPost A₁ ns xs (n.1 :: ext) j x d)[n.1]? = some (node (1 + ext.count n.1 + 1) (if i + 2 < (ns.eraseIdx (j + 1)).length then 2 else 1) 0 (xs.getD (i + 1) 0) ns[i]? (ns.eraseIdx (j + 1))[i + 2]? n.2) ∧
      c (1 + ext.count n.1) (delPost A₁ ns xs (n.1 :: ext) j x d) = delPost A ns xs ext j x d := by
  intro c A₁
  have h1 := (h.clone hi).del hx hd
  have h2 := h.del hx hd
  have hn : (ns.eraseIdx (j + 1))[i + 1]? = some n := by rw [List.getElem?_eraseIdx]; simp [hi, show i + 1 < j + 1 by omega]
  have e1 := (h1.at_ (i + 1) n hn).1
  have e2 := (h2.at_ (i + 1) n hn).1
  have e3 : (ns.eraseIdx (j + 1))[i]? = ns[i]? := by rw [List.getElem?_eraseIdx]; simp [show i < j + 1 by omega]
  have e4 : (xs.eraseIdx (j + 1)).getD (i + 1) 0 = xs.getD (i + 1) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx, show i < j by omega]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, e3, e4, List.count_cons_self] at e1 e2
  refine ⟨by rw [e1]; simp [Nat.add_assoc], ?_⟩
  apply List.ext_getElem?; intro k
  simp only [c]
  by_cases hk : n.1 = k
  · subst hk
    rw [List.getElem?_set_self (by simpa [A₁] using h.lt hi), e2]
  · rw [List.getElem?_set_ne hk]
    have hcx : x.1 ≠ n.1 → (n.1 :: ext).count x.1 = ext.count x.1 := fun hne => List.count_cons_of_ne (Ne.symm hne)
    by_cases h3 : x.1 = k
    · subst h3
      have e1 := (h1.at_ j x (by rw [List.getElem?_eraseIdx]; simp [hx])).1
      have e2 := (h2.at_ j x (by rw [List.getElem?_eraseIdx]; simp [hx])).1
      rw [e1, e2, hcx (Ne.symm hk)]
    by_cases h4 : d.1 = k
    · subst h4
      unfold delPost
      have hl := h.lt hd
      cases h5 : ns[j + 2]? with
      | none => simp [h3, hl, A₁]
      | some m =>
        have h6 : m.1 ≠ d.1 := fun e => by have := h.inj h5 hd e; omega
        simp [h3, hl, h6, A₁]
    by_cases h5 : ∃ m, ns[j + 2]? = some m ∧ m.1 = k
    · obtain ⟨m, h5, rfl⟩ := h5
      have hm : (ns.eraseIdx (j + 1))[j + 1]? = some m := by rw [List.getElem?_eraseIdx]; simp [h5]
      rw [(h1.at_ _ m hm).1, (h2.at_ _ m hm).1, List.count_cons_of_ne hk]
    · have h6 : ∀ m ∈ ns[j + 2]?, m.1 ≠ k := fun m hm e => h5 ⟨m, hm, e⟩
      rw [delPost_other h3 h4 h6, delPost_other h3 h4 h6, List.getElem?_set_ne hk]

/-- **Not the node to delete**: the next node is cloned, `delete` called on it, the clone dropped. `pre₁`, `post₁`: the
memories around that call, the clone counted. -/
theorem delete_step {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Delete.Names} {pt : List (Nat × Ty)}
    {nD nC nB nE nR nM nF nS nA nU nG} (lib : Lib prog fp ns pt nD nC nB nE nR nM nF nS nA nU nG)
    (hb : Delete.Body prog ns) (hp : Delete.Ptrs fp ns) {a : Int} (ha : 2 ≤ a) (ha' : a < 9223372036854775808)
    {kx k1 : Nat} {ax a1 : Int} {sx wx s1 w1 : Nat} {vx v1 : Int} {px p1 n1 : Option (Nat × Int)} {pre post1 post : List Allocation}
    (hX : pre[kx]? = some (node sx wx 0 vx px (some (k1, a1)) ax)) (bX : BoxAddr ax 48)
    (h1 : pre[k1]? = some (node s1 w1 0 v1 p1 n1 a1)) (b1 : BoxAddr a1 48) (hs : 0 < s1) (hs' : s1 + 1 < 18446744073709551616) (hx1 : kx ≠ k1)
    {ls16 : Map LocalName Ty} {bl16 : Map BbName BasicBlock} {st16 : Nat} (f16 : FnIn prog ns.ptr_drop_in_place_16 (glueFn ls16 bl16 st16))
    (q16 : ∃ p, FnAt fp ns.ptr_drop_in_place_16 p) (hlen2 : post.length = post1.length)
    (hD : ∀ kz az, LocalAddr az 8 8 → ∀ L, (post1 ++ L)[kz]? = some ⟨(ptrBytes k1 a1).toArray, az, 8, .Stack, true, ()⟩ →
      GlueRun o prog gp fp vp (glueFn ls16 bl16 st16) st16 kz az (post1 ++ L) (post ++ L))
    (ih : DeletesTo o prog gp fp vp ns k1 a1 (a - 1) (pre.set k1 (node (s1 + 1) w1 0 v1 p1 n1 a1)) post1) :
    DeletesTo o prog gp fp vp ns kx ax a pre post := by
  obtain ⟨hlen, ih⟩ := ih
  refine ⟨by simpa [hlen2] using hlen, ?_⟩
  intro L kc ac k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hpr hr h0 h1' h2 hC hac
  have hk1 := List.lt_length_of_getElem?_some h1
  replace ih := fun locals => ih (L ++ locals)
  simp only [← List.append_assoc] at ih
  simp only [List.set_append_left _ _ hk1 |>.symm] at ih
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace h1 := getElem?_append_of_some (l₂ := L) h1
  have hlen1 : (post1 ++ L).length = (pre ++ L).length := by simp [hlen]
  replace hD := fun kz az hz locals => hD kz az hz (L ++ locals)
  simp only [← List.append_assoc] at hD
  have hlen3 : (post ++ L).length = (post1 ++ L).length := by simp [hlen2]
  generalize pre ++ L = m at *
  generalize post1 ++ L = m1 at *
  generalize post ++ L = m2 at *
  have ih := fun locals kc ac k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot (hr : m.length ≤ r) => ih locals kc ac k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot
    (by rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simpa using hr)]; simp [hlen1])
  rw [i64Bytes_of_nonneg (by omega) (by omega), Array.toArray_toList] at ih
  subst hk
  obtain ⟨bD, pD, eD, bC, pC, eC, bB, pB, eB, bE, pE, eE, bR, pR, eR, bM, pM, eM, bF, pF, eF, bS, pS, eS, bA, pA, eA, bU, pU, eU, bG, pG, eG⟩ := lib
  have fD := bD.Rc_deref; have qD := pD.Rc_deref
  have fC := bC.Option_clone; have qC := pC.Option_clone
  have fB := bB.RefCell_borrow; have qB := pB.RefCell_borrow
  have fE := bE.Ref_deref; have qE := pE.Ref_deref
  have fR := bR.ptr_drop_in_place; have qR := pR.ptr_drop_in_place
  have fA := bA.Option_as_ref; have qA := pA.Option_as_ref
  have fU := bU.Option_unwrap; have qU := pU.Option_unwrap
  rw [eD] at fD qD; rw [eC] at fC qC; rw [eB] at fB qB; rw [eE] at fE qE; rw [eR] at fR qR; rw [eA] at fA qA; rw [eU] at fU qU
  revert hb hp
  intro hb hp
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hcx : kc ≠ kx := fun h => by rw [h, hX] at hC; simp at hC
  have hc1 : kc ≠ k1 := fun h => by rw [h, h1] at hC; simp at hC
  have hrx : r ≠ kx := fun h => by rw [h, hX] at hR; simp at hR
  have hr1 : r ≠ k1 := fun h => by rw [h, h1] at hR; simp at hR
  have hrc : r ≠ kc := fun h => by rw [h, hC] at hR; simp [ptrBytes] at hR
  obtain ⟨c1, c2, c3⟩ := hac
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  have hp0 : RcPtr (some (kx, ax)) := by
    rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := bX; omega
  have sA := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kx, ax)) pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sD := fun pre k r raddr x0 x1 acc cf callers bb ub c out => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD pD kx ax (nodeB sx wx 0 vx px (some (k1, a1))) .Heap
    pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sB := refCellBorrow_summary o prog gp fp vp nB pt 24 32 bB pB kx ax 0 ((u64Bytes sx).toList ++ (u64Bytes wx).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (k1, a1)))) .Heap
  have sE := refDeref_summary o prog gp fp vp nE pt 24 bE pE kx ax 1 ((u64Bytes sx).toList ++ (u64Bytes wx).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (k1, a1)))) .Heap
  have sC := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcCloneSome_summary o prog gp fp vp nC pt 24 32 48 bC pC k1 a1 s1 ((u64Bytes w1).toList ++ (i64Bytes 0 ++ (i64Bytes v1 ++ (lnk p1 ++ lnk n1))))
    pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Heap ((u64Bytes sx).toList ++ ((u64Bytes wx).toList ++ (i64Bytes 1 ++ (i64Bytes vx ++ lnk px)))) []
  have sR := refDropZ_summary o prog gp fp vp nR bR pR kx ax 0 ((u64Bytes sx).toList ++ (u64Bytes wx).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (k1, a1)))) .Heap
  node_simp at sA sD sB sE sC sR
  simp only [show ax + 40 = ax + 24 + 16 by omega] at sC
  minirust_call_at [OptRcAsRef.Option_as_ref] sA entering 2
  minirust_call_at [OptRcUnwrapRef.Option_unwrap] (optRcUnwrapRef_summary o prog gp fp vp nU bU pU kc ac) entering 2
  minirust_call_at [RcDeref.Rc_deref] sD entering 2
  minirust_call_at [RefCellBorrow.RefCell_borrow] sB entering 2
  minirust_call_at [RefDeref.Ref_deref] sE entering 2
  minirust_call_at [OptRcClone.Option_clone] sC entering 2
  minirust_call_at [RefDrop.ptr_drop_in_place] sR entering 2
  minirust_steps_to_block 42 2
  minirust_step
  rw [set_back hX hx1]
  minirust_call' ih entering 3
  simp only [soloMachine] at ⊢
  simp only [← hlen1] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hD entering 2
  simp only [soloMachine] at ⊢
  simp only [← hlen3] at ⊢
  have hR2 := hpr.trans hR
  minirust_run 60

  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_of_getElem?_eq hR2]
  try simp only [List.append_assoc]
  refine ⟨_, _, _, ?_, rfl⟩
  first | minirust_junk_parts | minirust_junk_dead

/-- **The next node is the one to delete**, and it has a successor `n`. `hR`, `hW`: what the two drops do. -/
theorem delete_some {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Delete.Names} {pt : List (Nat × Ty)}
    {nD nC nB nE nR nM nF nS nA nU nG} (lib : Lib prog fp ns pt nD nC nB nE nR nM nF nS nA nU nG)
    (hb : Delete.Body prog ns) (hp : Delete.Ptrs fp ns)
    {kx kd kn : Nat} {ax ad an : Int} {sx wx sn wn : Nat} {vx vd vn : Int} {px qx : Option (Nat × Int)} {pre : List Allocation}
    (hX : pre[kx]? = some (node sx (wx + 1) 0 vx px (some (kd, ad)) ax)) (bX : BoxAddr ax 48)
    (hN : pre[kd]? = some (node 1 2 0 vd (some (kx, ax)) (some (kn, an)) ad)) (bD : BoxAddr ad 48) (hxd : kx ≠ kd)
    (hsx : sx < 18446744073709551616) (hwx : wx + 2 < 18446744073709551616)
    (hN' : pre[kn]? = some (node sn wn 0 vn (some (kd, ad)) qx an)) (bN : BoxAddr an 48) (hxn : kx ≠ kn) (hdn : kd ≠ kn) (hsn : 0 < sn) (hsn' : sn + 1 < 18446744073709551616)
    {ls14 : Map LocalName Ty} {bl14 : Map BbName BasicBlock} {st14 : Nat} (f14 : FnIn prog ns.ptr_drop_in_place_14 (glueFn ls14 bl14 st14))
    (q14 : ∃ p, FnAt fp ns.ptr_drop_in_place_14 p)
    (hW : ∀ m, m[kn]? = some (node (sn + 1) wn (-1) vn (some (kd, ad)) qx an) → m[kd]? = some (node 1 2 0 vd (some (kx, ax)) (some (kn, an)) ad) →
      GlueRun o prog gp fp vp (glueFn ls14 bl14 st14) st14 kn (an + 24 + 8) m (m.set kd (node 1 1 0 vd (some (kx, ax)) (some (kn, an)) ad)))
    {ls16 : Map LocalName Ty} {bl16 : Map BbName BasicBlock} {st16 : Nat} (f16 : FnIn prog ns.ptr_drop_in_place_16 (glueFn ls16 bl16 st16))
    (q16 : ∃ p, FnAt fp ns.ptr_drop_in_place_16 p)
    (hR : ∀ m, m[kx]? = some (node sx (wx + 2) (-1) vx px (some (kd, ad)) ax) → m[kd]? = some (node 1 1 0 vd (some (kx, ax)) (some (kn, an)) ad) →
      m[kn]? = some (node (sn + 1) wn 0 vn (some (kx, ax)) qx an) →
      GlueRun o prog gp fp vp (glueFn ls16 bl16 st16) st16 kx (ax + 24 + 16) m (((m.set kd (node 0 0 0 vd (some (kx, ax)) (some (kn, an)) ad false)).set kx
        (node sx (wx + 1) (-1) vx px (some (kd, ad)) ax)).set kn (node sn wn 0 vn (some (kx, ax)) qx an))) :
    DeletesTo o prog gp fp vp ns kx ax 1 pre (((pre.set kd (node 0 0 0 vd (some (kx, ax)) (some (kn, an)) ad false)).set kx
      (node sx (wx + 1) 0 vx px (some (kn, an)) ax)).set kn (node sn wn 0 vn (some (kx, ax)) qx an)) := by
  refine ⟨by simp, ?_⟩
  intro L kc ac k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hpr hr h0 h1' h2 hC hac
  have hkx := List.lt_length_of_getElem?_some hX
  have hkd := List.lt_length_of_getElem?_some hN
  have hkn := List.lt_length_of_getElem?_some hN'
  rw [← List.set_append_left _ _ (by simpa using hkn), ← List.set_append_left _ _ (by simpa using hkx), ← List.set_append_left _ _ hkd] at hpr ⊢
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hN := getElem?_append_of_some (l₂ := L) hN
  replace hN' := getElem?_append_of_some (l₂ := L) hN'
  generalize pre ++ L = m at *
  clear hkx hkd hkn
  subst hk
  obtain ⟨bD', pD, eD, bC, pC, eC, bB, pB, eB, bE, pE, eE, bR, pR, eR, bM, pM, eM, bF, pF, eF, bS, pS, eS, bA, pA, eA, bU, pU, eU, bG, pG, eG⟩ := lib
  have fD := bD'.Rc_deref; have qD := pD.Rc_deref
  have fC := bC.Option_clone; have qC := pC.Option_clone
  have fB := bB.RefCell_borrow; have qB := pB.RefCell_borrow
  have fE := bE.Ref_deref; have qE := pE.Ref_deref
  have fR := bR.ptr_drop_in_place; have qR := pR.ptr_drop_in_place
  have fM := bM.RefCell_borrow_mut; have qM := pM.RefCell_borrow_mut
  have fF := bF.RefMut_deref_mut; have qF := pF.RefMut_deref_mut
  have fS := bS.ptr_drop_in_place; have qS := pS.ptr_drop_in_place
  have fA := bA.Option_as_ref; have qA := pA.Option_as_ref
  have fU := bU.Option_unwrap; have qU := pU.Option_unwrap
  have fG := bG.Rc_downgrade; have qG := pG.Rc_downgrade
  rw [eD] at fD qD; rw [eC] at fC qC; rw [eB] at fB qB; rw [eE] at fE qE; rw [eR] at fR qR; rw [eA] at fA qA; rw [eU] at fU qU
  rw [eM] at fM qM; rw [eF] at fF qF; rw [eS] at fS qS; rw [eG] at fG qG
  revert hb hp
  intro hb hp
  minirust_open hb hp
  obtain ⟨hrl, hR'⟩ := hslot.elim0
  have hcx : kc ≠ kx := fun h => by rw [h, hX] at hC; simp at hC
  have hcd : kc ≠ kd := fun h => by rw [h, hN] at hC; simp at hC
  have hrx : r ≠ kx := fun h => by rw [h, hX] at hR'; simp at hR'
  have hrd : r ≠ kd := fun h => by rw [h, hN] at hR'; simp at hR'
  have hcn : kc ≠ kn := fun h => by rw [h, hN'] at hC; simp at hC
  have hrn : r ≠ kn := fun h => by rw [h, hN'] at hR'; simp at hR'
  have hrc : r ≠ kc := fun h => by rw [h, hC] at hR'; simp [ptrBytes] at hR'
  obtain ⟨c1, c2, c3⟩ := hac
  have hlkx := List.lt_length_of_getElem?_some hX
  have hlkd := List.lt_length_of_getElem?_some hN
  have hN2 := fun X => (List.getElem?_set_ne (a := X) hxd).trans hN
  have hX2 := hX
  have hX3 := hX
  simp only [node, nodeB, Nat.cast_one, Nat.cast_ofNat] at hN2 hX2 hX3
  simp only [Nat.cast_add, Nat.cast_one] at hX2
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  have hp0 : RcPtr (some (kx, ax)) := by
    rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := bX; omega
  have hp1 : RcPtr (some (kd, ad)) := by
    rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := bD; omega
  have sA := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kx, ax)) pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sD1 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD' pD kx ax (nodeB sx (wx + 1 : Nat) 0 vx px (some (kd, ad))) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sB1 := refCellBorrow_summary o prog gp fp vp nB pt 24 32 bB pB kx ax 0 ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sE1 := refDeref_summary o prog gp fp vp nE pt 24 bE pE kx ax 1 ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sA2 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kd, ad)) pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1 : Nat)).toList ++ (i64Bytes 1 ++ (i64Bytes vx ++ lnk px)))) []
  have sU2 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcUnwrapRef_summary o prog gp fp vp nU bU pU kx (ax + 24 + 16) pre k r raddr x0 x1 acc cf callers bb ub c out (nodeB sx (wx + 1 : Nat) 1 vx px (some (kd, ad))) ax 8 .Heap
  have sD2 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD' pD kd ad (nodeB 1 2 0 vd (some (kx, ax)) (some (kn, an))) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1 : Nat)).toList ++ (i64Bytes 1 ++ (i64Bytes vx ++ lnk px)))) []
  have sB2 := refCellBorrow_summary o prog gp fp vp nB pt 24 32 bB pB kd ad 0 ((u64Bytes 1).toList ++ (u64Bytes 2).toList) (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk (some (kn, an)))) .Heap
  have sE2 := refDeref_summary o prog gp fp vp nE pt 24 bE pE kd ad 1 ((u64Bytes 1).toList ++ (u64Bytes 2).toList) (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk (some (kn, an)))) .Heap
  have sC := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcCloneSome_summary o prog gp fp vp nC pt 24 32 48 bC pC kn an sn ((u64Bytes wn).toList ++ (i64Bytes 0 ++ (i64Bytes vn ++ (lnk (some (kd, ad)) ++ lnk qx)))) pre k r raddr x0 x1 acc cf callers bb ub c out kd ad .Heap ((u64Bytes 1).toList ++ ((u64Bytes 2).toList ++ (i64Bytes 1 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))) []
  have sR2 := refDropZ_summary o prog gp fp vp nR bR pR kd ad 0 ((u64Bytes 1).toList ++ (u64Bytes 2).toList) (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk (some (kn, an)))) .Heap
  have sR1 := refDropZ_summary o prog gp fp vp nR bR pR kx ax 0 ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sG := rcDowngrade_summary o prog gp fp vp nG pt 24 32 48 bG pG kx ax sx (wx + 1) (i64Bytes 0 ++ (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad))))) .Heap kc ac .Stack [] []
  have sD3 := fun pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD' pD kn an (nodeB (sn + 1 : Nat) wn 0 vn (some (kd, ad)) qx) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
  have sM1 := refCellBorrowMut_summary o prog gp fp vp nM pt 24 32 bM pM kn an  ((u64Bytes (sn + 1 : Nat)).toList ++ (u64Bytes wn).toList) (i64Bytes vn ++ (lnk (some (kd, ad)) ++ lnk qx)) .Heap
  have sF1 := refMutDeref_summary o prog gp fp vp nF pt 24 bF pF kn an (-1) ((u64Bytes (sn + 1 : Nat)).toList ++ (u64Bytes wn).toList) (i64Bytes vn ++ (lnk (some (kd, ad)) ++ lnk qx)) .Heap
  have sS1 := refMutDropZ_summary o prog gp fp vp nS bS pS kn an  ((u64Bytes (sn + 1 : Nat)).toList ++ (u64Bytes wn).toList) (i64Bytes vn ++ (lnk (some (kx, ax)) ++ lnk qx)) .Heap
  have sD4 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD' pD kx ax (nodeB sx (wx + 2 : Nat) 0 vx px (some (kd, ad))) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sM2 := refCellBorrowMut_summary o prog gp fp vp nM pt 24 32 bM pM kx ax  ((u64Bytes sx).toList ++ (u64Bytes (wx + 2 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sF2 := refMutDeref_summary o prog gp fp vp nF pt 24 bF pF kx ax (-1) ((u64Bytes sx).toList ++ (u64Bytes (wx + 2 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sS2 := refMutDropZ_summary o prog gp fp vp nS bS pS kx ax  ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kn, an)))) .Heap
  node_simp at sA sD1 sB1 sE1 sA2 sU2 sD2 sB2 sE2 sC sR2 sR1 sG sD3 sM1 sF1 sS1 sD4 sM2 sF2 sS2
  simp only [show ax + 40 = ax + 24 + 16 by omega] at sA2 sU2 sD2
  simp only [show ad + 40 = ad + 24 + 16 by omega] at sC
  minirust_call_at [OptRcAsRef.Option_as_ref] sA entering 2
  clear sA
  minirust_prune
  minirust_call_at [OptRcUnwrapRef.Option_unwrap] (optRcUnwrapRef_summary o prog gp fp vp nU bU pU kc ac) entering 2
  minirust_prune
  minirust_call_at [RcDeref.Rc_deref] sD1 entering 2
  clear sD1
  minirust_prune
  minirust_call_at [RefCellBorrow.RefCell_borrow] sB1 entering 2
  clear sB1
  minirust_prune
  minirust_call_at [RefDeref.Ref_deref] sE1 entering 2
  clear sE1
  minirust_prune
  minirust_call_at [OptRcAsRef.Option_as_ref] sA2 entering 2
  clear sA2
  minirust_prune
  minirust_call_at [OptRcUnwrapRef.Option_unwrap] sU2 entering 2
  clear sU2
  minirust_prune
  minirust_call_at [RcDeref.Rc_deref] sD2 entering 2
  clear sD2
  minirust_prune
  minirust_call_at [RefCellBorrow.RefCell_borrow] sB2 entering 2
  clear sB2
  minirust_prune
  minirust_call_at [RefDeref.Ref_deref] sE2 entering 2
  clear sE2
  minirust_prune
  minirust_call_at [OptRcClone.Option_clone] sC entering 2
  clear sC
  minirust_prune
  minirust_call_at [RefDrop.ptr_drop_in_place] sR2 entering 2
  clear sR2
  minirust_prune
  simp only [List.set_append_left, List.length_set, hlkd] at ⊢
  rw [set_back (hN2 _) hdn] at ⊢
  minirust_call_at [RefDrop.ptr_drop_in_place] sR1 entering 2
  clear sR1
  minirust_prune
  simp only [List.set_append_left, List.length_set, hlkx] at ⊢
  first | rw [set_back hX2 hxn] at ⊢ | rw [set_back hX3 hxn] at ⊢
  minirust_split =>
    minirust_call_at [RcDowngrade.Rc_downgrade] sG entering 2
    clear sG
    minirust_prune
    minirust_call_at [RcDeref.Rc_deref] sD3 entering 2
    clear sD3
    minirust_prune
    minirust_call_at [RefCellBorrowMut.RefCell_borrow_mut] sM1 entering 2
    clear sM1
    minirust_prune
    minirust_call_at [RefMutDeref.RefMut_deref_mut] sF1 entering 2
    clear sF1
    minirust_prune
    try simp only [soloMachine, ptrBytes] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hW entering 2
    try simp only [soloMachine, ptrBytes] at ⊢
    minirust_prune
    minirust_split =>
      minirust_call_at [RefMutDrop.ptr_drop_in_place] sS1 entering 2
      clear sS1
      minirust_prune
      minirust_call_at [RcDeref.Rc_deref] sD4 entering 2
      clear sD4
      minirust_prune
      minirust_call_at [RefCellBorrowMut.RefCell_borrow_mut] sM2 entering 2
      clear sM2
      minirust_prune
      minirust_split =>
        minirust_call_at [RefMutDeref.RefMut_deref_mut] sF2 entering 2
        clear sF2
        minirust_prune
        try simp only [soloMachine, ptrBytes] at ⊢
        minirust_steps_to_top [MiniRust.glueFn]
        minirust_call' hR entering 2
        try simp only [soloMachine, ptrBytes] at ⊢
        minirust_prune
        minirust_call_at [RefMutDrop.ptr_drop_in_place] sS2 entering 2
        clear sS2
        minirust_prune
        have hR2 := hpr.trans hR'
        minirust_run 60
        have r1 := fun (l : List Allocation) A D => (List.set_comm A D hxd : (l.set kx A).set kd D = (l.set kd D).set kx A)
        have r2 := fun (l : List Allocation) A D => (List.set_comm A D hdn.symm : (l.set kn A).set kd D = (l.set kd D).set kn A)
        have r3 := fun (l : List Allocation) A D => (List.set_comm A D hxn.symm : (l.set kn A).set kx D = (l.set kx D).set kn A)
        simp only [r1, r2, r3, List.set_set] at ⊢
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        rw [List.set_of_getElem?_eq hR2]
        try simp only [List.append_assoc]
        refine ⟨_, _, _, ?_, rfl⟩
        set_option linter.unusedSimpArgs false in
        simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_nil_iff, true_and, and_true, and_self]
        repeat' constructor
        all_goals with_reducible assumption

/-- **The next node is the one to delete**, and it is the last one. `hR`, `hW`: what the two drops do. -/
theorem delete_none {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Delete.Names} {pt : List (Nat × Ty)}
    {nD nC nB nE nR nM nF nS nA nU nG} (lib : Lib prog fp ns pt nD nC nB nE nR nM nF nS nA nU nG)
    (hb : Delete.Body prog ns) (hp : Delete.Ptrs fp ns)
    {kx kd : Nat} {ax ad : Int} {sx wx : Nat} {vx vd : Int} {px : Option (Nat × Int)} {pre : List Allocation}
    (hX : pre[kx]? = some (node sx (wx + 1) 0 vx px (some (kd, ad)) ax)) (bX : BoxAddr ax 48)
    (hN : pre[kd]? = some (node 1 1 0 vd (some (kx, ax)) none ad)) (bD : BoxAddr ad 48) (hxd : kx ≠ kd)
    (hsx : sx < 18446744073709551616) (hwx : wx + 2 < 18446744073709551616)
    {ls16 : Map LocalName Ty} {bl16 : Map BbName BasicBlock} {st16 : Nat} (f16 : FnIn prog ns.ptr_drop_in_place_16 (glueFn ls16 bl16 st16))
    (q16 : ∃ p, FnAt fp ns.ptr_drop_in_place_16 p)
    (hR : ∀ m, m[kx]? = some (node sx (wx + 1) (-1) vx px (some (kd, ad)) ax) → m[kd]? = some (node 1 1 0 vd (some (kx, ax)) none ad) →
      GlueRun o prog gp fp vp (glueFn ls16 bl16 st16) st16 kx (ax + 24 + 16) m ((m.set kd (node 0 0 0 vd (some (kx, ax)) none ad false)).set kx
        (node sx wx (-1) vx px (some (kd, ad)) ax))) (hwx0 : 0 < wx) :
    DeletesTo o prog gp fp vp ns kx ax 1 pre ((pre.set kd (node 0 0 0 vd (some (kx, ax)) none ad false)).set kx (node sx wx 0 vx px none ax)) := by
  refine ⟨by simp, ?_⟩
  intro L kc ac k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hpr hr h0 h1' h2 hC hac
  have hkx := List.lt_length_of_getElem?_some hX
  have hkd := List.lt_length_of_getElem?_some hN
  rw [← List.set_append_left _ _ (by simpa using hkx), ← List.set_append_left _ _ hkd] at hpr ⊢
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hN := getElem?_append_of_some (l₂ := L) hN
  generalize pre ++ L = m at *
  clear hkx hkd
  subst hk
  obtain ⟨bD', pD, eD, bC, pC, eC, bB, pB, eB, bE, pE, eE, bR, pR, eR, bM, pM, eM, bF, pF, eF, bS, pS, eS, bA, pA, eA, bU, pU, eU, bG, pG, eG⟩ := lib
  have fD := bD'.Rc_deref; have qD := pD.Rc_deref
  have fC := bC.Option_clone; have qC := pC.Option_clone
  have fB := bB.RefCell_borrow; have qB := pB.RefCell_borrow
  have fE := bE.Ref_deref; have qE := pE.Ref_deref
  have fR := bR.ptr_drop_in_place; have qR := pR.ptr_drop_in_place
  have fM := bM.RefCell_borrow_mut; have qM := pM.RefCell_borrow_mut
  have fF := bF.RefMut_deref_mut; have qF := pF.RefMut_deref_mut
  have fS := bS.ptr_drop_in_place; have qS := pS.ptr_drop_in_place
  have fA := bA.Option_as_ref; have qA := pA.Option_as_ref
  have fU := bU.Option_unwrap; have qU := pU.Option_unwrap
  have fG := bG.Rc_downgrade; have qG := pG.Rc_downgrade
  rw [eD] at fD qD; rw [eC] at fC qC; rw [eB] at fB qB; rw [eE] at fE qE; rw [eR] at fR qR; rw [eA] at fA qA; rw [eU] at fU qU
  rw [eM] at fM qM; rw [eF] at fF qF; rw [eS] at fS qS; rw [eG] at fG qG
  revert hb hp
  intro hb hp
  minirust_open hb hp
  obtain ⟨hrl, hR'⟩ := hslot.elim0
  have hcx : kc ≠ kx := fun h => by rw [h, hX] at hC; simp at hC
  have hcd : kc ≠ kd := fun h => by rw [h, hN] at hC; simp at hC
  have hrx : r ≠ kx := fun h => by rw [h, hX] at hR'; simp at hR'
  have hrd : r ≠ kd := fun h => by rw [h, hN] at hR'; simp at hR'
  have hrc : r ≠ kc := fun h => by rw [h, hC] at hR'; simp [ptrBytes] at hR'
  obtain ⟨c1, c2, c3⟩ := hac
  have hlkx := List.lt_length_of_getElem?_some hX
  have hlkd := List.lt_length_of_getElem?_some hN
  have hN2 := fun X => (List.getElem?_set_ne (a := X) hxd).trans hN
  have hX2 := hX
  have hX3 := hX
  simp only [node, nodeB, Nat.cast_one, Nat.cast_ofNat] at hN2 hX2 hX3
  simp only [Nat.cast_add, Nat.cast_one] at hX2
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  have hp0 : RcPtr (some (kx, ax)) := by
    rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := bX; omega
  have hp1 : RcPtr (some (kd, ad)) := by
    rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := bD; omega
  have sA := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kx, ax)) pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sD1 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD' pD kx ax (nodeB sx (wx + 1 : Nat) 0 vx px (some (kd, ad))) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sB1 := refCellBorrow_summary o prog gp fp vp nB pt 24 32 bB pB kx ax 0 ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sE1 := refDeref_summary o prog gp fp vp nE pt 24 bE pE kx ax 1 ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sA2 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kd, ad)) pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1 : Nat)).toList ++ (i64Bytes 1 ++ (i64Bytes vx ++ lnk px)))) []
  have sU2 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcUnwrapRef_summary o prog gp fp vp nU bU pU kx (ax + 24 + 16) pre k r raddr x0 x1 acc cf callers bb ub c out (nodeB sx (wx + 1 : Nat) 1 vx px (some (kd, ad))) ax 8 .Heap
  have sD2 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD' pD kd ad (nodeB 1 1 0 vd (some (kx, ax)) none) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Heap ((u64Bytes sx).toList ++ ((u64Bytes (wx + 1 : Nat)).toList ++ (i64Bytes 1 ++ (i64Bytes vx ++ lnk px)))) []
  have sB2 := refCellBorrow_summary o prog gp fp vp nB pt 24 32 bB pB kd ad 0 ((u64Bytes 1).toList ++ (u64Bytes 1).toList) (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk none)) .Heap
  have sE2 := refDeref_summary o prog gp fp vp nE pt 24 bE pE kd ad 1 ((u64Bytes 1).toList ++ (u64Bytes 1).toList) (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk none)) .Heap
  have sC := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcCloneNone_summary o prog gp fp vp nC pt 24 32 48 bC pC pre k r raddr x0 x1 acc cf callers bb ub c out kd ad .Heap ((u64Bytes 1).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 1 ++ (i64Bytes vd ++ lnk (some (kx, ax)))))) []
  have sR2 := refDropZ_summary o prog gp fp vp nR bR pR kd ad 0 ((u64Bytes 1).toList ++ (u64Bytes 1).toList) (i64Bytes vd ++ (lnk (some (kx, ax)) ++ lnk none)) .Heap
  have sR1 := refDropZ_summary o prog gp fp vp nR bR pR kx ax 0 ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sD4 := fun pre k r raddr x0 x1 acc cf callers bb ub c out => rcDeref_summary o prog gp fp vp nD pt 24 32 48 bD' pD kx ax (nodeB sx (wx + 1 : Nat) 0 vx px (some (kd, ad))) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kc ac .Stack [] []
  have sM2 := refCellBorrowMut_summary o prog gp fp vp nM pt 24 32 bM pM kx ax  ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sF2 := refMutDeref_summary o prog gp fp vp nF pt 24 bF pF kx ax (-1) ((u64Bytes sx).toList ++ (u64Bytes (wx + 1 : Nat)).toList) (i64Bytes vx ++ (lnk px ++ lnk (some (kd, ad)))) .Heap
  have sS2 := refMutDropZ_summary o prog gp fp vp nS bS pS kx ax  ((u64Bytes sx).toList ++ (u64Bytes wx).toList) (i64Bytes vx ++ (lnk px ++ lnk none)) .Heap
  node_simp at sA sD1 sB1 sE1 sA2 sU2 sD2 sB2 sE2 sC sR2 sR1 sD4 sM2 sF2 sS2
  simp only [show ax + 40 = ax + 24 + 16 by omega] at sA2 sU2 sD2
  simp only [show ad + 40 = ad + 24 + 16 by omega] at sC
  minirust_call_at [OptRcAsRef.Option_as_ref] sA entering 2
  clear sA
  minirust_prune
  minirust_call_at [OptRcUnwrapRef.Option_unwrap] (optRcUnwrapRef_summary o prog gp fp vp nU bU pU kc ac) entering 2
  minirust_prune
  minirust_call_at [RcDeref.Rc_deref] sD1 entering 2
  clear sD1
  minirust_prune
  minirust_call_at [RefCellBorrow.RefCell_borrow] sB1 entering 2
  clear sB1
  minirust_prune
  minirust_call_at [RefDeref.Ref_deref] sE1 entering 2
  clear sE1
  minirust_prune
  minirust_call_at [OptRcAsRef.Option_as_ref] sA2 entering 2
  clear sA2
  minirust_prune
  minirust_call_at [OptRcUnwrapRef.Option_unwrap] sU2 entering 2
  clear sU2
  minirust_prune
  minirust_call_at [RcDeref.Rc_deref] sD2 entering 2
  clear sD2
  minirust_prune
  minirust_call_at [RefCellBorrow.RefCell_borrow] sB2 entering 2
  clear sB2
  minirust_prune
  minirust_call_at [RefDeref.Ref_deref] sE2 entering 2
  clear sE2
  minirust_prune
  minirust_call_at [OptRcClone.Option_clone] sC entering 2
  clear sC
  minirust_prune
  simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [RefDrop.ptr_drop_in_place] sR2 entering 2
  clear sR2
  minirust_prune
  simp only [List.set_append_left, List.length_set, hlkd] at ⊢
  rw [set_back0 (hN2 _)] at ⊢
  minirust_call_at [RefDrop.ptr_drop_in_place] sR1 entering 2
  clear sR1
  minirust_prune
  simp only [List.set_append_left, List.length_set, hlkx] at ⊢
  first | rw [set_back0 hX2] at ⊢ | rw [set_back0 hX3] at ⊢
  minirust_split =>
    minirust_call_at [RcDeref.Rc_deref] sD4 entering 2
    clear sD4
    minirust_prune
    minirust_call_at [RefCellBorrowMut.RefCell_borrow_mut] sM2 entering 2
    clear sM2
    minirust_prune
    minirust_call_at [RefMutDeref.RefMut_deref_mut] sF2 entering 2
    clear sF2
    minirust_prune
    try simp only [soloMachine, ptrBytes] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hR entering 2
    try simp only [soloMachine, ptrBytes] at ⊢
    minirust_prune
    minirust_call_at [RefMutDrop.ptr_drop_in_place] sS2 entering 2
    clear sS2
    minirust_prune
    have hR2 := hpr.trans hR'
    minirust_run 60
    have r1 := fun (l : List Allocation) A D => (List.set_comm A D hxd : (l.set kx A).set kd D = (l.set kd D).set kx A)
    simp only [r1, List.set_set] at ⊢
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_of_getElem?_eq hR2]
    try simp only [List.append_assoc]
    refine ⟨_, _, _, ?_, rfl⟩
    set_option linter.unusedSimpArgs false in
    simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_nil_iff, true_and, and_true, and_self]
    repeat' constructor
    all_goals with_reducible assumption

/-! ## `delete` on the whole list -/

/-- What the proof of `delete` needs of the program: the library's functions it calls and the glue of its nodes. -/
structure Env (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Delete.Names) : Prop where
  lib : ∃ pt nD nC nB nE nR nM nF nS nA nU nG, Lib prog fp ns pt nD nC nB nE nR nM nF nS nA nU nG
  body : Delete.Body prog ns
  ptrs : Delete.Ptrs fp ns
  glue : ∃ nR, RcGlue o prog gp fp vp links 48 nR ns.ptr_drop_in_place_16 ns.ptr_drop_in_place_14
  f16 : ∃ ls bl st, FnIn prog ns.ptr_drop_in_place_16 (glueFn ls bl st)
  q16 : ∃ p, FnAt fp ns.ptr_drop_in_place_16 p
  f14 : ∃ ls bl st, FnIn prog ns.ptr_drop_in_place_14 (glueFn ls bl st)
  q14 : ∃ p, FnAt fp ns.ptr_drop_in_place_14 p

theorem delete_list {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns' : Delete.Names}
    (E : Env o prog gp fp vp ns') {ns : List (Nat × Int)} {xs : List Int} {x d : Nat × Int} : ∀ (i j : Nat) {A : List Allocation} {ext : List Nat} {y : Nat × Int},
    Dll A ns xs ext → ns[j]? = some y → ns[j + i]? = some x → ns[j + i + 1]? = some d → ext.count d.1 = 0 →
    (j = 0 → 1 ≤ ext.count y.1) → ext.count y.1 + 1 < 18446744073709551616 →
    (∀ l n, j < l → ns[l]? = some n → ext.count n.1 + 2 < 18446744073709551616) → (i : Int) + 1 < 9223372036854775808 →
    DeletesTo o prog gp fp vp ns' y.1 y.2 ((i : Int) + 1) A (delPost A ns xs ext (j + i) x d) := by
  obtain ⟨⟨pt, nD, nC, nB, nE, nR, nM, nF, nS, nA, nU, nG, lib⟩, hb, hp, ⟨nR', G⟩, ⟨ls16, bl16, st16, f16⟩, q16, ⟨ls14, bl14, st14, f14⟩, q14⟩ := E
  intro i
  induction i with
  | zero =>
    intro j A ext y h hy hx hd hd0 hj0 hcy hc hi
    obtain rfl : y = x := by simpa [hy] using hx
    have hdl := (List.getElem?_eq_some_iff.mp hd).1
    have hyd : y.1 ≠ d.1 := fun e => by have := h.inj hy hd e; omega
    obtain ⟨gy, by'⟩ := h.at_ j y hy
    obtain ⟨gd, bd⟩ := h.at_ (j + 1) d hd
    simp only [Nat.add_zero] at hd hdl ⊢
    simp only [hd, hy, hdl, ite_true, hd0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, Nat.add_zero] at gy gd
    obtain ⟨y1, y2⟩ := y
    obtain ⟨d1, d2⟩ := d
    dsimp only at *
    cases hn : ns[j + 2]? with
    | none =>
      have hln := List.getElem?_eq_none_iff.mp hn
      rw [show j + 1 + 1 = j + 2 from rfl, hn, ite_eq_right (by omega)] at gd
      have := delete_none (o := o) (gp := gp) (vp := vp) lib hb hp (wx := 1) gy by' gd bd hyd (by split <;> omega) (by omega) f16 q16
        (fun m h1 h2 => (drop_last G hyd h1 by' h2 bd (by omega) (by split <;> omega) (by omega)).run f16) (by omega)
      unfold delPost
      simp only [hn, ite_eq_right (show ¬ j + 2 < ns.length by omega)]
      exact this
    | some n =>
      obtain ⟨n1, n2⟩ := n
      have hln := (List.getElem?_eq_some_iff.mp hn).1
      have hyn : y1 ≠ n1 := fun e => by have := h.inj hy hn e; omega
      have hdn : d1 ≠ n1 := fun e => by have := h.inj hd hn e; omega
      obtain ⟨gn, bn⟩ := h.at_ (j + 2) _ hn
      rw [show j + 1 + 1 = j + 2 from rfl, hn, ite_eq_left (by omega)] at gd
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false, show j + 2 - 1 = j + 1 from rfl, hd] at gn
      have hcn := hc (j + 2) _ (by omega) hn
      dsimp only at hcn
      have := delete_some (o := o) (gp := gp) (vp := vp) lib hb hp (wx := 1) gy by' gd bd hyd (by split <;> omega) (by omega)
        gn bn hyn hdn (by omega) (by omega) f14 q14
        (fun m h1 h2 => (drop_back G (Ne.symm hdn) h1 bn h2 bd (by omega) (by omega) (by omega)).run f14) f16 q16
        (fun m h1 h2 h3 => (drop_mid G hyd hyn hdn h1 by' h2 bd h3 bn (by omega) (by split <;> omega) (by omega) (by omega) (by omega)).run f16)
      unfold delPost
      simp only [hn, ite_eq_left (show j + 2 < ns.length by omega)]
      exact this
  | succ i ih =>
    intro j A ext y h hy hx hd hd0 hj0 hcy hc hi
    have hdl := (List.getElem?_eq_some_iff.mp hd).1
    obtain ⟨n, hn⟩ : ∃ n, ns[j + 1]? = some n := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hyn : y.1 ≠ n.1 := fun e => by have := h.inj hy hn e; omega
    have hnd : n.1 ≠ d.1 := fun e => by have := h.inj hn hd e; omega
    have hcn := hc (j + 1) n (by omega) hn
    obtain ⟨gy, by'⟩ := h.at_ j y hy
    obtain ⟨gn, bn⟩ := h.at_ (j + 1) n hn
    rw [hn] at gy
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at gn
    have e1 : j + (i + 1) = j + 1 + i := by omega
    rw [e1] at hx hd ⊢
    have h' := h.clone hn
    have IH := ih (j + 1) h' hn hx hd (by rw [List.count_cons_of_ne hnd]; exact hd0) (by omega) (by rw [List.count_cons_self]; omega)
      (fun l m hl hm => by
        rw [List.count_cons_of_ne (fun e => by have := h.inj hn hm e; omega)]; exact hc l m (by omega) hm) (by push_cast at hi; omega)
    obtain ⟨hc1, hc2⟩ := delPost_clone h hn (show j + 1 ≤ j + 1 + i by omega) hx hd
    dsimp only at hc2
    have hln := List.lt_length_of_getElem?_some hc1
    have hl1 : (delPost A ns xs ext (j + 1 + i) x d).length = (delPost (A.set n.1 (node (1 + ext.count n.1 + 1) (if j + 2 < ns.length then 2 else 1) 0 (xs.getD (j + 1) 0)
        ns[j]? ns[j + 2]? n.2)) ns xs (n.1 :: ext) (j + 1 + i) x d).length := by rw [delPost_length, delPost_length, List.length_set]
    generalize delPost (A.set n.1 _) ns xs (n.1 :: ext) (j + 1 + i) x d = P at IH hc1 hc2 hln hl1
    refine delete_step (o := o) (gp := gp) (vp := vp) (post1 := P) lib hb hp (by push_cast; omega) (by push_cast at hi ⊢; omega) gy by' gn bn (by omega) (by omega) hyn f16 q16
      hl1 (fun kz az hz L hZ => ?_) (by rw [show ((i + 1 : Nat) : Int) + 1 - 1 = (i : Int) + 1 by push_cast; omega]; exact IH)
    have := (drop_clone G hz hZ (getElem?_append_of_some hc1) bn (by omega) (by omega)).run f16
    rw [List.set_append_left _ _ hln, hc2] at this
    exact this

/-! ## The list as the entry lemma gives it -/

/-- `Node2`'s layout in the predicates of `Proof/LayoutRc.lean`. -/
abbrev cfg : RcCfg := ⟨48, 24, 8, 40, some 32⟩

theorem at8_split {d : Bytes} (h : d.length = 48) :
    d = at8 d 0 ++ (at8 d 8 ++ (at8 d 16 ++ (at8 d 24 ++ (at8 d 32 ++ at8 d 40)))) := by
  have e : ∀ n, d.drop n = at8 d n ++ d.drop (n + 8) := fun n => by rw [at8, ← List.drop_drop, List.take_append_drop]
  have e0 : d = d.drop 0 := rfl
  rw [e, e, e, e, e, e] at e0
  rw [List.drop_of_length_le (by omega), List.append_nil] at e0
  exact e0

theorem at8_zero {a b : Bytes} (h : a.length = 8) : at8 (a ++ b) 0 = a := by simp [at8, ← h]

theorem at8_add {a b : Bytes} (h : a.length = 8) (n : Nat) : at8 (a ++ b) (n + 8) = at8 b n := by
  rw [at8, Nat.add_comm, ← List.drop_drop, List.drop_left' h]; rfl

theorem at8_all {a : Bytes} (h : a.length = 8) : at8 a 0 = a := by simp [at8, ← h]

theorem rcNode_iff {A : List Allocation} {k : Nat} {a : Int} {s : RcState} {x : Int} {nx pv : Option (Nat × Int)} {ids : List Nat} :
    RcNode cfg (Rep.int ⟨.Signed, 8⟩) A k a s x nx pv ids ↔
      ids = [] ∧ I64 x ∧ A[k]? = some (node s.strong s.weak s.flag x pv nx a) ∧ BoxAddr a 48 := by
  constructor
  · rintro ⟨d, h0, h1, h2, h3, h4, h5, ⟨rfl, h6⟩, h7, h8⟩
    have hx := encodeInt_i64_inv h6
    have h6 := Except.ok.inj (h6.symm.trans (encodeInt_i64 hx))
    refine ⟨rfl, hx, ?_, h1⟩
    rw [h0, at8_split h2, h3, h4, h5, show at8 d 24 = i64Bytes x from h6, show at8 d 32 = optPtrBytes pv from h8 32 rfl, show at8 d 40 = optPtrBytes nx from h7]
    rfl
  · rintro ⟨rfl, hx, h0, h1⟩
    have hu : ∀ n : Int, (u64Bytes n).toList.length = 8 := fun n => by simp [u64Bytes_size]
    have hi : ∀ n : Int, (i64Bytes n).length = 8 := i64Bytes_length
    refine ⟨_, h0, h1, nodeB_length .., at8_zero (hu _), ?_, ?_, ⟨rfl, ?_⟩, ?_, ?_⟩
    · exact (at8_add (hu _) 0).trans (at8_zero (hu _))
    · exact (at8_add (hu _) 8).trans ((at8_add (hu _) 0).trans (at8_zero (hi _)))
    · refine (encodeInt_i64 hx).trans (congrArg Except.ok (Eq.symm ?_))
      exact (at8_add (hu _) 16).trans ((at8_add (hu _) 8).trans ((at8_add (hi _) 0).trans (at8_zero (hi _))))
    · exact (at8_add (hu _) 32).trans ((at8_add (hu _) 24).trans ((at8_add (hi _) 16).trans ((at8_add (hi _) 8).trans ((at8_add (lnk_length _) 0).trans (at8_all (lnk_length _))))))
    · intro o ho
      obtain rfl := Option.some.inj ho
      exact (at8_add (hu _) 24).trans ((at8_add (hu _) 16).trans ((at8_add (hi _) 8).trans ((at8_add (hi _) 0).trans (at8_zero (lnk_length _)))))

/-- A segment, node by node. -/
theorem seg_iff {A : List Allocation} {st : Nat → RcState} : ∀ {ns : List (Nat × Int)} {xs : List Int} {pv : Option (Nat × Int)} {ids : List Nat},
    Seg cfg (Rep.int ⟨.Signed, 8⟩) A st pv ns xs none ids ↔ ns.length = xs.length ∧ ids = ns.map (·.1) ∧
      ∀ i n, ns[i]? = some n → I64 (xs.getD i 0) ∧ A[n.1]? = some (node (st n.1).strong (st n.1).weak (st n.1).flag (xs.getD i 0) (if i = 0 then pv else ns[i - 1]?) ns[i + 1]? n.2) ∧ BoxAddr n.2 48
  | [], [], _, _ => by simp [Seg]
  | [], _ :: _, _, _ => by simp [Seg]
  | _ :: _, [], _, _ => by simp [Seg]
  | (k, a) :: ns, x :: xs, pv, ids => by
    simp only [Seg, rcNode_iff, seg_iff (ns := ns)]
    have hh : headOr ns none = ns[0]? := by cases ns <;> rfl
    constructor
    · rintro ⟨i₀, i₁, rfl, ⟨rfl, hx, h0, h1⟩, h2, rfl, h3⟩
      refine ⟨by simp [h2], by simp, fun i n hn => ?_⟩
      cases i with
      | zero => obtain rfl : (k, a) = n := by simpa using hn
                exact ⟨hx, by rw [hh] at h0; simpa using h0, h1⟩
      | succ i =>
        have := h3 i n (by simpa using hn)
        cases i with
        | zero => simpa using this
        | succ i => simpa using this
    · rintro ⟨h2, rfl, h3⟩
      refine ⟨[], ns.map (·.1), by simp, ⟨rfl, ?_⟩, by simpa using h2, rfl, fun i n hn => ?_⟩
      · have := h3 0 (k, a) rfl
        rw [hh]; simpa using this
      · have := h3 (i + 1) n (by simpa using hn)
        cases i with
        | zero => simpa using this
        | succ i => simpa using this

theorem dll_of_chain {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext ids : List Nat}
    (h : RcChainAt cfg (Rep.int ⟨.Signed, 8⟩) A false ns xs ext ids) : Dll A ns xs ext := by
  obtain ⟨st, hnd, hs, hc⟩ := h
  obtain ⟨h1, -, h2⟩ := seg_iff.mp hs
  refine ⟨h1, hnd, fun i n hn => ?_⟩
  obtain ⟨-, h3, h4⟩ := h2 i n hn
  refine ⟨?_, h4⟩
  have e := hc n (List.mem_of_getElem? hn)
  rw [show (if false = true then ns.getLast? else none) = none from rfl, show (if false = true then ns.head? else none) = none from rfl,
    List.count_append, count_linkTargets_none hnd hn, count_prevTargets rfl hnd hn] at e
  rw [h3, e]
  simp only [Bool.false_eq_true, ite_false]
  congr 2
  split <;> rfl

theorem chain_of_dll {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) (hx : ∀ i ∈ xs, I64 i) :
    RcChainAt cfg (Rep.int ⟨.Signed, 8⟩) A false ns xs ext (ns.map (·.1)) := by
  refine ⟨fun k => ⟨(linkTargets ns none ++ ext).count k, (prevTargets cfg ns none).count k + 1, 0⟩, h.nd, seg_iff.mpr ⟨h.len, rfl, fun i n hn => ?_⟩, fun n _ => rfl⟩
  obtain ⟨h3, h4⟩ := h.at_ i n hn
  have hl := (List.getElem?_eq_some_iff.mp hn).1
  refine ⟨hx _ ?_, ?_, h4⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← h.len]; exact hl)]
    exact List.getElem_mem _
  · rw [h3]
    simp only [Bool.false_eq_true, ite_false]
    rw [List.count_append, count_linkTargets_none h.nd hn, count_prevTargets rfl h.nd hn]
    congr 2
    split <;> rfl

/-- **`delete(&x, a)` on a whole list**, `1 ≤ a < n`, for a caller whose return place is its last allocation: node `a` is taken out. -/
theorem delete_run {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Delete.Names}
    (E : Env o prog gp fp vp ns) {P : List Allocation} {nds : List (Nat × Int)} {xs : List Int} {a : Int} {kc : Nat} {ac : Int}
    (hD : Dll P nds xs (nds.head?.toList.map (·.1))) (h0 : 0 < a) (hn : a < xs.length) (hfa : a < 9223372036854775808)
    (hc : P[kc]? = some ⟨(optPtrBytes nds.head?).toArray, ac, 8, .Stack, true, ()⟩) (hac : LocalAddr ac 8 8) :
    ∃ post, Dll post (nds.eraseIdx a.toNat) (xs.eraseIdx a.toNat) (nds.head?.toList.map (·.1)) ∧ post.length = P.length ∧
      (∀ k, k ∉ nds.map (·.1) → post[k]? = P[k]?) ∧
      ∀ (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
        (ub : Option BbName) (c : Nat) (out : String), LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
        Reaches o (CallExit prog gp fp vp (post ++ [⟨#[], raddr, 1, .Stack, true, ()⟩]) P.length raddr 1 #[] cf callers nb out)
          (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
          (soloMachine prog gp fp vp
            (P ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kc ac).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨(i64Bytes a).toArray, x2, 8, .Stack, true, ()⟩])
            acc (callFrame2 (Delete.translation_delete ns) 71 (P.length + 1) x0 x1 x2 nb ub P.length raddr :: cf :: callers) out c) := by
  have hlen := hD.len
  obtain ⟨y, hy⟩ : ∃ y, nds[0]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hh : nds.head? = some y := by rw [List.head?_eq_getElem?]; exact hy
  obtain ⟨i, hi⟩ : ∃ i, a.toNat = i + 1 := ⟨a.toNat - 1, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, nds[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨d, hd⟩ : ∃ d, nds[i + 1]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hyd : y.1 ≠ d.1 := fun e => by have := hD.inj hy hd e; omega
  rw [hh] at hD hc ⊢
  simp only [Option.toList_some, List.map_cons, List.map_nil] at hD ⊢
  have hcl : ∀ k, [y.1].count k ≤ 1 := fun k => List.count_le_length
  have key := delete_list E i 0 hD hy (by rw [Nat.zero_add]; exact hx) (by rw [Nat.zero_add]; exact hd) (by rw [List.count_cons_of_ne hyd]; rfl)
    (fun _ => by rw [List.count_cons_self]; omega) (by have := hcl y.1; omega) (fun l n _ _ => by have := hcl n.1; omega) (by omega)
  rw [Nat.zero_add, show (i : Int) + 1 = a by omega] at key
  refine ⟨_, by rw [hi]; exact hD.del hx hd, key.1, fun k hk => ?_, ?_⟩
  · have hm : ∀ {j : Nat} {n : Nat × Int}, nds[j]? = some n → n.1 ≠ k := fun hj e => hk (e ▸ List.mem_map_of_mem (List.mem_of_getElem? hj))
    exact delPost_other (hm hx) (hm hd) (fun n hn => hm hn)
  · intro raddr x0 x1 x2 acc cf callers nb ub c out hr h0 h1 h2
    refine key.2 [⟨#[], raddr, 1, .Stack, true, ()⟩] kc ac (P.length + 1) P.length raddr x0 x1 x2 acc cf callers nb ub c out (by simp) ?_ ?_ hr h0 h1 h2 ?_ hac
    · simp [RetSlot]
    · rw [List.getElem?_append_right (by rw [key.1]), List.getElem?_append_right (Nat.le_refl _), key.1]
    · rw [getElem?_append_of_some hc]; rfl

end MiniRust.VGTest.HS0070


namespace HS0070Entry
open VG VG.Rust QShield
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
open Problems.HS0070 Problems.HS0070.rust
set_option maxRecDepth 100000
minirust_types tt from "types.json"

/-- The abstract value of a canonical HIP list. -/
theorem toVal_mkList : ∀ xs : List Int, Abstract.toVal (mkList xs) = objOrSeq true (xs.map Val.int)
  | [] => rfl
  | x :: xs => by
    have := toVal_mkList xs
    simp only [objOrSeq, ite_true, List.map_cons, List.foldr_cons] at this ⊢
    rw [← this]; rfl

abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>"
/-- `Node2 { val: i64, prev, next }`. -/
abbrev K : NodeCfg := ⟨24, 0, i64, [], [(8, true), (16, false)], rcLty⟩
theorem hK : RcNodeTy K 16 (some 8) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node2" K "val" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)

abbrev hTy : MTy := optOf rcTy
abbrev lay : Layout := binding.params[0].layout
abbrev listR : Rep (List Int) := Rep.rcChain (K.rc 16 (some 8)) intR false
abbrev listV (xs : List Int) : Val := objOrSeq true (xs.map .int)
abbrev listPl (xs : List Int) : Pl := chainPl K false (payIts K (EE.of .int intR intPl xs))
  (Cont.pv · (.link (if (EE.of Val.int intR intPl xs).length = 0 then none else some 0)))
abbrev listCh (xs : List Int) (N : Nat) : List (List Nat) := [List.range' N (EE.of Val.int intR intPl xs).length]

theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : EncsC tt 0 none lay H hTy (fun A => listR A xs) (listV xs) (listPl xs) (listCh xs) :=
  encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)
theorem decs (xs : List Int) : DecsN tt 2 none lay H hTy (fun A => listR A xs) (listV xs) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun i _ => (decs_int .i64 i (by decide +kernel)).toN
theorem sizeAlign_h : sizeAlign hTy = .ok (hTy.sizeN, 8) := rfl

/-- The arguments, `&x` and `a`. -/
def args (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (a : Int) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) : List SliceSpec :=
  [.obj (rcRefArg tt 2 lay H hTy (listV xs) (listPl xs) (counted_ref hp sizeAlign_h (by decide) (encs xs h).good) (listCh xs)), .scalar (.int a)]

/-- The translation `prog` as the Rust adapter runs it. -/
def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- The postcondition of `delete`'s summary: after the call the argument's cell holds (bytes `bs`) a list `ys` that `ok` accepts. -/
def Post (ok : List Int → Prop) (ps : List (MiniRust.ThinPointer MiniRust.BasicProvenance)) (v : MiniRust.Val BasicMemory) (cells : List MiniRust.Allocation) (n : Nat) (junk : List MiniRust.Allocation) : Prop :=
  v = .Tuple [] ∧ ∃ (ys : List Int) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes) (ids : List Nat),
    (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
    ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ listR A ys ids bs ∧
    (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ ok ys

/-- **`Impl.Total` from a summary of `delete`.** -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln lx : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 8 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, i64)])
    (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) (hx : IntTy.i64.Fits x) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, i64)] (sliceImage (args xs h x (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      (Post fun ys => ok .unit [Abstract.toVal (mkList ys), .int x])) :
    (impl prog).Total (mkList xs, x) ok := by
  refine total_of_summary_unit_slices (impl prog) (mkList xs, x) ok (es := args xs h x (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)) (info := _)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (rcArg_localOk (sizeAlign_thin (MiniRust.Entry.safePtr_ref hlay hinh))) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i64 x hx⟩) .nil),
      ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases he; cases ht
      obtain rfl : Abstract.toVal (mkList xs) = v := Option.some.inj hv
      rw [toVal_mkList]
      exact rcRefArg_matches (mu := false) rfl rfl rfl rfl rfl rfl rfl (m := 0) (by decide) (by decide) (encs xs h)
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rcArg_fits, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, ys, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj, hok⟩
    refine ⟨rfl, fun _ => listV ys, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, by rw [toVal_mkList] at hok; exact hok⟩
    · exact rcRefArg_final (n := 2) (al := 8) (decs ys) sizeAlign_h
        (Left.of_rep hA hp hc ha hnd hids (.of_good (MiniRust.Rep.rcChain_good (MiniRust.Rep.pure_good _) _) ys) hrep)
    · intro q hq
      cases hq
      show Val.hasTy .unit (objOrSeq true (ys.map Val.int)) _ = true
      rw [← toVal_mkList]
      exact Abstract.toVal_hasTy (α := Obj) (mkList ys)
    · intro j a h
      simpa [specIds, args, rcArg] using hj j a h

/-- **What `delete` gets**: a pointer to a cell that holds the list `xs`, its nodes among the arguments' cells. -/
theorem entry (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) {n : Nat} {addrs : List Int}
    {A : List MiniRust.Allocation} (hP : CellsPlaced (specSS (args xs h x hp) 0) n addrs A) :
    ∃ (a : Int) (bs : MiniRust.Bytes) (ids : List Nat),
      (sliceImage (args xs h x hp)).args (cellPtrs n addrs) = [.Ptr ⟨⟨a, some (⟨n⟩, ())⟩, none⟩, .Int x] ∧ a % 8 = 0 ∧ 0 < a ∧ a + 8 < 18446744073709551616 ∧
      (cellPtrs n addrs)[0]? = some ⟨a, some (⟨n⟩, ())⟩ ∧
      A[n]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧ listR A xs ids bs ∧ ∀ k ∈ ids, n < k ∧ k < n + (specSS (args xs h x hp) 0).length := by
  obtain ⟨a, bs, ids, h1, h0, h3, h3', -, h4, h5, h6⟩ := rcRef_placedIn (R := fun _ _ _ => fun A => listR A xs) (encs xs h).good.placed sizeAlign_h hP (j := 0) (es := args xs h x hp) rfl
  have e0 : specN (args xs h x hp) 0 = 0 := rfl
  rw [e0] at h1 h4 h6
  simp only [Nat.add_zero] at h1 h4 h6
  obtain ⟨v0, hv⟩ : ∃ v0, (sliceImage (args xs h x hp)).args (cellPtrs n addrs) = [v0, .Int x] := ⟨_, rfl⟩
  rw [hv] at h1 ⊢
  obtain rfl : v0 = _ := Option.some.inj h1
  have hl : (specSS (args xs h x hp) 0).length = 1 + (listPl xs).size := by
    simp only [args, specSS, List.length_append]
    rw [ArgSpec.length_ss]
    simp [rcRefArg, rcArg, Pl.refd, Pl.celled]
  have hal := hP.addrsOk
  have h0l : 0 < addrs.length := by rw [hal.len, hl]; omega
  refine ⟨a, bs, ids, rfl, h3, h0, h3', ?_, h4, h5, fun k hk => ?_⟩
  · have hs : (specSS (args xs h x hp) 0)[0]? = some ((specSS (args xs h x hp) 0)[0]'(by omega)) := List.getElem?_eq_getElem _
    have hc := hP.cells 0 _ addrs[0] hs (List.getElem?_eq_getElem h0l)
    rw [Nat.add_zero, h4] at hc
    have ha : a = addrs[0] := by simpa using congrArg (Option.map (·.addr)) hc
    rw [cellPtrs_getElem? n addrs 0 _ (List.getElem?_eq_getElem h0l), ← ha, Nat.add_zero]
  · have := h6.2 k hk
    omega

/-- `Impl.Admits` for one parameter: its integers are in range. -/
theorem admits_param {P : Problem} (i : Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (true, b))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { shapes := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_left _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

/-- `Impl.Admits` gives the values their Rust range. -/
theorem fits_list (prog : MiniRust.Program) {xs : List Int} {a : Int} (hx : (impl prog).Admits (mkList xs, a)) : (∀ i ∈ xs, IntTy.i64.Fits i) ∧ IntTy.i64.Fits a := by
  refine ⟨?_, fits_of_admits (impl prog) (mkList xs, a) hx (k := 1) rfl rfl rfl rfl⟩
  have : Layout.admits { shapes := false } none lay (Abstract.toVal (mkList xs)) = true :=
    admits_param (impl prog) (mkList xs, a) hx (k := 0) (b := true) rfl rfl rfl rfl
  clear hx
  rw [toVal_mkList] at this
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have e : objOrSeq true ((y :: ys).map Val.int) = .ctor 1 [.seq [.int y], .seq [objOrSeq true (ys.map Val.int)]] := rfl
    rw [e] at this
    simp only [lay, binding, Layout.chainOf, List.getElem_cons_zero, Layout.admits, Layout.admitsAll, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at this
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact this.1
    · exact ih this.2 i hi

end HS0070Entry

/-! ## `delete`'s summary as the entry lemma takes it -/

namespace MiniRust.VGTest.HS0070
open MiniRust MiniRust.Library MiniRust.Entry

/-- `Dll` reads only its nodes. -/
theorem Dll.congr {A A' : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext)
    (he : ∀ n ∈ ns, A'[n.1]? = A[n.1]?) : Dll A' ns xs ext :=
  ⟨h.len, h.nd, fun i n hn => by rw [he n (List.mem_of_getElem? hn)]; exact h.at_ i n hn⟩

theorem cellSize_unit : cellSize unit_type = 0 := rfl
theorem cellAlign_unit : cellAlign unit_type = 1 := rfl
theorem cellSize_i64 : cellSize (.Int ⟨.Signed, 8⟩) = 8 := rfl
theorem cellAlign_i64 : cellAlign (.Int ⟨.Signed, 8⟩) = 8 := rfl
theorem encode_unit : unit_type.encode (P := BasicProvenance) (.Tuple []) = .ok [] := by
  simp [unit_type, Ty.encode]; rfl

theorem cell_ref {m : Mutability} {pt : PointeeInfo} (hlay : pt.layout = .Sized 8 8) :
    cellSize (.Ptr (.Ref m pt)) = 8 ∧ cellAlign (.Ptr (.Ref m pt)) = 8 := by
  obtain ⟨_, _, _, _, _⟩ := pt; cases hlay; exact ⟨rfl, rfl⟩

theorem encode_ref {m : Mutability} {pt : PointeeInfo} (hlay : pt.layout = .Sized 8 8) {k : Nat} {a : Int} (h0 : 0 ≤ a)
    (h1 : a < 18446744073709551616) :
    (Ty.Ptr (.Ref m pt)).encode (P := BasicProvenance) (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩) = .ok (ptrBytes k a) := by
  have e : (PtrType.Ref m pt).meta_kind = .None := by obtain ⟨_, _, _, _, _⟩ := pt; cases hlay; rfl
  simp [Ty.encode, encodePtr, PtrType.as_wide_pair, e, encode_ptr_bytes h0 h1]

/-- **The entry function, on the list its argument holds**, `1 ≤ a < n`: node `a` is taken out. -/
theorem delete_entry (prog : Program) (ns : Delete.Names)
    (hE : ∀ o gp fp vp, (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → Env o prog gp fp vp ns) {m : Mutability} {pt : PointeeInfo}
    (hlay : pt.layout = .Sized 8 8) (hinh : pt.inhabited = true) (xs : List Int) (h : ∀ i ∈ xs, VG.Rust.IntTy.i64.Fits i) (a : Int)
    (hfa : VG.Rust.IntTy.i64.Fits a) (h0 : 0 < a) (hn : a < xs.length) :
    EntrySummaryH prog (Delete.translation_delete ns) unit_type [(⟨1⟩, .Ptr (.Ref m pt)), (⟨2⟩, .Int ⟨.Signed, 8⟩)]
      (VG.Rust.sliceImage (HS0070Entry.args xs h a (safePtr_ref (mu := m) hlay hinh)))
      (HS0070Entry.Post fun ys => ys = xs.eraseIdx a.toNat) := by
  intro o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub hfn hgl hcells hret hlocs
  have E := hE o gp fp vp hfn
  have hfa' : I64 a := by simpa only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range] using hfa
  have hxs : ∀ i ∈ xs, I64 i := fun i hi => by simpa only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range] using h i hi
  have hp := safePtr_ref (mu := m) hlay hinh
  have hP := VG.Rust.sliceImage_placed (HS0070Entry.args xs h a hp) (VG.Rust.sharesOk_plain _ 0 (by simp [HS0070Entry.args, VG.Rust.rcRefArg, VG.Rust.rcArg])).2
    (by simp only [HS0070Entry.args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨VG.Rust.rcArg_fits, trivial⟩)
    (Nat.zero_le _ : 0 ≤ _) prog gp fp vp pre acc cf callers out c (Delete.translation_delete ns) unit_type
    [(⟨1⟩, .Ptr (.Ref m pt)), (⟨2⟩, .Int ⟨.Signed, 8⟩)] addrs raddr laddrs nb ub hcells
  obtain ⟨ax, bs, ids, hargs, hx8, hx0, hxb, hps, hcell, ⟨nds, hbs, hch⟩, hids⟩ := HS0070Entry.entry xs h a hp hP
  have hlen : addrs.length = (VG.Rust.specSS (HS0070Entry.args xs h a hp) 0).length := hP.addrsOk.len
  have hcl := hcells.length_eq
  rw [← hlen] at hids
  obtain ⟨x0, x1, x2, rfl, f0, f1, f2⟩ :
      ∃ x0 x1 x2, laddrs = [x0, x1, x2] ∧ LocalAddr x0 1 0 ∧ LocalAddr x1 8 8 ∧ LocalAddr x2 8 8 := by
    rcases hlocs with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, h⟩⟩⟩
    cases h
    have e1 := cell_ref (m := m) hlay
    rw [show ((fun q : LocalName × Ty => (q.2, AllocationKind.Stack)) (⟨1⟩, .Ptr (.Ref m pt))).1 = .Ptr (.Ref m pt) from rfl, e1.1, e1.2] at h1
    exact ⟨_, _, _, rfl, by simpa [LocalAddr, cellSize_unit, cellAlign_unit] using AddrFit.bounds h0, by simpa [LocalAddr] using AddrFit.bounds h1, by simpa [LocalAddr, cellSize_i64, cellAlign_i64] using AddrFit.bounds h2⟩
  -- the caller's allocations and the arguments' cells
  have hcon : ((VG.Rust.sliceImage (HS0070Entry.args xs h a hp)).contents (cellPtrs pre.length addrs)).length = addrs.length := by
    rw [VG.Rust.sliceImage_contents _ (VG.Rust.sharesOk_plain _ 0 (by simp [HS0070Entry.args, VG.Rust.rcRefArg, VG.Rust.rcArg])).2]
    simp [sliceContents, hlen]
  let Cs := (placedCells pre.length (VG.Rust.sliceImage (HS0070Entry.args xs h a hp)).cells addrs
    ((VG.Rust.sliceImage (HS0070Entry.args xs h a hp)).contents (cellPtrs pre.length addrs))).map filledAlloc
  have hCs : Cs.length = addrs.length := by
    simp only [Cs, List.length_map]; rw [length_placedCells _ _ _ _ hcl.symm (by rw [hcon, hcl]), hcl]
  have hm : entryMachine prog gp fp vp pre acc cf callers out c (Delete.translation_delete ns) unit_type [(⟨1⟩, .Ptr (.Ref m pt)), (⟨2⟩, .Int ⟨.Signed, 8⟩)]
      (VG.Rust.sliceImage (HS0070Entry.args xs h a hp)) addrs raddr [x0, x1, x2] nb ub =
      soloMachine prog gp fp vp ((pre ++ Cs) ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes pre.length ax).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨(i64Bytes a).toArray, x2, 8, .Stack, true, ()⟩])
            acc (callFrame2 (Delete.translation_delete ns) 71 ((pre ++ Cs).length + 1) x0 x1 x2 nb ub (pre ++ Cs).length raddr :: cf :: callers) out c := by
    have e1 : (Ty.Ptr (.Ref m pt)).encode (P := BasicProvenance) (.Ptr ⟨⟨ax, some (⟨pre.length⟩, ())⟩, none⟩) = .ok (ptrBytes pre.length ax) :=
      encode_ref hlay (Int.le_of_lt hx0) (by omega)
    have e2 : cellAlign (.Ptr (.Ref m pt)) = 8 := (cell_ref hlay).2
    simp only [entryMachine, hargs]
    simp [Cs, cellAllocs, placedCells, filledAlloc, encBytes, e1, e2, entryFrame, cellPtrs, callFrame2, Ty.encode, encodeInt_i64 hfa', cellSize_unit, cellAlign_unit, cellAlign_i64]
    rfl
  rw [hm] at hcell hch ⊢
  simp only [soloMachine, AllocList.ofArray, List.toList_toArray] at hcell hch
  generalize hT : [(⟨#[], x0, 1, .Stack, true, ()⟩ : Allocation), ⟨(ptrBytes pre.length ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes a).toArray, x2, 8, .Stack, true, ()⟩] = T at hcell hch
  have h0l : 0 < addrs.length := by
    by_contra h0
    have : addrs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this] at hps; simp [cellPtrs] at hps
  have hcell' : (pre ++ Cs)[pre.length]? = some ⟨bs.toArray, ax, 8, .Stack, true, ()⟩ := by
    rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_append, hCs]; omega)] at hcell; exact hcell
  have hD0 := dll_of_chain hch
  have hidm : ids = nds.map (·.1) := by obtain ⟨st, _, hs, _⟩ := hch; exact (seg_iff.mp hs).2.1
  subst hidm
  have hD : Dll (pre ++ Cs) nds xs (nds.head?.toList.map (·.1)) := by
    have e : nds.head?.toList.map (·.1) ++ nodesAt nds [] = nds.head?.toList.map (·.1) := by simp [nodesAt]
    rw [e] at hD0
    refine hD0.congr fun n hn => ?_
    have := hids n.1 (List.mem_map_of_mem hn)
    rw [List.append_assoc]
    exact (List.getElem?_append_left (by rw [List.length_append, hCs]; omega)).symm
  subst hbs
  obtain ⟨post, hD', hpl, hpo, hrun⟩ := delete_run E hD h0 hn (by have := hfa'.2; omega) hcell' ⟨hx8, hx0, hxb⟩
  have hra : LocalAddr raddr 1 0 := by simpa [LocalAddr, cellSize_unit, cellAlign_unit] using AddrFit.bounds hret
  subst hT
  refine (hrun raddr x0 x1 x2 acc cf callers nb ub c out hra f0 f1 f2).mono ?_ (fun _ _ h => h)
  rintro m' ⟨junk, acc', c', hj, rfl⟩
  have hpre : post = pre ++ post.drop pre.length := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < pre.length
    · rw [List.getElem?_append_left hk, hpo k (fun hm => by have := hids k hm; omega), List.getElem?_append_left hk]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop, show pre.length + (k - pre.length) = k by omega]
  have hcs' : (post.drop pre.length).length = addrs.length := by rw [List.length_drop, hpl, List.length_append, hCs]; omega
  have ha1 : addrs[0]? = some ax := by
    rw [List.getElem?_eq_getElem h0l]
    rw [cellPtrs_getElem? _ _ 0 _ (List.getElem?_eq_getElem h0l)] at hps
    simpa using hps
  have hinA : (VG.Rust.After.mk (cellPtrs pre.length addrs) (post.drop pre.length) (pre.length + (post.drop pre.length).length + 1) junk).In
      (post ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] ++ junk) := by
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only at hk hk'
      refine ⟨addrs[k], pre.length + k, cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.getElem?_drop] at hk
      rw [List.append_assoc]; exact getElem?_append_of_some hk
    · intro j
      have hq : pre.length + (post.drop pre.length).length = post.length := by rw [List.length_drop, hpl, List.length_append]; omega
      simp only [hq]
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  refine ⟨.Tuple [], [], post.drop pre.length, junk, acc', out, c', ⟨rfl, xs.eraseIdx a.toNat, _, ax, pre.length, _, (nds.eraseIdx a.toNat).map (·.1), hinA, hps, hx8, ?_, hD'.nd, ?_, ⟨nds.eraseIdx a.toNat, rfl, ?_⟩,
    fun j al hjl => .inl (hj al (List.mem_of_getElem? hjl)).1, rfl⟩, encode_unit, by rw [hcs', hcl], ?_⟩
  · rw [List.getElem?_drop, Nat.add_zero, hpo _ (fun hm => by have := hids _ hm; omega), hcell']
    have : (nds.eraseIdx a.toNat).head? = nds.head? := by
      rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eraseIdx]; simp [show 0 < a.toNat by omega]
    rw [this]
  · intro k hk
    have hk' : k ∈ nds.map (·.1) := by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
      exact List.mem_map_of_mem ((List.eraseIdx_sublist _ _).subset hn)
    have := hids k hk'
    refine .inl ⟨k - pre.length, addrs[k - pre.length]'(by omega), by simp only; omega, ?_⟩
    simp only
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (k - pre.length) = k by omega]
  · have e1 : (nds.eraseIdx a.toNat).head? = nds.head? := by
      rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eraseIdx]; simp [show 0 < a.toNat by omega]
    have e : (nds.eraseIdx a.toNat).head?.toList.map (·.1) ++ nodesAt (nds.eraseIdx a.toNat) [] = nds.head?.toList.map (·.1) := by rw [e1]; simp [nodesAt]
    show RcChainAt cfg _ _ _ _ _ (_ ++ _) _
    rw [e]
    exact chain_of_dll (hD'.congr fun n hn => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
      have := hD'.lt hi
      rw [List.append_assoc, List.getElem?_append_left this]) fun i hi => hxs i ((List.eraseIdx_sublist _ _).subset hi)
  · simp only [entryReturned, cellAlign_unit]
    rw [← hpre, ← hpl]
    congr 1
    simp

end MiniRust.VGTest.HS0070

namespace MiniRust.VGTest.HS0070
open MiniRust MiniRust.Library MiniRust.Entry

/-- `Option<Rc<RefCell<Node2>>>`, as the type of `x` points to it. -/
abbrev ptX : PointeeInfo := { layout := .Sized 8 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

/-- The specification half, for any program with the bodies and the entry facts. -/
theorem correct_of (prog : Program) (ns : Delete.Names)
    (hE : ∀ o gp fp vp, (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → Env o prog gp fp vp ns)
    (hF : EntryFacts prog HS0070Entry.tt.entry (Delete.translation_delete ns) unit_type [(⟨1⟩, .Ptr (.Ref .Immutable ptX)), (⟨2⟩, .Int ⟨.Signed, 8⟩)]) :
    (HS0070Entry.impl prog).Correct := by
  rintro ⟨x, a⟩ ⟨n, ⟨l, hl, rfl⟩, hna, h0⟩ hadm
  obtain rfl := QShield.eq_mkList_of_asList hl
  obtain ⟨h1, h2⟩ := HS0070Entry.fits_list prog hadm
  refine HS0070Entry.total prog (m := .Immutable) (pt := ptX) rfl rfl hF l h1 a h2 _
    ((delete_entry prog _ hE rfl rfl l h1 a h2 h0 hna).mono ?_)
  rintro ps v cells k junk ⟨hv, ys, A, b, kc, bs, ids, g1, g2, g3, g4, g5, g6, g7, g8, rfl⟩
  refine ⟨hv, _, A, b, kc, bs, ids, g1, g2, g3, g4, g5, g6, g7, g8, (), (QShield.mkList (l.eraseIdx a.toNat), a), rfl, ?_, ?_, ?_⟩
  · exact Problems.HS0070.problem.args.ofVals_toVals (QShield.mkList (l.eraseIdx a.toNat), a)
  · intro k p hk hm _ _
    match k with
    | 0 => cases hk; cases hm
    | 1 => rfl
    | k + 2 => simp [Problems.HS0070.problem] at hk
  · rintro n ⟨⟨l', hl', rfl⟩, -, -⟩
    obtain rfl : l = l' := by simpa using hl'
    exact ⟨_, QShield.asList_mkList _, by rw [List.length_eraseIdx]; split <;> omega⟩

end MiniRust.VGTest.HS0070

namespace MiniRust.VGTest.HS0070
open MiniRust MiniRust.Library

-- The translation as `minimize` produced it, and the bundles it matches.
minirust_program program from "program.json"
minirust_generic_library_in program from "program.json" fn 3 is Delete
minirust_generic_library_in program from "program.json" fn 4 is OptRcAsRef
minirust_generic_library_in program from "program.json" fn 5 is OptRcUnwrapRef
minirust_generic_library_in program from "program.json" fn 6 is RcDeref
minirust_generic_library_in program from "program.json" fn 7 is RefCellBorrow
minirust_generic_library_in program from "program.json" fn 8 is RefDeref
minirust_generic_library_in program from "program.json" fn 9 is OptRcClone
minirust_generic_library_in program from "program.json" fn 10 is RefDrop
minirust_generic_library_in program from "program.json" fn 11 is RcDowngrade
minirust_generic_library_in program from "program.json" fn 12 is RefCellBorrowMut
minirust_generic_library_in program from "program.json" fn 13 is RefMutDeref
minirust_generic_library_in program from "program.json" fn 14 is OptWeakDrop
minirust_generic_library_in program from "program.json" fn 15 is RefMutDrop
minirust_generic_library_in program from "program.json" fn 16 is DropOptRc
minirust_generic_library_in program from "program.json" fn 17 is DropRc
minirust_generic_library_in program from "program.json" fn 114 is DropFields2

/-- **What `delete`'s proof needs holds in the translation**: the library's bundles, matched by the kernel above. -/
theorem env (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) : Env o program gp fp vp program.Delete_names := by
  have bO := program.DropOptRc_body; have bW := program.OptWeakDrop_body
  have pO := DropOptRc.ptrs_of_fns bO hfn; have pW := OptWeakDrop.ptrs_of_fns bW hfn
  have hS : RcSizes 24 32 48 := by constructor <;> decide
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _,
      { bD := program.RcDeref_body, pD := RcDeref.ptrs_of_fns program.RcDeref_body hfn, eD := rfl
        bC := program.OptRcClone_body, pC := OptRcClone.ptrs_of_fns program.OptRcClone_body hfn, eC := rfl
        bB := program.RefCellBorrow_body, pB := RefCellBorrow.ptrs_of_fns program.RefCellBorrow_body hfn, eB := rfl
        bE := program.RefDeref_body, pE := RefDeref.ptrs_of_fns program.RefDeref_body hfn, eE := rfl
        bR := program.RefDrop_body, pR := RefDrop.ptrs_of_fns program.RefDrop_body hfn, eR := rfl
        bM := program.RefCellBorrowMut_body, pM := RefCellBorrowMut.ptrs_of_fns program.RefCellBorrowMut_body hfn, eM := rfl
        bF := program.RefMutDeref_body, pF := RefMutDeref.ptrs_of_fns program.RefMutDeref_body hfn, eF := rfl
        bS := program.RefMutDrop_body, pS := RefMutDrop.ptrs_of_fns program.RefMutDrop_body hfn, eS := rfl
        bA := program.OptRcAsRef_body, pA := OptRcAsRef.ptrs_of_fns program.OptRcAsRef_body hfn, eA := rfl
        bU := program.OptRcUnwrapRef_body, pU := OptRcUnwrapRef.ptrs_of_fns program.OptRcUnwrapRef_body hfn, eU := rfl
        bG := program.RcDowngrade_body, pG := RcDowngrade.ptrs_of_fns program.RcDowngrade_body hfn, eG := rfl }⟩,
    program.Delete_body, Delete.ptrs_of_fns program.Delete_body hfn, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨program.DropRc_names.ptr_drop_in_place, rcGlue (fo := links) (nW := program.Delete_names.ptr_drop_in_place_14) program.DropRc_body (DropRc.ptrs_of_fns program.DropRc_body hfn) bO pO rfl hS (by decide) ?_ ?_⟩
    · intro kn an pre post han h
      exact valueGlue2 (ns := program.DropFields2_names) program.DropFields2_body (DropFields2.ptrs_of_fns program.DropFields2_body hfn) ⟨by decide, by decide, ⟨_, rfl⟩⟩ ⟨by decide, by decide, ⟨_, rfl⟩⟩ hS (by decide) (by decide) rfl rfl kn an pre post han h
    · intro _
      exact ⟨program.OptWeakDrop_names, _, _, _, rfl, bW, pW, by constructor <;> decide⟩
  · exact ⟨_, _, _, bO.ptr_drop_in_place⟩
  · exact pO.ptr_drop_in_place
  · exact ⟨_, _, _, bW.ptr_drop_in_place⟩
  · exact pW.ptr_drop_in_place
end MiniRust.VGTest.HS0070

namespace MiniRust.VGTest.HS0070
open MiniRust MiniRust.Library MiniRust.Entry
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The program's facts the entry lemma needs (computations). -/
theorem facts : EntryFacts program HS0070Entry.tt.entry (Delete.translation_delete program.Delete_names) unit_type
    [(⟨1⟩, .Ptr (.Ref .Immutable ptX)), (⟨2⟩, .Int ⟨.Signed, 8⟩)] := by
  refine ⟨by rfl, by decide, by decide, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [check_abi_compatibility, unit_type]

/-- **HS-0070**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : (HS0070Entry.impl program).Correct := correct_of program _ env facts

end MiniRust.VGTest.HS0070
#print axioms MiniRust.VGTest.HS0070.correct
