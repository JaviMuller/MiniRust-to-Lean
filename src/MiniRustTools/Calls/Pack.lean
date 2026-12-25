import MiniRustTools.Calls.Lookup

/-!
# `minirust_pack`: dead allocations as one variable

A long execution leaves many dead allocations in the memory, and the executor visits every allocation that is written out in every step. This
tactic replaces each run of them with a variable, as `minirust_call` has the allocations of a callee.
-/

namespace MiniRust
open Lean Elab Tactic Meta

theorem Allocation.dead_cons (d : Array (AbstractByte BasicProvenance)) (ad : Address) (al : Align) (ex : Unit) {l : List Allocation}
    (h : ∀ b ∈ l, b.live = false ∧ b.kind = .Stack) : ∀ b ∈ (⟨d, ad, al, .Stack, false, ex⟩ : Allocation) :: l, b.live = false ∧ b.kind = .Stack := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨rfl, rfl⟩
  · exact h b hb

theorem Allocation.dead_nil : ∀ b ∈ ([] : List Allocation), b.live = false ∧ b.kind = .Stack := fun _ h => absurd h List.not_mem_nil

/-- The parts of a list built with `++` and `::`: single elements and other lists. -/
partial def listParts (e : Expr) (acc : Array (Bool × Expr)) : Array (Bool × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HAppend.hAppend 6 then listParts (e.getArg! 5) (listParts (e.getArg! 4) acc)
  else if e.isAppOfArity ``List.append 3 then listParts (e.getArg! 2) (listParts (e.getArg! 1) acc)
  else if e.isAppOfArity ``List.cons 3 then listParts (e.getArg! 2) (acc.push (true, e.getArg! 1))
  else if e.isAppOfArity ``List.nil 1 then acc
  else acc.push (false, e)

/-- A stack allocation whose storage is dead. -/
def isDeadCell (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOf ``Allocation.mk && e.getAppArgs.any (·.isConstOf ``Bool.false) && e.getAppArgs.any (·.isConstOf ``AllocationKind.Stack)

/-- The list that `e` is without the writes to its elements. -/
partial def unsetList (e : Expr) : Expr := if e.isAppOfArity ``List.set 4 then unsetList (e.getArg! 1) else e

/-- The list `e` with `cs[k]`, `cs[k + 1]`, … for its written elements, in the same nesting. -/
partial def layList (cs : Array Expr) (e : Expr) (k : Nat) : Expr × Nat :=
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let (a, k) := layList cs (e.getArg! 4) k
    let (b, k) := layList cs (e.getArg! 5) k
    (mkAppN e.getAppFn ((e.getAppArgs.set! 4 a).set! 5 b), k)
  else if e.isAppOfArity ``List.cons 3 && k < cs.size then
    let (b, k') := layList cs (e.getArg! 2) (k + 1)
    (mkAppN e.getAppFn ((e.getAppArgs.set! 1 cs[k]!).set! 2 b), k')
  else (e, k)

/-- An index `base + t`: the number in `t` and its other summands. -/
partial def indexParts (t : Expr) (acc : Nat × Array Expr) : Nat × Array Expr :=
  let t := t.consumeMData
  if t.isAppOfArity ``HAdd.hAdd 6 then indexParts (t.getArg! 5) (indexParts (t.getArg! 4) acc)
  else match t.nat? with
    | some n => (acc.1 + n, acc.2)
    | none => (acc.1, acc.2.push t)

/-- `minirust_pack`: each run of two or more dead stack allocations written out in the memory behind its first part
becomes a variable with the hypothesis that its allocations are dead, like the allocations of a callee after `minirust_call`; the indices of the
allocations behind it get its length. The executor visits every written allocation in every step, and after a long execution most of them are dead. -/
elab "minirust_pack" : tactic => liftMetaTactic1 fun g => g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arr := tgt.find? fun e => e.isAppOf ``AllocList.ofArray && !e.hasLooseBVars | throwError "no memory in the goal"
  let some lst := arr.find? fun e => e.isAppOfArity ``List.toArray 2 && (e.getArg! 0).isAppOf ``Allocation | throwError "the memory is no list"
  let lst := lst.appArg!
  let alloc := (← whnf (← inferType lst)).appArg!
  let parts := listParts lst #[]
  let some (false, base) := parts[0]? | throwError "the memory has no first part"
  let baseLen ← mkAppM ``List.length #[unsetList base]
  -- the parts behind it: runs of written allocations (dead or not, how many are written before, the allocations), and lists that are variables
  let mut segs : Array (Sum (Bool × Nat × Array Expr) Expr) := #[]
  let mut written := 0
  for (cell, e) in parts.extract 1 parts.size do
    if !cell then segs := segs.push (.inr e) else
      let d := isDeadCell e
      segs := match segs.back? with
        | some (.inl (d', o, es)) => if d == d' then segs.pop.push (.inl (d, o, es.push e)) else segs.push (.inl (d, written, #[e]))
        | _ => segs.push (.inl (d, written, #[e]))
      written := written + 1
  let runs := segs.filterMap fun | .inl r => some r | .inr _ => none
  let packed := runs.filter fun (d, _, es) => d && es.size ≥ 2
  if packed.isEmpty then return g
  let app (a b : Expr) := mkAppM ``HAppend.hAppend #[a, b]
  -- the memory with the lists `js` in place of the packed runs, and with the allocations `f`
  let build (js : Array Expr) (f : Nat → Expr → Expr) : MetaM Expr := do
    let mut ls : Array Expr := #[]
    let mut k := 0
    for s in segs do
      match s with
      | .inr e => ls := ls.push e
      | .inl (d, o, es) =>
        if d && es.size ≥ 2 then
          ls := ls.push js[k]!
          k := k + 1
        else ls := ls.push (← mkListLit alloc (es.mapIdx fun j e => f (o + j) e).toList)
    let mut r := ls.back!
    for s in ls.pop.reverse do r ← app s r
    app base r
  -- the indices
  let mut idx : Array (Expr × Nat × Array Expr) := #[]
  let isIdx (e : Expr) : Bool := e.isAppOfArity ``HAdd.hAdd 6 && !e.hasLooseBVars && (e.getArg! 4) == baseLen
  let mut st : Std.HashSet Expr := {}
  let mut todo : Array Expr := #[tgt]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if st.contains e then continue
    st := st.insert e
    if isIdx e then
      let (c, atoms) := indexParts (e.getArg! 5) (0, #[])
      idx := idx.push (e, c, atoms)
    else match e with
      | .app f a => todo := (todo.push f).push a
      | .lam _ t b _ => todo := (todo.push t).push b
      | .forallE _ t b _ => todo := (todo.push t).push b
      | .letE _ t v b _ => todo := ((todo.push t).push v).push b
      | .mdata _ b => todo := todo.push b
      | .proj _ _ b => todo := todo.push b
      | _ => pure ()
  -- those behind a packed run, and not in one
  idx := idx.filter fun (_, c, _) => packed.any (fun (_, o, es) => o + es.size ≤ c) && !packed.any fun (_, o, es) => o ≤ c && c < o + es.size
  let nat := mkConst ``Nat
  let newIdx (lens : Array Expr) (c : Nat) (atoms : Array Expr) : MetaM Expr := do
    let mut r : Option Expr := none
    let mut c' := c
    let mut summ : Array Expr := #[]
    for (_, o, es) in packed, l in lens do
      if o + es.size ≤ c then
        summ := summ.push l
        c' := c' - es.size
    summ := summ ++ atoms
    if c' != 0 || summ.isEmpty then summ := summ.push (mkNatLit c')
    for s in summ.reverse do r := some (← match r with | none => pure s | some t => mkAppM ``HAdd.hAdd #[s, t])
    mkAppM ``HAdd.hAdd #[baseLen, r.get!]
  let lists ← packed.mapM fun (_, _, es) => mkListLit alloc es.toList
  -- the memory's equation, over variables for the allocations
  let cells := (runs.map (·.2.2)).flatten
  let listTy ← inferType lst
  let memEq ← do
    let decls := cells.mapIdx fun j _ => (Name.mkSimple s!"c{j}", fun (_ : Array Expr) => (pure alloc : MetaM Expr))
    withLocalDeclsD decls fun cs => do
      -- the same memory with variables, in its own nesting
      let l := (layList cs lst 0).1
      let js ← packed.mapM fun (_, o, es) => mkListLit alloc (cs.extract o (o + es.size)).toList
      let l' ← build js fun j _ => cs[j]!
      let mv ← mkFreshExprSyntheticOpaqueMVar (← mkEq l l')
      let left ← Lean.Elab.Tactic.run mv.mvarId! (Lean.Elab.Tactic.evalTactic (← `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append])))|>.run'
      unless left.isEmpty do throwError "minirust_pack: the memory's equation"
      mkLambdaFVars cs (← instantiateMVars mv)
  let memEq := mkAppN memEq cells
  let idxEq ← idx.mapM fun (e, c, atoms) => do
    let decls := packed.mapIdx fun j _ => (Name.mkSimple s!"l{j}", fun (_ : Array Expr) => (pure nat : MetaM Expr))
    withLocalDeclsD decls fun ls => do
      let hyps ← (packed.zip ls).mapM fun ((_, _, es), l) => mkEq l (mkNatLit es.size)
      withLocalDeclsD (hyps.mapIdx fun j h => (Name.mkSimple s!"h{j}", fun _ => pure h)) fun hs => do
        let mv ← mkFreshExprSyntheticOpaqueMVar (← mkEq e (← newIdx ls c atoms))
        let facts ← (← getLCtx).foldlM (init := #[]) fun a d => do
          if d.isImplementationDetail || hs.contains d.toExpr then return a
          if ← isProp d.type then return a.push d.fvarId else return a
        let g' ← mv.mvarId!.tryClearMany facts
        let left ← Lean.Elab.Tactic.run g' (Lean.Elab.Tactic.evalTactic (← `(tactic| omega))) |>.run'
        unless left.isEmpty do throwError "minirust_pack: an index"
        let p ← mkLambdaFVars (ls ++ hs) (← instantiateMVars mv)
        let vals ← lists.mapM fun l => mkAppM ``List.length #[l]
        let rfls ← (packed.zip vals).mapM fun ((_, _, es), v) => do mkExpectedTypeHint (← mkEqRefl (mkNatLit es.size)) (← mkEq v (mkNatLit es.size))
        return (mkAppN p (vals ++ rfls)).headBeta
  -- the goal as a function of the memory and the indices
  let motive ← withLocalDeclD `mem listTy fun m =>
    withLocalDeclsD (idx.mapIdx fun j _ => (Name.mkSimple s!"i{j}", fun (_ : Array Expr) => (pure nat : MetaM Expr))) fun xs => do
      let tab : Std.HashMap Expr Expr := (idx.zip xs).foldl (fun t ((e, _, _), x) => t.insert e x) {}
      let body := tgt.replace fun e => if e == lst then some m else tab[e]?
      mkLambdaFVars (#[m] ++ xs) body
  let mut eq ← mkEqRefl motive
  for p in #[memEq] ++ idxEq do eq ← mkCongr eq p
  let deadTy ← inferType (mkConst ``Allocation.dead_nil)
  let deadOf (l : Expr) := deadTy.replace fun e => if e.isAppOf ``List.nil then some l else none
  let rec decls (k : Nat) (js : Array Expr) (all : Array Expr) (fin : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
    if k = 0 then fin js all else
      withLocalDeclD (← mkFreshUserName `junk) listTy fun j => do
        withLocalDeclD (← mkFreshUserName `hd) (deadOf j) fun h => decls (k - 1) (js.push j) (all.push j |>.push h) fin
  let newTy ← decls packed.size #[] #[] fun js all => do
    let lens ← js.mapM fun j => mkAppM ``List.length #[j]
    let m ← build js fun _ e => e
    let is ← idx.mapM fun (_, c, atoms) => newIdx lens c atoms
    mkForallFVars all (mkAppN motive (#[m] ++ is)).headBeta
  let ng ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
  let mut args : Array Expr := #[]
  for (_, _, es) in packed, l in lists do
    let mut p := mkConst ``Allocation.dead_nil
    for e in es.reverse do
      let atoms := e.consumeMData.getAppArgs
      p ← mkAppM ``Allocation.dead_cons #[atoms[2]!, atoms[3]!, atoms[4]!, atoms[7]!, p]
    args := (args.push l).push p
  let body ← mkExpectedTypeHint (mkAppN ng args) (← inferType eq).appArg!
  g.assign (← mkExpectedTypeHint (← mkEqMPR eq body) tgt)
  return (← ng.mvarId!.introNP (2 * packed.size)).2

end MiniRust
