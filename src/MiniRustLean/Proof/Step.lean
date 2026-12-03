import MiniRustLean.Proof.Exec
import MiniRustLean.Proof.Unfold

/-!
# The fixed part of a machine step, proved once (plan step 4.2)

`Machine.step` begins with work that is the same for every statement: the deadlock check, the
data-race reset, the choice of the active thread (an oracle `pick`), the lookup of the current
frame and block; and it ends with the data-race check. Symbolic execution used to unfold all of
it on every step. `step_run'_single` does it once and for all for a machine with one enabled
thread (every program without `spawn`): `step` is "the oracle answers `0`, then `stepBody`",
where `stepBody` is literally the rest of `step` (the statement or terminator, then the
data-race check).

Measured on step 3 of `print42` (one process, same goal): 18.5 s with the old `simp` call,
6.9 s after rewriting with this lemma first, 1.5 s together with `simp only` (4.1).
-/

namespace MiniRust
variable {M : Type} [Memory M]
open Machine

/-- The part of `Machine.step` after the active frame is known: the statement or terminator, then
the data-race check against the previous step. -/
def stepBody (f : StackFrame M) (b : BasicBlock) (prev : List ThreadId × List Access) :
    MachineM M Unit := do
  if f.next_stmt == b.statements.length then
    eval_terminator b.terminator
  else
    let stmt ← unwrapOr "statement index out of range" b.statements[f.next_stmt]?
    eval_statement stmt
    tryMutateCurFrame fun frame => pure ((), { frame with next_stmt := frame.next_stmt + 1 })
  let m ← get
  liftResult (m.mem.check_data_races m.active_thread prev)

attribute [minirust_unfold] stepBody

/-- **`Machine.step` with one thread**: the deadlock check, the data-race reset, the thread
choice (the oracle must answer `0`), the frame and block lookup are done once and for all. -/
theorem step_run'_single (o : Oracle) (m : Machine M) (t : Thread M) (f : StackFrame M)
    (rest : List (StackFrame M)) (b : BasicBlock)
    (hth : m.threads = [t]) (hen : t.state = .Enabled) (hst : t.stack = f :: rest)
    (hact : m.active_thread = 0) (hb : f.func.blocks.get? f.next_block = some b) :
    Machine.step.run' o m =
      let m1 : Machine M := { m with mem := m.mem.reset_accesses.2, choices := m.choices + 1 }
      let x := o.pick m.choices { start := 0, «end» := 1, divisor := 1 } 0 (fun id =>
        if id < 0 then false else
        match m.threads[id.toNat]? with
        | some thread => thread.state == .Enabled
        | none => false)
      if x = 0 then (stepBody f b (m.synchronized_threads ++ [0], m.mem.accesses)).run' o m1
      else (.error (.noBehavior s!"oracle answer {x} is not a valid choice"), m1) := by
  have hlen : m.threads.length = 1 := by simp [hth]
  have hany : m.threads.any (fun t => t.state == .Enabled) = true := by simp [hth, hen]
  have hp : (fun id : Int => if id < 0 then false else
      match m.threads[id.toNat]? with
      | some thread => thread.state == .Enabled
      | none => false) 0 = true := by simp [hth, hen]
  simp only [Machine.step, MachineM.run'_bind, MachineM.run'_get, MachineM.bindK_ok, hany,
    Bool.not_true, Bool.false_eq_true, ite_false, reset_data_race_tracking, MachineM.run'_set,
    MachineM.run'_pure, ConcurrentMemory.reset_accesses, hlen, hact]
  rw [show ((1 : Nat) : Int) = 1 from rfl, show (((0 + 1) % 1 : Nat) : Int) = 0 from rfl,
    MachineM.run'_pick_zero]
  dsimp only
  rw [MachineM.bindK_ite]
  refine ite_congr (propext (and_iff_left_of_imp (fun _ => by simp [hth, hen])))
    (fun _ => ?_) (fun _ => rfl)
  simp only [MachineM.bindK_ok, MachineM.run'_modify, MachineM.run'_bind, getCurFrame,
    MachineM.run'_get, MachineM.run'_liftResult, curFrame, activeThread, Thread.curFrame, hth, hst,
    hb, unwrapOr, stepBody, Int.toNat_zero, List.getElem?_cons_zero, MachineM.run'_pure, hact]
  simp only [pure_bind, hst, MachineM.bindK_ok, MachineM.run'_pure, hb, except_pure, except_bind_ok]

/-! ## Statements whose cost is in their lookups (plan step 4.2, per-statement lemmas)

`simp` spends most of a `StorageLive`/`StorageDead` step on the local's lookups, its layout and
the error branches they create (a fresh `StorageLive` in `print42`: 5.1 s, of which the allocation
itself is 0.2 s). These lemmas do the lookups once and for all: the step is the memory operation,
then the frame update, the next-statement update and the data-race check, all left as they are
in `stepBody`. Their side conditions are lookups in the concrete frame, proved by `rfl` in
`minirust_exec`. Measured on the same step: 5.1 s → 0.29 s, same resulting goal. -/

/-- The statement after the active frame's statement `stmt`: the frame update, the next-statement
update and the data-race check of `stepBody`. -/
abbrev afterStmt (f' : StackFrame M) (prev : List ThreadId × List Access) : MachineM M Unit :=
  setCurFrame f' *>
    tryMutateCurFrame (fun frame => pure ((), { frame with next_stmt := frame.next_stmt + 1 })) *>
    (do let m ← get; liftResult (m.mem.check_data_races m.active_thread prev))

theorem bindK_bindK {α β γ : Type} (r : Except Outcome α × (Machine M))
    (k₁ : α → Machine M → Except Outcome β × (Machine M)) (k₂ : β → Machine M → Except Outcome γ × (Machine M)) :
    MachineM.bindK (MachineM.bindK r k₁) k₂ = MachineM.bindK r (fun a m' => MachineM.bindK (k₁ a m') k₂) := by
  rcases r with ⟨_ | _, _⟩ <;> rfl

theorem next_stmt_lt {f : StackFrame M} {b : BasicBlock} {s : Statement}
    (hs : b.statements[f.next_stmt]? = some s) : (f.next_stmt == b.statements.length) = false := by
  rcases List.getElem?_eq_some_iff.mp hs with ⟨h, _⟩
  simp only [beq_eq_false_iff_ne, ne_eq]; omega

/-- `StorageLive` of a local that is not live: allocate its storage. -/
theorem stepBody_storageLive_fresh (o : Oracle) (m : Machine M) (t : Thread M) (f : StackFrame M)
    (rest : List (StackFrame M)) (b : BasicBlock) (prev : List ThreadId × List Access) (l : LocalName)
    (ty : Ty) (sz : Size) (al : Align)
    (hth : m.threads = [t]) (hst : t.stack = f :: rest) (hact : m.active_thread = 0)
    (hs : b.statements[f.next_stmt]? = some (.StorageLive l))
    (hdead : f.locals.get? l = none) (hty : f.func.locals.get? l = some ty)
    (hl : ty.layout T = .Sized sz al) :
    (stepBody f b prev).run' o m =
      MachineM.bindK ((memAllocate .Stack sz al).run' o m) (fun ptr m' =>
        (afterStmt { f with locals := f.locals.insert l ptr } prev).run' o m') := by
  simp only [stepBody, next_stmt_lt hs, hs, Bool.false_eq_true, ite_false, unwrapOr,
    eval_statement, tryMutateCurFrame, getCurFrame, curFrame, activeThread, Thread.curFrame, hth,
    hst, hact, storage_live, storage_dead, hdead, hty, Ty.expectSize, Ty.expectAlign, hl,
    LayoutStrategy.size?, LayoutStrategy.align?, MachineM.run'_liftResult, bind_assoc, pure_bind,
    except_pure, except_bind_ok, List.getElem?_cons_zero, seqRight_eq_bind, MachineM.run'_bind,
    MachineM.run'_get, MachineM.bindK_ok, MachineM.run'_pure, afterStmt, bindK_bindK]

/-- `StorageLive` of a live local: deallocate the old storage, then allocate. -/
theorem stepBody_storageLive_live (o : Oracle) (m : Machine M) (t : Thread M) (f : StackFrame M)
    (rest : List (StackFrame M)) (b : BasicBlock) (prev : List ThreadId × List Access) (l : LocalName)
    (ty : Ty) (sz : Size) (al : Align) (ptr : TPtr M)
    (hth : m.threads = [t]) (hst : t.stack = f :: rest) (hact : m.active_thread = 0)
    (hs : b.statements[f.next_stmt]? = some (.StorageLive l))
    (hlive : f.locals.get? l = some ptr) (hty : f.func.locals.get? l = some ty)
    (hl : ty.layout T = .Sized sz al) :
    (stepBody f b prev).run' o m =
      MachineM.bindK ((memDeallocate ptr .Stack sz al).run' o m) (fun _ m' =>
        MachineM.bindK ((memAllocate .Stack sz al).run' o m') (fun ptr' m'' =>
          (afterStmt { f with locals := (f.locals.remove l).insert l ptr' } prev).run' o m'')) := by
  simp only [stepBody, next_stmt_lt hs, hs, Bool.false_eq_true, ite_false, unwrapOr,
    eval_statement, tryMutateCurFrame, getCurFrame, curFrame, activeThread, Thread.curFrame, hth,
    hst, hact, storage_live, storage_dead, hlive, hty, Ty.expectSize, Ty.expectAlign, hl,
    LayoutStrategy.size?, LayoutStrategy.align?, MachineM.run'_liftResult, bind_assoc, pure_bind,
    except_pure, except_bind_ok, List.getElem?_cons_zero, seqRight_eq_bind, MachineM.run'_bind,
    MachineM.run'_get, MachineM.bindK_ok, MachineM.run'_pure, afterStmt, bindK_bindK]

/-- `StorageDead` of a live local: deallocate its storage. -/
theorem stepBody_storageDead_live (o : Oracle) (m : Machine M) (t : Thread M) (f : StackFrame M)
    (rest : List (StackFrame M)) (b : BasicBlock) (prev : List ThreadId × List Access) (l : LocalName)
    (ty : Ty) (sz : Size) (al : Align) (ptr : TPtr M)
    (hth : m.threads = [t]) (hst : t.stack = f :: rest) (hact : m.active_thread = 0)
    (hs : b.statements[f.next_stmt]? = some (.StorageDead l))
    (hlive : f.locals.get? l = some ptr) (hty : f.func.locals.get? l = some ty)
    (hl : ty.layout T = .Sized sz al) :
    (stepBody f b prev).run' o m =
      MachineM.bindK ((memDeallocate ptr .Stack sz al).run' o m) (fun _ m' =>
        (afterStmt { f with locals := f.locals.remove l } prev).run' o m') := by
  simp only [stepBody, next_stmt_lt hs, hs, Bool.false_eq_true, ite_false, unwrapOr,
    eval_statement, tryMutateCurFrame, getCurFrame, curFrame, activeThread, Thread.curFrame, hth,
    hst, hact, storage_dead, hlive, hty, Ty.expectSize, Ty.expectAlign, hl,
    LayoutStrategy.size?, LayoutStrategy.align?, MachineM.run'_liftResult, bind_assoc, pure_bind,
    except_pure, except_bind_ok, List.getElem?_cons_zero, seqRight_eq_bind, MachineM.run'_bind,
    MachineM.run'_get, MachineM.bindK_ok, MachineM.run'_pure, afterStmt, bindK_bindK]

/-- `StorageDead` of a local that is not live: only the frame bookkeeping. -/
theorem stepBody_storageDead_dead (o : Oracle) (m : Machine M) (t : Thread M) (f : StackFrame M)
    (rest : List (StackFrame M)) (b : BasicBlock) (prev : List ThreadId × List Access) (l : LocalName)
    (ty : Ty) (sz : Size) (al : Align)
    (hth : m.threads = [t]) (hst : t.stack = f :: rest) (hact : m.active_thread = 0)
    (hs : b.statements[f.next_stmt]? = some (.StorageDead l))
    (hdead : f.locals.get? l = none) (hty : f.func.locals.get? l = some ty)
    (hl : ty.layout T = .Sized sz al) :
    (stepBody f b prev).run' o m = (afterStmt f prev).run' o m := by
  simp only [stepBody, next_stmt_lt hs, hs, Bool.false_eq_true, ite_false, unwrapOr,
    eval_statement, tryMutateCurFrame, getCurFrame, curFrame, activeThread, Thread.curFrame, hth,
    hst, hact, storage_dead, hdead, hty, Ty.expectSize, Ty.expectAlign, hl,
    LayoutStrategy.size?, LayoutStrategy.align?, MachineM.run'_liftResult, bind_assoc, pure_bind,
    except_pure, except_bind_ok, List.getElem?_cons_zero, seqRight_eq_bind, MachineM.run'_bind,
    MachineM.run'_get, MachineM.bindK_ok, MachineM.run'_pure, afterStmt, bindK_bindK]

/-- **Any statement** (the fallback when no statement-specific lemma applies): the statement's
evaluation, then `next_stmt + 1` and the data-race check. Skips the statement lookup and the
dispatch of `stepBody`. -/
theorem stepBody_stmt (o : Oracle) (m : Machine M) (f : StackFrame M) (b : BasicBlock)
    (prev : List ThreadId × List Access) (s : Statement)
    (hs : b.statements[f.next_stmt]? = some s) :
    (stepBody f b prev).run' o m =
      MachineM.bindK ((eval_statement s).run' o m) (fun _ m' =>
        (tryMutateCurFrame (fun frame => pure ((), { frame with next_stmt := frame.next_stmt + 1 })) *>
          (do let m ← get; liftResult (m.mem.check_data_races m.active_thread prev))).run' o m') := by
  simp only [stepBody, next_stmt_lt hs, hs, Bool.false_eq_true, ite_false, unwrapOr, bind_assoc,
    pure_bind, seqRight_eq_bind, MachineM.run'_bind, bindK_bindK]

/-- **The terminator** (the frame is past the block's last statement): its evaluation, then the
data-race check. Skips `stepBody`'s dispatch. -/
theorem stepBody_terminator (o : Oracle) (m : Machine M) (f : StackFrame M) (b : BasicBlock)
    (prev : List ThreadId × List Access) (hend : (f.next_stmt == b.statements.length) = true) :
    (stepBody f b prev).run' o m =
      MachineM.bindK ((eval_terminator b.terminator).run' o m) (fun _ m' =>
        (do let m ← get; liftResult (m.mem.check_data_races m.active_thread prev) : MachineM M Unit).run' o m') := by
  simp only [stepBody, hend, ite_true, MachineM.run'_bind, bindK_bindK]

end MiniRust
