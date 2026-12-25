import MiniRustCore.Logic.Total
import MiniRustCore.Equations.SimpSet

/-!
# Function summaries: prove a callee once, use it at every call

A **summary** of a function `f` is a `Leads` from every machine in which `f` was just called (the
`Call` step has pushed its frame and stored its arguments) up to the machine in which `f` has
returned to its caller:

```lean
theorem f_summary … : ∀ pre k r raddr … , pre.length = k → RetSlot pre r raddr size align → … →
    Leads o (CallExit prog gp fp vp pre r raddr align (bytes of the result) cf callers nb out)
      (fun _ _ => False)
      (soloMachine prog gp fp vp (pre ++ [entry allocations of f]) acc (f's fresh frame :: cf :: callers) out c)
```

Everything that belongs to the callers is a variable: their allocations `pre`, their frames
`cf :: callers`, the oracle's choice counter `c`, the output so far. So the summary is proved
once, by symbolic execution of `f`'s body with that context symbolic, and holds at every call:
from `main`, from another function, from `f` itself (a recursive call, by induction). That the
callee's steps do not look at its callers' frames or allocations (the frame property) is not a
separate theorem: symbolic execution of the body would get stuck on the variables if they did.
The caller composes the summary with its own continuation by `Leads.bind` (`minirust_call`).

Scope: one thread, the basic memory model, and callees that do not stop the program
(postcondition `False`: no UB, panic or exit on the summarised inputs). The callee's own
allocations end up dead in `junk`; it may print (the summary states the new `stdout`).

* `FnAt fp n p`: function `n` is at pointer `p` in the function-pointer table `fp`, in the two forms in which a call step looks it up;
  `FnIn prog n f`: the program has `f` under the name `n`. A summary takes these facts instead of the program and its whole table, so that it
  does not depend on the order or the number of functions.
* `soloMachine`: the machine shape of every state of a summary.
* `RetSlot pre r addr size align`: the caller's return place is allocation `r` of `pre`, a live
  stack allocation of `size` bytes at `addr` (it may hold anything).
* `CallExit`: the machine after the callee returned: the return place holds the result, the
  callee's allocations (`junk`) are dead, the caller continues in block `nb`.

The tactics that use them are in `MiniRustCore/Step/Call.lean`.
-/

namespace MiniRust

-- Lookups and updates of the caller's allocations below the callee's (`pre ++ callee's`).
attribute [minirust_simps] List.getElem_append_left List.getElem?_append_left List.set_append_left
  List.forall_mem_append List.forall_mem_cons

/-- The machine of a single-threaded program after initialisation: one thread running `stack`,
the allocations `allocs`, the last step's memory `accesses`, `stdout` and the oracle's choice
counter. The program's function, global and vtable pointers do not change after `Machine.init`. -/
def soloMachine (prog : Program) (global_ptrs : Map GlobalName (ThinPointer BasicProvenance))
    (fn_ptrs : Map FnName (ThinPointer BasicProvenance))
    (vtable_ptrs : Map VTableName (ThinPointer BasicProvenance)) (allocs : List Allocation)
    (accesses : List Access) (stack : List (StackFrame BasicMemory)) (stdout : String)
    (choices : Nat) : Machine BasicMemory :=
  { prog
    mem := { memory := { allocations := AllocList.ofArray (List.toArray allocs) }, accesses }
    intptrcast := { exposed := [] }
    threads := [{ stack, state := .Enabled, unwind_payloads := [] }]
    active_thread := 0
    synchronized_threads := []
    locks := []
    global_ptrs
    fn_ptrs
    vtable_ptrs
    stdout
    stderr := ""
    choices }

/-- Allocation `r` of `pre` is a live stack allocation of `size` bytes at `addr`, aligned to
`align`: the caller's return place (its contents do not matter, the callee overwrites them). -/
def RetSlot (pre : List Allocation) (r : Nat) (addr : Int) (size align : Nat) : Prop :=
  (pre[r]?).map (fun a => (a.addr, a.align, a.kind, a.live, a.data.size)) =
    some (addr, align, .Stack, true, size)

theorem RetSlot.elim {pre : List Allocation} {r : Nat} {addr : Int} {size align : Nat}
    (h : RetSlot pre r addr size align) :
    ∃ data : Array (AbstractByte BasicProvenance), data.size = size ∧ r < pre.length ∧
      pre[r]? = some ⟨data, addr, align, .Stack, true, ()⟩ := by
  unfold RetSlot at h
  rcases hr : pre[r]? with _ | ⟨d, a, al, k, l, e⟩
  · simp [hr] at h
  · simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    cases e
    exact ⟨d, rfl, (List.getElem?_eq_some_iff.mp hr).1, rfl⟩

/-- The return place as an explicit literal of `size` bytes, for symbolic execution: `r` is in
range, and both lookups of it (`pre[r]?`, `pre[r]`) give the allocation. -/
theorem RetSlot.elim_bytes {pre : List Allocation} {r : Nat} {addr : Int} {size align : Nat}
    (h : RetSlot pre r addr size align) :
    ∃ bs : List (AbstractByte BasicProvenance), bs.length = size ∧ r < pre.length ∧
      pre[r]? = some ⟨bs.toArray, addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨bs.toArray, addr, align, .Stack, true, ()⟩ := by
  obtain ⟨⟨bs⟩, hs, hr, h⟩ := h.elim
  refine ⟨bs, hs, hr, h, fun hr' => ?_⟩
  rw [List.getElem?_eq_getElem hr'] at h
  exact Option.some.inj h

/-- A 1-byte return place (`bool`, `u8`), its byte a variable. -/
theorem RetSlot.elim1 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 1 align) :
    ∃ b0, r < pre.length ∧ pre[r]? = some ⟨#[b0], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0], _, h1, h2 => exact ⟨b0, hr, h1, h2⟩

/-- A 4-byte return place (`i32`, `u32`), its bytes variables. -/
theorem RetSlot.elim4 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 4 align) :
    ∃ b0 b1 b2 b3, r < pre.length ∧ pre[r]? = some ⟨#[b0, b1, b2, b3], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0, b1, b2, b3], _, h1, h2 => exact ⟨b0, b1, b2, b3, hr, h1, h2⟩

/-- An 8-byte return place (`i64`, `u64`, `usize`, a thin pointer), its bytes variables. -/
theorem RetSlot.elim8 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 8 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _, h1, h2 => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, hr, h1, h2⟩

/-- A 16-byte return place (`Option<usize>`, a pair of words), its bytes variables. -/
theorem RetSlot.elim16 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 16 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _, h1, h2 =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hr, h1, h2⟩

/-- A 24-byte return place (`Vec<i64>`: capacity, pointer, length), its bytes variables. -/
theorem RetSlot.elim24 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 24 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23,
      r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
        b17, b18, b19, b20, b21, b22, b23], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
        b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
     b20, b21, b22, b23], _, h1, h2 =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23, hr, h1, h2⟩

/-- The machine after a callee returned to its caller `cf` (now in block `nb`): allocation `r` of
the caller's allocations `pre` (the return place) holds `bytes`, every allocation the call made
(`junk`) is dead, and the output is `stdout`. The memory accesses of the last step and the
choice counter are whatever the callee left. -/
def CallExit (prog : Program) (global_ptrs : Map GlobalName (ThinPointer BasicProvenance))
    (fn_ptrs : Map FnName (ThinPointer BasicProvenance))
    (vtable_ptrs : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation)
    (r : Nat) (raddr : Int) (align : Nat) (bytes : Array (AbstractByte BasicProvenance))
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (stdout : String) (m : Machine BasicMemory) : Prop :=
  ∃ (junk : List Allocation) (accesses : List Access) (choices : Nat),
    (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) ∧
    m = soloMachine prog global_ptrs fn_ptrs vtable_ptrs
      (pre.set r ⟨bytes, raddr, align, .Stack, true, ()⟩ ++ junk) accesses
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) stdout choices

/-- A `CallExit` whose return place holds other bytes `bs'` equal to `bs`: so that a summary's
proof can let `CallExit`'s machine fix the bytes (`refine CallExit.of_bytes ?_ ?_`, then the
machine by `rfl`), and prove the equality afterwards (by `omega` on each byte, when the stored
integer is a different expression of the same value). -/
theorem CallExit.of_bytes {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {pre : List Allocation} {r : Nat} {raddr : Int} {align : Nat} {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    {bs bs' : Array (AbstractByte BasicProvenance)}
    (h : CallExit prog gp fp vp pre r raddr align bs' cf callers nb out m) (e : bs' = bs) :
    CallExit prog gp fp vp pre r raddr align bs cf callers nb out m := e ▸ h

/-- The call rule as `minirust_call` applies it: a summary up to `R` that never stops the program,
then the caller's continuation from every `R`-machine (`Leads.bind`). -/
theorem Leads.call {o : Oracle} {I R : Machine BasicMemory → Prop}
    {Q : Outcome → Machine BasicMemory → Prop} {m : Machine BasicMemory}
    (summary : Leads o R (fun _ _ => False) m) (after : ∀ m', R m' → Leads o I Q m') :
    Leads o I Q m :=
  Leads.bind (summary.mono (fun _ h => h) (fun _ _ h => h.elim)) after

/-- The total call rule: a total summary up to `R` (its floor the callee's depth, at least the
caller's floor `d`: `hd`), then the caller's continuation above `d`. -/
theorem Reaches.call {o : Oracle} {d : Nat} {I R : Machine BasicMemory → Prop}
    {Q : Outcome → Machine BasicMemory → Prop} {m : Machine BasicMemory}
    (summary : Reaches o R (fun _ _ => False) m) (hd : d ≤ Entry.depth m)
    (after : ∀ m', R m' → ReachesF o d I Q m') : ReachesF o d I Q m :=
  ReachesF.bind (ReachesF.floor (Reaches.mono summary (fun _ h => h) (fun _ _ h => h.elim)) hd) after

/-- The depth of a `soloMachine` is the length of its stack. -/
@[minirust_depth high] theorem depth_soloMachine (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (allocs : List Allocation)
    (acc : List Access) (stack : List (StackFrame BasicMemory)) (out : String) (c : Nat) :
    Entry.depth (soloMachine prog gp fp vp allocs acc stack out c) = stack.length := rfl

/-- Dead allocations hold no heap memory (the leak check at the end of the program). -/
theorem CallExit.junk_noHeap {junk : List Allocation}
    (h : ∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) :
    ∀ a ∈ junk, a.live = true → ¬a.kind = AllocationKind.Heap := by
  intro a ha hl
  rw [(h a ha).1] at hl
  exact absurd hl Bool.false_ne_true

/-- A lookup in a prefix: how a hypothesis about one of the caller's allocations (e.g. the global
`&Global` points to) carries over to the callee's argument `pre ++ …`. -/
theorem getElem?_append_of_some {α : Type _} {l₁ l₂ : List α} {i : Nat} {a : α}
    (h : l₁[i]? = some a) : (l₁ ++ l₂)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

/-- A lookup past a prefix whose length is a summand of the index: an allocation made after a
callee's `junk` (the caller's allocations nest as `l₁ ++ (… :: junk ++ …)`). -/
theorem getElem?_append_length_add {α : Type _} (l₁ l₂ : List α) (i : Nat) :
    (l₁ ++ l₂)[l₁.length + i]? = l₂[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- A lookup through a `set` of another index: an allocation that an earlier callee did not
write. -/
theorem getElem?_set_of_ne_some {α} {l : List α} {i j : Nat} {a b : α} (hij : j ≠ i)
    (h : l[i]? = some a) : (l.set j b)[i]? = some a := by
  rw [List.getElem?_set_ne hij]; exact h

/-! ## Function pointers -/

/-- Function `n` is at pointer `p` in the function-pointer table `fp`: both lookups a call
makes (the pointer of `n`, and the function at a pointer) give it. The second is stated with the
instance the step uses (`Memory.decEqProvenance` of `BasicMemory`), so that it rewrites. -/
def FnAt (fp : Map FnName (ThinPointer BasicProvenance)) (n : FnName)
    (p : ThinPointer BasicProvenance) : Prop :=
  List.lookup n fp = some p ∧
    List.find? (fun (x : FnName × ThinPointer (Prov (BasicMemory Unit Unit))) =>
      @decide (x.2 = p) (@instDecidableEqThinPointer (Prov (BasicMemory Unit Unit))
        Memory.decEqProvenance x.2 p)) fp = some (n, p)

/-- Program `prog` has the function `f` under the name `n`: the lookup a call makes
(`Machine::fn_from_ptr`, after the pointer's name is found with `FnAt`). A summary that
executes a call of `n` takes this as a hypothesis instead of naming the program. -/
def FnIn (prog : Program) (n : FnName) (f : Function) : Prop :=
  prog.functions.get? n = some f

/-- A function of the program has a pointer when every function does (the
hypothesis of `MiniRustCore/Start/Summary.lean`): what a bundle's `Ptrs fp ns` needs of each function
(`B.ptrs_of_fns`, generated by `minirust_library`). -/
theorem FnIn.ptr {prog : Program} {fp : Map FnName (ThinPointer BasicProvenance)} {n : FnName}
    {f : Function} (h : FnIn prog n f) (hfn : ∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) :
    ∃ q, FnAt fp n q := by
  have mem : ∀ (l : List (FnName × Function)), List.lookup n l = some f → (n, f) ∈ l := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x l ih =>
      intro h
      rcases x with ⟨m, g⟩
      by_cases hm : n = m
      · subst hm
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h; exact List.mem_cons_self ..
      · simp only [List.lookup, show (n == m) = false from beq_eq_false_iff_ne.mpr hm] at h
        exact List.mem_cons_of_mem _ (ih h)
  exact hfn _ (mem _ h)

end MiniRust
