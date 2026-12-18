import MiniRustLean.Proof.Entry
import MiniRustLean.Frontend.Function

/-!
# `Entry.call` from a summary of the entry function

`entry_spec` (`Proof/Entry.lean`) gives `Entry.call` from a statement about every machine
`Machine.init` and `Entry.begin` may build. A proof about a translation is a summary of its entry
function instead (`docs/PLAN-VG-SUPPORT.md`, C6; VerificationGym's `docs/PROVING-RUST.md`): from
the machine right after the `Call` of the entry function, for any caller, to its return. This
module states that summary for an entry function whose arguments are passed by value and hold no
pointers (`EntrySummary`), and proves once that it gives `Entry.call`'s result
(`entry_spec_summary`): the call returns, the return place holds the encoding of a value the
summary's postcondition accepts, and every allocation the call made is dead (`EntryExit`). Then
`read` of that result gives the value back (`EntryExit.read_int`, `EntryExit.read_bool`,
`EntryExit.read_unit`), and `read` of a cell the postcondition says holds integers gives them
(`read_ints`: a mutable slice's final contents; `read_valAt`: a mutable reference's), and a
store of one integer into a cell holding integers (`store_intsAt`, `IntsAt.set`: it then holds
`ys.set i y`).
-/

namespace MiniRust.Simprocs
open Lean Meta

/-- `Int.land' a b` of two non-negative integer literals (`MiniRust.Int.land'_of_nonneg`): the
`&` of two `bool`s transmuted to `u8` (`a == b && c == d` lowered by `minimize`), which
`reduceIntLandMask` (`Proof/Unfold.lean`) leaves alone when both operands are literals.
Next proof-layer batch: move to `Proof/Unfold.lean`. -/
simproc [minirust_unfold] reduceIntLandLit (Int.land' _ _) := fun e => do
  unless e.isAppOfArity ``Int.land' 2 do return .continue
  let x := e.appFn!.appArg!
  let n := e.appArg!
  let some xv := x.int? | return .continue
  let some nv := n.int? | return .continue
  if xv < 0 || nv < 0 then return .continue
  let h1 ← mkDecideProof (← mkAppM ``LE.le #[mkIntLit 0, x])
  let h2 ← mkDecideProof (← mkAppM ``LE.le #[mkIntLit 0, n])
  let r := mkIntLit ((xv.toNat &&& nv.toNat : Nat) : Int)
  let land ← mkAppM ``HAnd.hAnd #[← mkAppM ``Int.toNat #[x], ← mkAppM ``Int.toNat #[n]]
  let hr ← mkDecideProof (← mkEq (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, land]) r)
  return .done { expr := r, proof? := some (← mkEqTrans
    (mkAppN (mkConst ``MiniRust.Int.land'_of_nonneg) #[x, n, h1, h2]) hr) }

end MiniRust.Simprocs

namespace MiniRust
namespace Entry

open Init (AddrFit startFrame globalAlloc globalBytes)

/-- Every global of `prog` is at its pointer in `gp`, holding its bytes, in the allocations
`pre`: what `Machine.init` leaves (`InitAt`), for any allocations that extend its own. -/
def GlobalsAt (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (pre : List Allocation) : Prop :=
  ∀ x ∈ prog.globals, ∃ (a : Int) (k : Nat), List.lookup x.1 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧
    pre[k]? = some (globalAlloc a x.2.align (globalBytes gp x.2).toArray)

/-- The machine right after `Entry.begin`'s call of the entry function `fe` (`beginResult`), for
a caller with allocations `pre` and frame `cf` above `callers`: the image's cells at `addrs`
holding their contents, the return place at `raddr`, the callee's return local and its argument
locals (at `laddrs`) holding the arguments, and the callee's frame, returning to block `nb`. -/
def entryMachine (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (out : String) (c : Nat) (fe : Function) (rty : Ty)
    (lts : List (LocalName × Ty)) (img : Image BasicMemory) (addrs : List Int) (raddr : Int)
    (laddrs : List Int) (nb : BbName) (ub : Option BbName) : Machine BasicMemory :=
  let ps := cellPtrs pre.length addrs
  let pre₁ := pre ++ (placedCells pre.length img.cells addrs (img.contents ps)).map filledAlloc ++
    cellAllocs [(rty, .Stack)] [raddr]
  soloMachine prog gp fp vp
    (pre₁ ++ cellAllocs [(rty, .Stack)] (laddrs.take 1) ++
      (placedCells (pre₁.length + 1) (lts.map fun q => (q.2, .Stack)) laddrs.tail (img.args ps)).map
        filledAlloc)
    acc (entryFrame fe lts pre₁.length laddrs (some nb) ub ⟨raddr, some (⟨pre₁.length - 1⟩, ())⟩ ::
      cf :: callers) out c

/-- The machine after the entry function returned to `cf` (now at block `nb`): the caller's
allocations `pre`, the image's cells as `cells`, the return place at `raddr` holding `bs`, and the
allocations the call made (`junk`). -/
def entryReturned (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre cells : List Allocation) (rty : Ty) (bs : List (AbstractByte BasicProvenance)) (raddr : Int)
    (junk : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (c : Nat) :
    Machine BasicMemory :=
  soloMachine prog gp fp vp (pre ++ cells ++ ⟨bs.toArray, raddr, cellAlign rty, .Stack, true, ()⟩ :: junk)
    acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c

/-- **The summary of an entry function** `fe` (return local of type `rty`, argument locals `lts`)
called on the image `img` (its cells, their contents and the arguments): for every oracle, every
caller (its allocations `pre`, with the program's functions and globals at their pointers, its
frame `cf` and the frames below it, its output), and every address the cells, the return place
and the callee's locals may get (`AddrFit`), every run from the machine right after the call
(`entryMachine`, the one `Entry.begin` builds) reaches the callee's return (`entryReturned`),
never stopping: the caller's allocations unchanged, the cells now `cells`, the return place
holding the encoding of a value `v`, every allocation the call made dead, and
`post ps v cells` (`ps` the cells' pointers). -/
def EntrySummary (prog : Program) (fe : Function) (rty : Ty) (lts : List (LocalName × Ty))
    (img : Image BasicMemory)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop) : Prop :=
  ∀ (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (out : String) (c : Nat) (addrs : List Int)
    (raddr : Int) (laddrs : List Int) (nb : BbName) (ub : Option BbName),
    (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre →
    List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
    AddrFit (cellSize rty) (cellAlign rty) raddr →
    List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) laddrs →
    Reaches o
      (fun m => ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance))
        (cells junk : List Allocation) (acc' : List Access) (out' : String) (c' : Nat),
        post (cellPtrs pre.length addrs) v cells ∧ rty.encode v = .ok bs ∧
        cells.length = img.cells.length ∧ (∀ a ∈ junk, a.live = false) ∧
        m = entryReturned prog gp fp vp pre cells rty bs raddr junk acc' cf callers nb out' c')
      (fun _ _ => False)
      (entryMachine prog gp fp vp pre acc cf callers out c fe rty lts img addrs raddr laddrs nb ub)

/-- **The generic form of a translation's summary**: `EntrySummary` of the entry function for
every program `prog` that has the bodies of the bundle (`minirust_library`) of the entry function
and the functions it calls, under any names `ns` (`Body prog ns`), the entry function being
`fe ns`. It names no program, so it does not depend on the program's other functions (its `main`,
the start function) or on their order; the entry lemma applies it to the committed program
(`EntrySummaryG.at`, with that program's names). -/
def EntrySummaryG {σ : Type} (Body : Program → σ → Prop) (fe : σ → Function) (rty : Ty)
    (lts : List (LocalName × Ty)) (img : Image BasicMemory)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop) : Prop :=
  ∀ prog ns, Body prog ns → EntrySummary prog (fe ns) rty lts img post

theorem EntrySummaryG.at {σ : Type} {Body : Program → σ → Prop} {fe : σ → Function} {rty : Ty}
    {lts : List (LocalName × Ty)} {img : Image BasicMemory}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    (h : EntrySummaryG Body fe rty lts img post) {prog : Program} {ns : σ} (hB : Body prog ns) :
    EntrySummary prog (fe ns) rty lts img post :=
  h prog ns hB

/-- `EntrySummary` is monotone in its postcondition: a proof of the translation's summary gives
the form an entry lemma asks for. -/
theorem EntrySummary.mono {prog : Program} {fe : Function} {rty : Ty} {lts : List (LocalName × Ty)}
    {img : Image BasicMemory}
    {post post' : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    (h : EntrySummary prog fe rty lts img post) (hp : ∀ ps v cells, post ps v cells → post' ps v cells) :
    EntrySummary prog fe rty lts img post' := by
  intro o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub h1 h2 h3 h4 h5
  exact Reaches.mono (h o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub h1 h2 h3 h4 h5)
    (fun _ ⟨v, bs, cells, junk, acc', out', c', hq, r⟩ => ⟨v, bs, cells, junk, acc', out', c', hp _ _ _ hq, r⟩)
    (fun _ _ h => h)

/-- A function of the program has a pointer when every function does (`EntrySummary`'s
hypothesis): what a bundle's `Ptrs fp ns` needs, field by field, from `Body prog ns`. -/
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

/-- **The machine `Entry.call` returns in**, after the call `r` of an entry function whose summary
is `EntrySummary … post`: the start function's frame only; after the allocations `init` made,
the cells (`post r.1 v cells`, at the addresses `addrs` that `r.1` points to), then the return
place (aligned for `rty`) holding the encoding of `v`; every allocation after it dead. -/
def EntryExit (prog : Program) (rty : Ty)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop)
    (r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance) (m : Machine BasicMemory) :
    Prop :=
  ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)) (pre cells junk : List Allocation)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (acc : List Access)
    (cf : StackFrame BasicMemory) (nb : BbName) (out : String) (c : Nat) (raddr : Int)
    (addrs : List Int),
    post r.1 v cells ∧ rty.encode v = .ok bs ∧ AddrFit (cellSize rty) (cellAlign rty) raddr ∧
    (∀ a ∈ junk, a.live = false) ∧ r.2 = ⟨raddr, some (⟨(pre ++ cells).length⟩, ())⟩ ∧
    addrs.length = cells.length ∧ r.1 = cellPtrs pre.length addrs ∧
    m = entryReturned prog gp fp vp pre cells rty bs raddr junk acc cf [] nb out c

/-- **The summary of an entry function whose call may leave allocations live** (a result on the
heap: `Vec`, `Box`, `Rc`): `EntrySummary` with the allocations the call made (`junk`, ids `n`,
`n + 1`, … after the return place) given to the postcondition `post ps v cells n junk`, which
states which of them are live (the leak condition) and what they hold, instead of all being dead. -/
def EntrySummaryH (prog : Program) (fe : Function) (rty : Ty) (lts : List (LocalName × Ty))
    (img : Image BasicMemory)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop) :
    Prop :=
  ∀ (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (out : String) (c : Nat) (addrs : List Int)
    (raddr : Int) (laddrs : List Int) (nb : BbName) (ub : Option BbName),
    (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre →
    List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
    AddrFit (cellSize rty) (cellAlign rty) raddr →
    List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) laddrs →
    Reaches o
      (fun m => ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance))
        (cells junk : List Allocation) (acc' : List Access) (out' : String) (c' : Nat),
        post (cellPtrs pre.length addrs) v cells (pre.length + cells.length + 1) junk ∧
        rty.encode v = .ok bs ∧ cells.length = img.cells.length ∧
        m = entryReturned prog gp fp vp pre cells rty bs raddr junk acc' cf callers nb out' c')
      (fun _ _ => False)
      (entryMachine prog gp fp vp pre acc cf callers out c fe rty lts img addrs raddr laddrs nb ub)

/-- `EntryExit` for `EntrySummaryH`: the allocations after the return place (ids from `n`) are
`junk`, given to the postcondition. -/
def EntryExitH (prog : Program) (rty : Ty)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop)
    (r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance) (m : Machine BasicMemory) :
    Prop :=
  ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)) (pre cells junk : List Allocation)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (acc : List Access)
    (cf : StackFrame BasicMemory) (nb : BbName) (out : String) (c : Nat) (raddr : Int)
    (addrs : List Int),
    post r.1 v cells (pre.length + cells.length + 1) junk ∧ rty.encode v = .ok bs ∧
    AddrFit (cellSize rty) (cellAlign rty) raddr ∧
    r.2 = ⟨raddr, some (⟨(pre ++ cells).length⟩, ())⟩ ∧
    addrs.length = cells.length ∧ r.1 = cellPtrs pre.length addrs ∧
    m = entryReturned prog gp fp vp pre cells rty bs raddr junk acc cf [] nb out c

/-- `EntrySummaryH` is monotone in its postcondition. -/
theorem EntrySummaryH.mono {prog : Program} {fe : Function} {rty : Ty} {lts : List (LocalName × Ty)}
    {img : Image BasicMemory}
    {post post' : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat →
      List Allocation → Prop}
    (h : EntrySummaryH prog fe rty lts img post)
    (hp : ∀ ps v cells n junk, post ps v cells n junk → post' ps v cells n junk) :
    EntrySummaryH prog fe rty lts img post' := by
  intro o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub h1 h2 h3 h4 h5
  exact Reaches.mono (h o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub h1 h2 h3 h4 h5)
    (fun _ ⟨v, bs, cells, junk, acc', out', c', hq, r⟩ => ⟨v, bs, cells, junk, acc', out', c', hp _ _ _ _ _ hq, r⟩)
    (fun _ _ h => h)

/-- The generic form of `EntrySummaryH`, as `EntrySummaryG` is `EntrySummary`'s. -/
def EntrySummaryGH {σ : Type} (Body : Program → σ → Prop) (fe : σ → Function) (rty : Ty)
    (lts : List (LocalName × Ty)) (img : Image BasicMemory)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop) :
    Prop :=
  ∀ prog ns, Body prog ns → EntrySummaryH prog (fe ns) rty lts img post

/-- An `EntrySummary` is an `EntrySummaryH` whose postcondition says every allocation the call
made is dead. -/
theorem EntrySummary.toH {prog : Program} {fe : Function} {rty : Ty} {lts : List (LocalName × Ty)}
    {img : Image BasicMemory}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    (h : EntrySummary prog fe rty lts img post) :
    EntrySummaryH prog fe rty lts img fun ps v cells _ junk => post ps v cells ∧ ∀ a ∈ junk, a.live = false := by
  intro o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub h1 h2 h3 h4 h5
  exact Reaches.mono (h o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub h1 h2 h3 h4 h5)
    (fun _ ⟨v, bs, cells, junk, acc', out', c', hq, he, hl, hj, r⟩ =>
      ⟨v, bs, cells, junk, acc', out', c', ⟨hq, hj⟩, he, hl, r⟩)
    (fun _ _ h => h)

/-- An `EntryExitH` whose postcondition says every allocation the call made is dead is an
`EntryExit`. -/
theorem EntryExitH.toExit {prog : Program} {rty : Ty}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExitH prog rty (fun ps v cells _ junk => post ps v cells ∧ ∀ a ∈ junk, a.live = false) r m) :
    EntryExit prog rty post r m := by
  obtain ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, c, raddr, addrs, ⟨hp, hj⟩, he, hf, hr, hl,
    hps, hm⟩ := h
  exact ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, c, raddr, addrs, hp, he, hf, hj, hr, hl, hps, hm⟩


theorem cellAllocs_ret (rty : Ty) (ra : Int) :
    cellAllocs [(rty, .Stack)] [ra] =
      [⟨Array.replicate (cellSize rty) .Uninit, ra, cellAlign rty, .Stack, true, ()⟩] := rfl

theorem length_placedCells : ∀ (n : Nat) (cells : List (Ty × AllocationKind)) (addrs : List Int)
    (vs : List (Val BasicMemory)), addrs.length = cells.length → vs.length = cells.length →
    (placedCells n cells addrs vs).length = cells.length := by
  intro n cells addrs vs ha hv
  have := congrArg List.length (placedCells_maps n cells addrs vs ha hv).1
  simpa using this

/-- **The entry lemma from a summary** (`EntrySummaryH`, heap results): `entry_spec`'s hypotheses, the start function's call
continuing at `nb`, and the entry function's summary give, for every oracle and some fuel:
`call` stops because an oracle answer is not a valid address, or returns in an `EntryExit`
machine. -/
theorem entry_spec_summaryH (prog : Program) (params : Memory.Params BasicMemory)
    (hwf : prog.check_wf = .ok ())
    (hgs : ∀ x ∈ prog.globals, T.valid_size x.2.bytes.length = true)
    (hng : (prog.globals.map (·.1)).Nodup)
    (habiS : ∀ f, prog.functions.get? prog.start = some f → ∀ rty, f.locals.get? f.ret = some rty →
      check_abi_compatibility unit_type rty = true)
    (fs : Function) (hfs : prog.functions.get? prog.start = some fs)
    (blk : BasicBlock) (hb : fs.blocks.get? fs.start = some blk)
    (callee : ValueExpr) (cargs : List ArgumentExpr) (cret : PlaceExpr) (nb : BbName)
    (unwind : Option BbName)
    (entry : FnName) (fe : Function) (hfe : prog.functions.get? entry = some fe)
    (ht : blk.terminator = .Call callee fe.calling_convention cargs cret (some nb) unwind)
    (rty : Ty) (hret : fe.locals.get? fe.ret = some rty) (lts : List (LocalName × Ty))
    (hargs : fe.args = lts.map Prod.fst) (hlts : ∀ q ∈ lts, fe.locals.get? q.1 = some q.2)
    (hnd : (fe.ret :: lts.map Prod.fst).Nodup)
    (hloc : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (habi : ∀ c ∈ localCells rty lts, check_abi_compatibility c.1 c.1 = true)
    (img : Image BasicMemory)
    (hv : ∀ c ∈ img.cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (hal : ∀ ps, (img.args ps).length = lts.length)
    (hc₁ : ∀ gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ addrs : List Int, addrs.length = img.cells.length →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
      ValuesOk (soloMachine prog gp fp vp (allocs ++ cellAllocs img.cells addrs) acc [startFrame fs p] ""
        (c + img.cells.length)) img.cells (img.contents (cellPtrs allocs.length addrs)))
    (hc₂ : ∀ gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ (addrs : List Int) (ra : Int) (addrs' : List Int), addrs.length = img.cells.length →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let P := placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))
      let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
      ValuesOk (soloMachine prog gp fp vp (allocs₁ ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog P) [startFrame fs p] "" (c + img.cells.length + 1 + (lts.length + 1)))
        (lts.map fun q => (q.2, .Stack)) (img.args (cellPtrs allocs.length addrs)))
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop)
    (hsum : EntrySummaryH prog fe rty lts img post) (o : Oracle) :
    ∃ fuel,
      (∃ msg m', call BasicMemory params prog entry img o fuel = (.error (.noBehavior msg), m')) ∨
      (∃ r m', call BasicMemory params prog entry img o fuel = (.ok r, m') ∧
        EntryExitH prog rty post r m') := by
  have h := entry_spec prog params hwf hgs hng habiS fs hfs blk hb callee cargs cret (some nb) unwind
    entry fe hfe ht rty hret lts hargs hlts hnd hloc habi img hv hal hc₁ hc₂
    (fun r m => EntryExitH prog rty post r m) (fun _ _ _ => False)
    (by
      rintro r m ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb', out, c, raddr, addrs, -, -, -, -, -, -, rfl⟩
      simp [depth, entryReturned, soloMachine])
    (by
      intro o gp fp vp allocs acc p c hat addrs ra addrs' hF hra hF'
      have hlc : (img.contents (cellPtrs allocs.length addrs)).length = img.cells.length :=
        (hc₁ gp fp vp allocs acc p c hat addrs hF.length_eq.symm hF).length_eq.symm
      obtain ⟨-, hfn, hgl⟩ := hat
      have hR := hsum o gp fp vp allocs
        (acc ++ storeLog (placedCells allocs.length img.cells addrs
            (img.contents (cellPtrs allocs.length addrs))) ++
          storeLog (placedCells ((allocs ++ (placedCells allocs.length img.cells addrs
            (img.contents (cellPtrs allocs.length addrs))).map filledAlloc ++
            cellAllocs [(rty, .Stack)] [ra]).length + 1) (lts.map fun q => (q.2, .Stack)) addrs'.tail
            (img.args (cellPtrs allocs.length addrs))))
        (startFrame fs p) [] "" (c + img.cells.length + 1 + (lts.length + 1)) addrs ra addrs' nb unwind
        hfn hgl hF hra hF'
      refine hR.mono ?_ (fun _ _ h => h)
      rintro m ⟨v, bs, cells, junk, acc', out', c', hp, he, hcl, rfl⟩
      refine ⟨v, bs, allocs, cells, junk, gp, fp, vp, acc', startFrame fs p, nb, out', c', ra, addrs, hp, he,
        hra, ?_, by rw [hcl, hF.length_eq], rfl, rfl⟩
      simp only [beginResult, List.length_append, List.length_map, cellAllocs_ret, List.length_singleton,
        length_placedCells _ _ _ _ hF.length_eq.symm hlc, hcl, Nat.add_sub_cancel])
    o
  obtain ⟨fuel, h⟩ := h
  refine ⟨fuel, ?_⟩
  rcases h with h | h | ⟨r, e, m', h, -, ⟨msg, rfl⟩ | hf⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨msg, m', h⟩
  · exact hf.elim


/-- **The entry lemma from a summary**: `entry_spec`'s hypotheses, the start function's call
continuing at `nb`, and the entry function's summary give, for every oracle and some fuel:
`call` stops because an oracle answer is not a valid address, or returns in an `EntryExit`
machine. -/
theorem entry_spec_summary (prog : Program) (params : Memory.Params BasicMemory)
    (hwf : prog.check_wf = .ok ())
    (hgs : ∀ x ∈ prog.globals, T.valid_size x.2.bytes.length = true)
    (hng : (prog.globals.map (·.1)).Nodup)
    (habiS : ∀ f, prog.functions.get? prog.start = some f → ∀ rty, f.locals.get? f.ret = some rty →
      check_abi_compatibility unit_type rty = true)
    (fs : Function) (hfs : prog.functions.get? prog.start = some fs)
    (blk : BasicBlock) (hb : fs.blocks.get? fs.start = some blk)
    (callee : ValueExpr) (cargs : List ArgumentExpr) (cret : PlaceExpr) (nb : BbName)
    (unwind : Option BbName)
    (entry : FnName) (fe : Function) (hfe : prog.functions.get? entry = some fe)
    (ht : blk.terminator = .Call callee fe.calling_convention cargs cret (some nb) unwind)
    (rty : Ty) (hret : fe.locals.get? fe.ret = some rty) (lts : List (LocalName × Ty))
    (hargs : fe.args = lts.map Prod.fst) (hlts : ∀ q ∈ lts, fe.locals.get? q.1 = some q.2)
    (hnd : (fe.ret :: lts.map Prod.fst).Nodup)
    (hloc : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (habi : ∀ c ∈ localCells rty lts, check_abi_compatibility c.1 c.1 = true)
    (img : Image BasicMemory)
    (hv : ∀ c ∈ img.cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (hal : ∀ ps, (img.args ps).length = lts.length)
    (hc₁ : ∀ gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ addrs : List Int, addrs.length = img.cells.length →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
      ValuesOk (soloMachine prog gp fp vp (allocs ++ cellAllocs img.cells addrs) acc [startFrame fs p] ""
        (c + img.cells.length)) img.cells (img.contents (cellPtrs allocs.length addrs)))
    (hc₂ : ∀ gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ (addrs : List Int) (ra : Int) (addrs' : List Int), addrs.length = img.cells.length →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let P := placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))
      let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
      ValuesOk (soloMachine prog gp fp vp (allocs₁ ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog P) [startFrame fs p] "" (c + img.cells.length + 1 + (lts.length + 1)))
        (lts.map fun q => (q.2, .Stack)) (img.args (cellPtrs allocs.length addrs)))
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop)
    (hsum : EntrySummary prog fe rty lts img post) (o : Oracle) :
    ∃ fuel,
      (∃ msg m', call BasicMemory params prog entry img o fuel = (.error (.noBehavior msg), m')) ∨
      (∃ r m', call BasicMemory params prog entry img o fuel = (.ok r, m') ∧
        EntryExit prog rty post r m') := by
  obtain ⟨fuel, h⟩ := entry_spec_summaryH prog params hwf hgs hng habiS fs hfs blk hb callee cargs cret nb
    unwind entry fe hfe ht rty hret lts hargs hlts hnd hloc habi img hv hal hc₁ hc₂ _ hsum.toH o
  refine ⟨fuel, ?_⟩
  rcases h with h | ⟨r, m', hc, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, m', hc, hx.toExit⟩

/-- What `entry_spec_summary` needs of the program and its entry function `entry` (`fe`, return
local of type `rty`, argument locals `lts`), as one fact: `init_spec_wf`'s hypotheses, the start
function's first terminator a `Call` with the entry function's calling convention that continues
at a block, and the entry function's locals distinct, sized and ABI-compatible with themselves.
For a given program every part is a computation. -/
structure EntryFacts (prog : Program) (entry : FnName) (fe : Function) (rty : Ty)
    (lts : List (LocalName × Ty)) : Prop where
  wf : prog.check_wf = .ok ()
  gs : ∀ x ∈ prog.globals, T.valid_size x.2.bytes.length = true
  ng : (prog.globals.map (·.1)).Nodup
  abiS : ∀ f, prog.functions.get? prog.start = some f → ∀ rty, f.locals.get? f.ret = some rty →
    check_abi_compatibility unit_type rty = true
  start : ∃ (fs : Function) (blk : BasicBlock) (callee : ValueExpr) (cargs : List ArgumentExpr)
    (cret : PlaceExpr) (nb : BbName) (unwind : Option BbName),
    prog.functions.get? prog.start = some fs ∧ fs.blocks.get? fs.start = some blk ∧
    blk.terminator = .Call callee fe.calling_convention cargs cret (some nb) unwind
  entryFn : prog.functions.get? entry = some fe
  ret : fe.locals.get? fe.ret = some rty
  args : fe.args = lts.map Prod.fst
  argTys : ∀ q ∈ lts, fe.locals.get? q.1 = some q.2
  nd : (fe.ret :: lts.map Prod.fst).Nodup
  loc : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true
  abi : ∀ c ∈ localCells rty lts, check_abi_compatibility c.1 c.1 = true

/-- What `entry_spec_summary` needs of the image `img`, for every machine `init` may leave
(`InitAt`) whose start function `fs` is the program's: its cells sized, as many arguments as
argument locals, and its contents and arguments well-formed where `begin` stores them. -/
structure ImageOk (prog : Program) (rty : Ty) (lts : List (LocalName × Ty)) (img : Image BasicMemory) :
    Prop where
  sized : ∀ c ∈ img.cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true
  args : ∀ ps, (img.args ps).length = lts.length
  contents : ∀ fs gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ addrs : List Int, addrs.length = img.cells.length →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
      ValuesOk (soloMachine prog gp fp vp (allocs ++ cellAllocs img.cells addrs) acc [startFrame fs p] ""
        (c + img.cells.length)) img.cells (img.contents (cellPtrs allocs.length addrs))
  stores : ∀ fs gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ (addrs : List Int) (ra : Int) (addrs' : List Int), addrs.length = img.cells.length →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let P := placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))
      let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
      ValuesOk (soloMachine prog gp fp vp (allocs₁ ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog P) [startFrame fs p] "" (c + img.cells.length + 1 + (lts.length + 1)))
        (lts.map fun q => (q.2, .Stack)) (img.args (cellPtrs allocs.length addrs))

/-- `entry_spec_summaryH` from `EntryFacts` and `ImageOk`. -/
theorem EntryFacts.callH {prog : Program} {entry : FnName} {fe : Function} {rty : Ty}
    {lts : List (LocalName × Ty)} (hF : EntryFacts prog entry fe rty lts)
    (params : Memory.Params BasicMemory) {img : Image BasicMemory} (hI : ImageOk prog rty lts img)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop)
    (hsum : EntrySummaryH prog fe rty lts img post) (o : Oracle) :
    ∃ fuel,
      (∃ msg m', call BasicMemory params prog entry img o fuel = (.error (.noBehavior msg), m')) ∨
      (∃ r m', call BasicMemory params prog entry img o fuel = (.ok r, m') ∧
        EntryExitH prog rty post r m') := by
  obtain ⟨fs, blk, callee, cargs, cret, nb, unwind, hfs, hb, ht⟩ := hF.start
  exact entry_spec_summaryH prog params hF.wf hF.gs hF.ng hF.abiS fs hfs blk hb callee cargs cret nb
    unwind entry fe hF.entryFn ht rty hF.ret lts hF.args hF.argTys hF.nd hF.loc hF.abi img hI.sized
    hI.args (hI.contents fs) (hI.stores fs) post hsum o

/-- `entry_spec_summary` from `EntryFacts` and `ImageOk`. -/
theorem EntryFacts.call {prog : Program} {entry : FnName} {fe : Function} {rty : Ty}
    {lts : List (LocalName × Ty)} (hF : EntryFacts prog entry fe rty lts)
    (params : Memory.Params BasicMemory) {img : Image BasicMemory} (hI : ImageOk prog rty lts img)
    (post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop)
    (hsum : EntrySummary prog fe rty lts img post) (o : Oracle) :
    ∃ fuel,
      (∃ msg m', call BasicMemory params prog entry img o fuel = (.error (.noBehavior msg), m')) ∨
      (∃ r m', call BasicMemory params prog entry img o fuel = (.ok r, m') ∧
        EntryExit prog rty post r m') := by
  obtain ⟨fs, blk, callee, cargs, cret, nb, unwind, hfs, hb, ht⟩ := hF.start
  exact entry_spec_summary prog params hF.wf hF.gs hF.ng hF.abiS fs hfs blk hb callee cargs cret nb
    unwind entry fe hF.entryFn ht rty hF.ret lts hF.args hF.argTys hF.nd hF.loc hF.abi img hI.sized
    hI.args (hI.contents fs) (hI.stores fs) post hsum o

/-- An image of arguments without cells. -/
def argsImage (vs : List (Val BasicMemory)) : Image BasicMemory := ⟨[], fun _ => [], fun _ => vs⟩

/-- `ImageOk` of an image without cells whose arguments `vs` are well-formed in every machine and
fill their locals. -/
theorem ImageOk.args_only {prog : Program} {rty : Ty} {lts : List (LocalName × Ty)}
    {vs : List (Val BasicMemory)} (hlen : vs.length = lts.length)
    (hvs : ∀ M, ValuesOk M (lts.map fun q => (q.2, .Stack)) vs) :
    ImageOk prog rty lts (argsImage vs) where
  sized := by intro c hc; simp [argsImage] at hc
  args := fun _ => hlen
  contents := by intro _ _ _ _ _ _ _ _ _ addrs _ _; exact List.Forall₂.nil
  stores := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact hvs _

/-- **An entry function's summary in the call form** (`Proof/Call.lean`), for arguments without
cells (`vs`): the form the call tactics prove (`minirust_run … then minirust_return`). For every
caller whose allocations `pre` hold a return slot `r` at `raddr` (`RetSlot`), the callee's locals
at addresses `laddrs` (its return local, then its argument locals holding `vs`) and its frame
(`entryFrame`), every run reaches `CallExit`: the slot holds the encoding of a value `v` with
`post v`, every allocation the call made is dead. `ArgsSummary.entry` turns it into the
`EntrySummary` the entry lemma takes. -/
def ArgsSummary (prog : Program) (fe : Function) (rty : Ty) (lts : List (LocalName × Ty))
    (vs : List (Val BasicMemory)) (post : Val BasicMemory → Prop) : Prop :=
  ∀ (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre : List Allocation) (r : Nat) (raddr : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (out : String) (c : Nat) (laddrs : List Int)
    (nb : BbName) (ub : Option BbName),
    (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre →
    RetSlot pre r raddr (cellSize rty) (cellAlign rty) → AddrFit (cellSize rty) (cellAlign rty) raddr →
    List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) laddrs →
    Reaches o
      (fun m => ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)), post v ∧
        rty.encode v = .ok bs ∧ CallExit prog gp fp vp pre r raddr (cellAlign rty) bs.toArray cf callers nb out m)
      (fun _ _ => False)
      (soloMachine prog gp fp vp
        (pre ++ cellAllocs [(rty, .Stack)] (laddrs.take 1) ++
          (placedCells (pre.length + 1) (lts.map fun q => (q.2, .Stack)) laddrs.tail vs).map filledAlloc)
        acc (entryFrame fe lts pre.length laddrs (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩ :: cf :: callers)
        out c)

/-- The generic form of `ArgsSummary`, as `EntrySummaryG` is `EntrySummary`'s. -/
def ArgsSummaryG {σ : Type} (Body : Program → σ → Prop) (fe : σ → Function) (rty : Ty)
    (lts : List (LocalName × Ty)) (vs : List (Val BasicMemory)) (post : Val BasicMemory → Prop) : Prop :=
  ∀ prog ns, Body prog ns → ArgsSummary prog (fe ns) rty lts vs post

theorem GlobalsAt.append {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {pre : List Allocation} (h : GlobalsAt prog gp pre) (more : List Allocation) :
    GlobalsAt prog gp (pre ++ more) := by
  intro x hx
  obtain ⟨a, k, h1, h2⟩ := h x hx
  exact ⟨a, k, h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2⟩

/-- **The call form gives the entry form**: an `ArgsSummary` is the `EntrySummary` of the image
of the arguments (`argsImage`), the caller's allocations followed by the return place being the
`pre` of the call form. -/
theorem ArgsSummary.entry {prog : Program} {fe : Function} {rty : Ty} {lts : List (LocalName × Ty)}
    {vs : List (Val BasicMemory)} {post : Val BasicMemory → Prop} (h : ArgsSummary prog fe rty lts vs post) :
    EntrySummary prog fe rty lts (argsImage vs) (fun _ v _ => post v) := by
  intro o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub hfn hgl hcells hret hlocs
  cases hcells
  have hslot : RetSlot (pre ++ [] ++ cellAllocs [(rty, .Stack)] [raddr]) pre.length raddr
      (cellSize rty) (cellAlign rty) := by
    simp [RetSlot, cellAllocs]
  have := h o gp fp vp (pre ++ [] ++ cellAllocs [(rty, .Stack)] [raddr]) pre.length raddr acc cf callers
    out c laddrs nb ub hfn (by rw [List.append_assoc]; exact hgl.append _) hslot hret hlocs
  have hlen : (pre ++ [] ++ cellAllocs [(rty, .Stack)] [raddr]).length - 1 = pre.length := by
    simp [cellAllocs]
  simp only [entryMachine, argsImage, placedCells, List.map_nil, cellPtrs]
  rw [hlen]
  refine this.mono ?_ (fun _ _ h => h)
  rintro m ⟨v, bs, hp, he, junk, acc', c', hj, rfl⟩
  refine ⟨v, bs, [], junk, acc', out, c', hp, he, rfl, fun a ha => (hj a ha).1, ?_⟩
  simp [entryReturned, cellAllocs, List.set_append_right]

/-- What `AddrFit` says, in the form the call tactics use: the address is positive, aligned, and
the allocation ends below `2^64`. -/
theorem AddrFit.bounds {size align : Nat} {a : Int} (h : AddrFit size align a) :
    a % align = 0 ∧ 0 < a ∧ a + size < 18446744073709551616 := by
  obtain ⟨h0, ha, hb⟩ := h
  rw [Int.inBounds_eq_fast] at hb
  simp only [Int.inBoundsFast, Size.pow2Bits_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [Align.isAligned, beq_iff_eq] at ha
  refine ⟨ha, h0, ?_⟩
  have := hb.2
  simp only [T, x86_64, Size.bits] at this
  exact this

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

/-! ## Scalar arguments and results -/

theorem cellAlign_int (it : IntType) : cellAlign (.Int it) = it.align T := by
  simp [cellAlign, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
    LayoutStrategy.align?, unwrapOr]
  rfl

/-- An argument without pointers: an integer its type can represent, or a `bool`. -/
def ScalarArg (ty : Ty) (v : Val BasicMemory) : Prop :=
  (∃ it i, ty = .Int it ∧ v = .Int i ∧ it.can_represent i = true) ∨ (ty = .Bool ∧ ∃ b, v = .Bool b)

/-- Scalar arguments are well-formed in every machine and fill their locals (`entry_spec_summary`'s
`hvs`). -/
theorem valuesOk_scalar : ∀ (lts : List (LocalName × Ty)) (vs : List (Val BasicMemory)),
    List.Forall₂ (fun q v => ScalarArg q.2 v) lts vs →
    ∀ M, ValuesOk M (lts.map fun q => (q.2, .Stack)) vs
  | [], [], _, _ => List.Forall₂.nil
  | q :: lts, v :: vs, .cons h hs, M => by
    refine List.Forall₂.cons ?_ (valuesOk_scalar lts vs hs M)
    rcases h with ⟨it, i, hty, rfl, hr⟩ | ⟨hty, b, rfl⟩
    · simp only [hty]; exact valueOk_int M it i hr
    · simp only [hty]; exact valueOk_bool M b

/-- The cells `cells` are the allocations the pointers `ps` point to in `m`, in order. -/
def CellsAt (m : Machine BasicMemory) (ps : List (ThinPointer BasicProvenance)) (cells : List Allocation) :
    Prop :=
  ∀ (c : Nat) (al : Allocation), cells[c]? = some al → ∃ (a : Int) (k : Nat), ps[c]? = some (⟨a, some (⟨k⟩, ())⟩ : ThinPointer BasicProvenance) ∧
    m.mem.memory.allocations.arr[k]? = some al

theorem cellPtrs_getElem? : ∀ (n : Nat) (addrs : List Int) (c : Nat) (a : Int), addrs[c]? = some a →
    (cellPtrs n addrs)[c]? = some ⟨a, some (⟨n + c⟩, ())⟩
  | n, a' :: addrs, 0, a, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | n, _ :: addrs, c + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [cellPtrs, List.getElem?_cons_succ, cellPtrs_getElem? (n + 1) addrs c a h, Nat.add_assoc,
      Nat.add_comm 1 c]
  | _, [], _, _, h => by simp at h

/-- The cells of an `entryReturned` machine are at the pointers `Entry.call` returned. -/
theorem cellsAt_entryReturned (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre cells : List Allocation) (rty : Ty) (bs : List (AbstractByte BasicProvenance)) (raddr : Int)
    (junk : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (c : Nat) (addrs : List Int)
    (hl : addrs.length = cells.length) :
    CellsAt (entryReturned prog gp fp vp pre cells rty bs raddr junk acc cf callers nb out c)
      (cellPtrs pre.length addrs) cells := by
  unfold CellsAt
  intro j al hj
  have hlt : j < cells.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨addrs[j], pre.length + j, cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), ?_⟩
  simp only [entryReturned, soloMachine, AllocList.ofArray, List.getElem?_toArray, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hlt, hj]

/-- **An integer result**: after an `EntryExit` call, `read` of the return place gives the
integer the summary's postcondition accepts, and the cells are at the pointers `r.1`. -/
theorem EntryExit.read_int {prog : Program} {it : IntType}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExit prog (.Int it) post r m) (hsz : 0 < it.size) (o : Oracle) :
    ∃ i cells, post r.1 (.Int i) cells ∧ CellsAt m r.1 cells ∧ read m o r.2 (.Int it) = .ok (.Int i) := by
  obtain ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, addrs, hp, he, hfit, -, hr, hal,
    hps, rfl⟩ := h
  cases v with
  | Int i =>
    refine ⟨i, cells, hp, by rw [hps]; exact cellsAt_entryReturned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal, ?_⟩
    rw [hr]
    have hal : Align.isAligned (it.align T) raddr = true := by
      rw [← cellAlign_int]; exact hfit.2.1
    exact Entry.read_int _ o (pre ++ cells).length ⟨bs.toArray, raddr, cellAlign (.Int it), .Stack, true, ()⟩ it i bs
      (by simp [entryReturned, soloMachine, AllocList.ofArray]) rfl hal (by simpa only [Ty.encode] using he) rfl hsz
  | _ => simp [Ty.encode, specPanic] at he

/-- **A `bool` result**: after an `EntryExit` call, `read` of the return place gives the `bool`
the summary's postcondition accepts, and the cells are at the pointers `r.1`. -/
theorem EntryExit.read_bool {prog : Program}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExit prog .Bool post r m) (o : Oracle) :
    ∃ b cells, post r.1 (.Bool b) cells ∧ CellsAt m r.1 cells ∧ read m o r.2 .Bool = .ok (.Bool b) := by
  obtain ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, addrs, hp, he, -, -, hr, hal,
    hps, rfl⟩ := h
  cases v with
  | Bool b =>
    refine ⟨b, cells, hp, by rw [hps]; exact cellsAt_entryReturned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal, ?_⟩
    rw [hr]
    simp only [Ty.encode] at he
    cases he
    exact Entry.read_bool _ o (pre ++ cells).length ⟨_, raddr, cellAlign .Bool, .Stack, true, ()⟩ b
      (by simp [entryReturned, soloMachine, AllocList.ofArray]) rfl rfl
  | _ => simp [Ty.encode, specPanic] at he

/-! ## Shared slices of integers -/

/-- An array of `n` integers of type `it` is `it.size * n` bytes long. -/
theorem cellSize_intArray (it : IntType) (n : Nat) :
    cellSize (.Array (.Int it) n) = it.size * n := by
  simp [cellSize, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
    LayoutStrategy.align?, unwrapOr]
  rfl

/-- An array of integers of type `it` is aligned as `it`. -/
theorem cellAlign_intArray (it : IntType) (n : Nat) :
    cellAlign (.Array (.Int it) n) = it.align T := by
  simp [cellAlign, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
    LayoutStrategy.align?, unwrapOr]
  rfl

/-- An element encoder that encodes each representable integer to `it.size` bytes encodes a
list of them to `it.size` bytes each. -/
theorem mapM_ok_int (it : IntType)
    (f : Value BasicProvenance → Result (List (AbstractByte BasicProvenance)))
    (hf : ∀ i, it.can_represent i = true → ∃ bs, f (.Int i) = .ok bs ∧ bs.length = it.size) :
    ∀ (xs : List Int), (∀ i ∈ xs, it.can_represent i = true) →
    ∃ chunks, (xs.map Value.Int).mapM f = .ok chunks ∧ chunks.flatten.length = it.size * xs.length
  | [], _ => ⟨[], rfl, by simp⟩
  | i :: xs, hr => by
    obtain ⟨bs, hb, hl⟩ := hf i (hr i (List.mem_cons_self ..))
    obtain ⟨cs, hc, hcl⟩ := mapM_ok_int it f hf xs (fun j hj => hr j (List.mem_cons_of_mem _ hj))
    refine ⟨bs :: cs, ?_, ?_⟩
    · simp only [List.map_cons, List.mapM_cons, hb, hc]; rfl
    · simp only [List.flatten_cons, List.length_append, hl, hcl, List.length_cons, Nat.mul_succ]
      omega

/-- An array of integers, each representable, is well-formed and encodes to its size. -/
theorem valueOk_intArray (M : Machine BasicMemory) (it : IntType) (xs : List Int)
    (hr : ∀ i ∈ xs, it.can_represent i = true) :
    M.check_value (.Tuple (xs.map .Int)) (.Array (.Int it) xs.length) = .ok () ∧
      ∃ bs, (Ty.Array (.Int it) xs.length).encode (P := BasicProvenance) (.Tuple (xs.map .Int)) = .ok bs ∧
        bs.length = cellSize (.Array (.Int it) xs.length) := by
  refine ⟨?_, ?_⟩
  · simp only [Machine.check_value, List.length_map, beq_self_eq_true, ensureElseUB, ite_true]
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.forIn_cons]
      have := (valueOk_int M it i (hr i (List.mem_cons_self ..))).1
      simp only [this]
      exact ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))
  · simp only [Ty.encode, List.length_map, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have hes : (Ty.Int it).expectSize "WF ensures array element is sized" = Except.ok it.size := by
      simp [Ty.expectSize, Ty.layout, LayoutStrategy.size?, unwrapOr]; rfl
    rw [hes]
    obtain ⟨cs, hc, hcl⟩ := mapM_ok_int it (fun value => do
        let bytes ← (Ty.Int it).encode value
        if (bytes.length != it.size) = true then do
            specPanic "encode of Type::Array: wrong element size"
            pure bytes
          else pure bytes) (fun i hi => by
      obtain ⟨-, bs, hb, hl⟩ := valueOk_int default it i hi
      rw [cellSize_int] at hl
      exact ⟨bs, by rw [hb]; show (if (bs.length != it.size) = true then _ else pure bs) = _; simp [hl]; rfl, hl⟩) xs hr
    refine ⟨cs.flatten, ?_, by rw [hcl, cellSize_intArray]⟩
    rw [show ∀ {β : Type} (f : Nat → Result β), (Except.ok it.size : Result Nat) >>= f = f it.size from fun _ => rfl]
    rw [show ∀ (x : Result (List (List (AbstractByte BasicProvenance)))), (do let chunks ← x; pure chunks.flatten) = x.map List.flatten from fun x => by cases x <;> rfl, hc]; rfl

/-- A shared reference to a slice of `n` elements of size `es` (alignment `al`), pointing to the
start of a live allocation `k` that holds them, is well-formed and encodes to two words. -/
theorem valueOk_slicePtr (M : Machine BasicMemory) (mu : Mutability) (pt : PointeeInfo) (es al : Nat)
    (hl : pt.layout = .Slice es al) (hinh : pt.inhabited = true) (k : Nat) (alloc : Allocation)
    (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true) (n : Nat)
    (hsz : es * n ≤ alloc.data.size) (hfit : AddrFit (es * n) al alloc.addr)
    (hisz : Int.inBounds (es * n) .Signed T.PTR_SIZE = true)
    (hn : (IntType.usize_ty T).can_represent n = true) :
    M.check_value (.Ptr ⟨⟨alloc.addr, some (⟨k⟩, ())⟩, some (.ElementCount n)⟩) (.Ptr (.Ref mu pt)) = .ok () ∧
      ∃ bs, (Ty.Ptr (.Ref mu pt)).encode (P := BasicProvenance)
          (.Ptr ⟨⟨alloc.addr, some (⟨k⟩, ())⟩, some (.ElementCount n)⟩) = .ok bs ∧
        bs.length = cellSize (.Ptr (.Ref mu pt)) := by
  obtain ⟨h0, hal, hb⟩ := hfit
  have hba : Int.inBounds alloc.addr .Unsigned T.PTR_SIZE = true := by
    rw [Int.inBounds_eq_fast] at hb ⊢
    simp only [Int.inBoundsFast, decide_eq_true_eq, Bool.and_eq_true] at hb ⊢
    omega
  have hs := Nat.not_lt.mpr (Nat.mul_comm n es ▸ hsz)
  have hne := Int.ne_of_gt h0
  have hisz' : Int.inBounds ((n : Int) * es) .Signed T.PTR_SIZE = true := by
    rw [Int.mul_comm]; exact hisz
  constructor
  · simp [Allocation.size, hba, hs, hne, hisz', Machine.check_value, Machine.check_ptr, Machine.check_ptr_metadata, PtrType.meta_kind, hl,
      LayoutStrategy.meta_kind, ensureElseUB, hn, Machine.compute_size, Machine.compute_align,
      Machine.compute_size_and_align, hinh, hal, ConcurrentMemory.dereferenceable,
      basicMemory_dereferenceable, BasicMemory.check_ptr, hk, hlive]
    by_cases h : n = 0 ∨ es = 0 <;> simp only [h, ite_true, ite_false] <;> rfl
  · have hb2 := hba
    rw [Int.inBounds_eq_fast] at hb2
    simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64, Size.bits, Nat.reduceMul, Int.reducePow,
      Bool.and_eq_true, decide_eq_true_eq] at hb2
    obtain ⟨tb, htb, htl⟩ := Init.encode_ptr_ok ⟨alloc.addr, some (⟨k⟩, ())⟩ hb2.1 hb2.2
    obtain ⟨-, mb, hmb, hml⟩ := valueOk_int default (IntType.usize_ty T) n hn
    rw [cellSize_int] at hml
    have hmb' : encodeInt (P := BasicProvenance) (IntType.usize_ty T) n = .ok mb := by
      simpa only [Ty.encode] using hmb
    refine ⟨writeSubsliceAtIndex (writeSubsliceAtIndex (List.replicate 16 .Uninit) 0 tb) 8 mb, ?_, ?_⟩
    · simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, hl, LayoutStrategy.meta_kind,
        PointerMetaKind.encode_as_value, htb, hmb', PointerMetaKind.ty]
      rfl
    · simp only [writeSubsliceAtIndex, List.length_append, List.length_take, List.length_drop,
        List.length_replicate, htl, hml]
      simp [cellSize, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
        LayoutStrategy.align?, unwrapOr, PtrType.meta_kind, hl, LayoutStrategy.meta_kind]
      rfl
/-- Cell `c` as `storeCells` stores it. -/
theorem placedCells_getElem? : ∀ (n : Nat) (cells : List (Ty × AllocationKind)) (addrs : List Int)
    (vs : List (Val BasicMemory)) (c : Nat) (ty : Ty) (kind : AllocationKind) (a : Int) (v : Val BasicMemory),
    cells[c]? = some (ty, kind) → addrs[c]? = some a → vs[c]? = some v →
    (placedCells n cells addrs vs)[c]? = some ⟨ty, kind, n + c, a, v, encBytes ty v⟩
  | n, (ty', kind') :: cs, a' :: addrs, v' :: vs, 0, ty, kind, a, v, h1, h2, h3 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1 h2 h3
    obtain ⟨rfl, rfl⟩ := h1; subst h2; subst h3; rfl
  | n, _ :: cs, _ :: addrs, _ :: vs, c + 1, ty, kind, a, v, h1, h2, h3 => by
    simp only [List.getElem?_cons_succ] at h1 h2 h3
    simp only [placedCells, List.getElem?_cons_succ]
    rw [placedCells_getElem? (n + 1) cs addrs vs c ty kind a v h1 h2 h3]
    simp only [Nat.add_assoc, Nat.add_comm 1 c]
  | _, [], _, _, _, _, _, _, _, h1, _, _ => by simp at h1
  | _, _ :: _, [], _, _, _, _, _, _, _, h2, _ => by simp at h2
  | _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h3 => by simp at h3

/-- The pointer to cell `c`. -/
theorem cellPtrs_getD : ∀ (n : Nat) (addrs : List Int) (c : Nat) (a : Int), addrs[c]? = some a →
    (cellPtrs n addrs).getD c default = ⟨a, some (⟨n + c⟩, ())⟩
  | n, a' :: addrs, 0, a, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | n, _ :: addrs, c + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [cellPtrs, List.getD_cons_succ, cellPtrs_getD (n + 1) addrs c a h, Nat.add_assoc,
      Nat.add_comm 1 c]
  | _, [], _, _, h => by simp at h

/-- An array of `n` integers of type `it`: `it.size * n` bytes, aligned as `it`. -/
theorem sizeAlign_intArray (it : IntType) (n : Nat) :
    sizeAlign (.Array (.Int it) n) = .ok (it.size * n, it.align T) := by
  simp [sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
    LayoutStrategy.align?, unwrapOr]
  rfl

/-- A reference to a sized pointee (`size`, `align`), pointing to the start of a live allocation
`k` that holds it, is well-formed and encodes to one word. -/
theorem valueOk_thinPtr (M : Machine BasicMemory) (mu : Mutability) (pt : PointeeInfo) (s al : Nat)
    (hl : pt.layout = .Sized s al) (hinh : pt.inhabited = true) (k : Nat) (alloc : Allocation)
    (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (hsz : s ≤ alloc.data.size) (hfit : AddrFit s al alloc.addr)
    (hisz : Int.inBounds s .Signed T.PTR_SIZE = true) :
    M.check_value (.Ptr ⟨⟨alloc.addr, some (⟨k⟩, ())⟩, none⟩) (.Ptr (.Ref mu pt)) = .ok () ∧
      ∃ bs, (Ty.Ptr (.Ref mu pt)).encode (P := BasicProvenance)
          (.Ptr ⟨⟨alloc.addr, some (⟨k⟩, ())⟩, none⟩) = .ok bs ∧
        bs.length = cellSize (.Ptr (.Ref mu pt)) := by
  obtain ⟨h0, hal, hb⟩ := hfit
  have hba : Int.inBounds alloc.addr .Unsigned T.PTR_SIZE = true := by
    rw [Int.inBounds_eq_fast] at hb ⊢
    simp only [Int.inBoundsFast, decide_eq_true_eq, Bool.and_eq_true] at hb ⊢
    omega
  have hs := Nat.not_lt.mpr hsz
  have hne := Int.ne_of_gt h0
  constructor
  · simp [Allocation.size, hba, hs, hne, hisz, Machine.check_value, Machine.check_ptr, Machine.check_ptr_metadata,
      PtrType.meta_kind, hl, LayoutStrategy.meta_kind, ensureElseUB, Machine.compute_size, Machine.compute_align,
      Machine.compute_size_and_align, hinh, hal, ConcurrentMemory.dereferenceable,
      basicMemory_dereferenceable, BasicMemory.check_ptr, hk, hlive]
    by_cases h : s = 0 <;> simp only [h, ite_true, ite_false] <;> rfl
  · have hb2 := hba
    rw [Int.inBounds_eq_fast] at hb2
    simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64, Size.bits, Nat.reduceMul, Int.reducePow,
      Bool.and_eq_true, decide_eq_true_eq] at hb2
    obtain ⟨tb, htb, htl⟩ := Init.encode_ptr_ok ⟨alloc.addr, some (⟨k⟩, ())⟩ hb2.1 hb2.2
    refine ⟨tb, ?_, ?_⟩
    · simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, hl, LayoutStrategy.meta_kind, htb]
    · rw [htl]
      simp [cellSize, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
        LayoutStrategy.align?, unwrapOr, PtrType.meta_kind, hl, LayoutStrategy.meta_kind]
      rfl

/-! ## Mutable slices of integers and `()` results: reading the results -/

/-- A type `sizeAlign` sizes has that size, whatever `expectSize`'s message. -/
theorem expectSize_of_sizeAlign {ty : Ty} {s a : Nat} (h : sizeAlign ty = .ok (s, a)) (msg : String) :
    ty.expectSize msg = .ok s := by
  simp only [sizeAlign, Ty.expectSize, Ty.expectAlign, unwrapOr] at h ⊢
  cases hs : (ty.layout T).size? <;> cases ha : (ty.layout T).align? <;>
    simp_all [bind, Except.bind, pure, Except.pure, specPanic]

/-- **`read` of a value at the start of a live allocation that holds exactly its bytes**: `bs`
decodes to `v` at `ty`, and `v` is well-formed in `m`. For any type, sized or zero-sized. -/
theorem read_of_decode (m : Machine BasicMemory) (o : Oracle) (k : Nat) (alloc : Allocation)
    (ty : Ty) (s a : Nat) (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance))
    (hsa : sizeAlign ty = .ok (s, a))
    (hk : m.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (hal : Align.isAligned a alloc.addr = true)
    (hdata : alloc.data = bs.toArray) (hlen : bs.length = s)
    (hdec : ty.decode bs = .ok (some v)) (hcv : m.check_value v ty = .ok ()) :
    read m o ⟨alloc.addr, some (⟨k⟩, ())⟩ ty = .ok v := by
  simp only [read, hsa, bind, Except.bind]
  show ((Machine.typed_load _ _ _ _).run' o m).1 = _
  have hes := expectSize_of_sizeAlign hsa "the callers ensure `ty` is sized"
  have hsize : ((alloc.size : Nat) : Int) = (s : Int) := by
    simp [Allocation.size, hdata, hlen]
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = .ok x := fun _ => rfl
  simp only [Machine.typed_load, MachineM.run'_bind, MachineM.run'_liftResult, hes,
    MachineM.bindK_ok, Machine.run'_memLoad, basicMemory_load, BasicMemory.load, hal,
    Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind, BasicMemory.check_ptr]
  have hcv' : ∀ m' : Machine BasicMemory, m'.prog = m.prog → m'.vtable_ptrs = m.vtable_ptrs →
      m'.mem.memory = m.mem.memory → m'.check_value v ty = .ok () := fun m' h1 h2 h3 => by
    rw [check_value_congr m m' h1 h2 (by rw [h3]), hcv]
  by_cases hs0 : s = 0
  · subst hs0
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hbs
    simp only [MemM.run'_get, MachineM.bindK_ok, ite_true, hpure, MemM.run'_pure,
      MemM.run'_ofResult, MachineM.mapK, hdec]
    simp only [MachineM.run'_bind, MachineM.run'_get, MachineM.bindK_ok, MachineM.run'_liftResult]
    rw [hcv'] <;> rfl
  · have hne : ¬ (s = 0) := hs0
    simp only [MemM.run'_get, MachineM.bindK_ok, hne, ite_false, hk, hlive, Bool.not_true,
      Bool.false_eq_true, sub_self, hsize, lt_self_iff_false, decide_false, zero_add,
      gt_iff_lt, Bool.or_self, MemM.run'_ofResult, Int.toNat_zero, MachineM.mapK]
    simp only [hpure, MachineM.bindK_ok, MemM.run'_get, hk, MemM.run'_ofResult, MemM.run'_modify,
      MemM.run'_pure, MemM.run'_bind, hdata, Nat.zero_add]
    have hext : bs.toArray.extract 0 s = bs.toArray := by rw [← hlen]; simp
    simp only [hext, List.toList_toArray, hdec]
    have hself : { alloc with data := bs.toArray } = alloc := by rw [← hdata]
    simp only [hself, AllocList.set_self _ _ _ hk, MachineM.bindK_ok, MachineM.run'_bind,
      MachineM.run'_get, MachineM.run'_liftResult]
    rw [hcv'] <;> rfl


/-- Decoding the encoding of an integer gives it back, and it is representable. -/
theorem decodeInt_of_encode {it : IntType} {v : Int} {bs : List (AbstractByte BasicProvenance)}
    (henc : encodeInt it v = .ok bs) (hsz : 0 < it.size) :
    decodeInt it bs = .ok (some (.Int v)) ∧ it.can_represent v = true := by
  obtain ⟨data, hd, rfl⟩ : ∃ data, T.ENDIANNESS.encode it.signed it.size v = some data ∧
      bs = data.map (AbstractByte.Init · none) := by
    simp only [encodeInt, unwrapOr] at henc
    cases hd : T.ENDIANNESS.encode it.signed it.size v with
    | none => simp [hd, specPanic] at henc
    | some data => simp only [hd] at henc; cases henc; exact ⟨data, rfl, rfl⟩
  have hlen : data.length = it.size := Endianness.encode_length hd
  have hmapM : ∀ l : List UInt8,
      (List.map (fun x => (AbstractByte.Init x none : AbstractByte BasicProvenance)) l).mapM
        AbstractByte.data = some l := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih => simp [List.mapM_cons, AbstractByte.data] at ih ⊢; simp [ih]
  have hdec : T.ENDIANNESS.decode it.signed data = v := decode_encode hsz hd
  refine ⟨?_, ?_⟩
  · simp only [decodeInt, List.length_map, hlen, bne_self_eq_false, Bool.false_eq_true, ite_false, hmapM,
      Option.map_some, hdec]
    rfl
  · unfold IntType.can_represent
    cases hb : Int.inBounds v it.signed it.size
    · simp [Endianness.encode, hb] at hd
    · rfl

/-- The chunks the encoder of an array of integers makes: one per element, its encoding. -/
theorem mapM_encodeInt_chunks (it : IntType) :
    ∀ (ys : List Int) (chunks : List (List (AbstractByte BasicProvenance))),
    (ys.map Value.Int).mapM (fun value => do
        let bytes ← (Ty.Int it).encode value
        if (bytes.length != it.size) = true then do
            specPanic "encode of Type::Array: wrong element size"
            pure bytes
          else pure bytes) = .ok chunks →
    chunks.length = ys.length ∧ ∀ i (h₁ : i < ys.length) (h₂ : i < chunks.length),
      encodeInt it ys[i] = .ok chunks[i] ∧ chunks[i].length = it.size
  | [], chunks, h => by
    simp only [List.map_nil, List.mapM_nil] at h
    cases h; exact ⟨rfl, fun i h => by simp at h⟩
  | y :: ys, chunks, h => by
    simp only [List.map_cons, List.mapM_cons] at h
    cases he : encodeInt (P := BasicProvenance) it y with
    | error e =>
      simp [Ty.encode, he, bind, Except.bind] at h
    | ok bs =>
      by_cases hl : bs.length = it.size
      · have hrest : ∃ cs, (ys.map Value.Int).mapM (fun value => do
            let bytes ← (Ty.Int it).encode value
            if (bytes.length != it.size) = true then do
                specPanic "encode of Type::Array: wrong element size"
                pure bytes
              else pure bytes) = .ok cs ∧ chunks = bs :: cs := by
          simp only [Ty.encode, he, hl, bne_self_eq_false, Bool.false_eq_true, ite_false, bind,
            Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          · rename_i cs hcs; cases h; exact ⟨cs, hcs, rfl⟩
        obtain ⟨cs, hcs, rfl⟩ := hrest
        obtain ⟨hlen, hall⟩ := mapM_encodeInt_chunks it ys cs hcs
        refine ⟨by simp [hlen], ?_⟩
        intro i h₁ h₂
        cases i with
        | zero => exact ⟨he, hl⟩
        | succ i => exact hall i (by simpa using h₁) (by simpa using h₂)
      · simp [Ty.encode, he, hl, bind, Except.bind, specPanic, throwThe, MonadExceptOf.throw] at h



/-- Chunk `i` of a flattened list of chunks of length `s`. -/
theorem subslice_flatten {α : Type} (s : Nat) : ∀ (chunks : List (List α)), (∀ c ∈ chunks, c.length = s) →
    ∀ i (h : i < chunks.length), subsliceWithLength chunks.flatten (i * s) s = chunks[i]
  | [], _, i, h => by simp at h
  | c :: cs, hc, 0, _ => by
    simp [subsliceWithLength, hc c (List.mem_cons_self ..)]
  | c :: cs, hc, i + 1, h => by
    have hl := hc c (List.mem_cons_self ..)
    have ih := subslice_flatten s cs (fun d hd => hc d (List.mem_cons_of_mem _ hd)) i (by simpa using h)
    simp only [subsliceWithLength, List.flatten_cons] at ih ⊢
    rw [show (i + 1) * s = c.length + i * s by rw [hl, Nat.succ_mul, Nat.add_comm], List.drop_length_add_append]
    simpa using ih

/-- `mapM` over `List.range n` of a function that succeeds below `n`. -/
theorem mapM_range_ok {β ε : Type} (n : Nat) (f : Nat → Except ε β) (g : Nat → β)
    (h : ∀ i < n, f i = .ok (g i)) : (List.range n).mapM f = .ok ((List.range n).map g) := by
  have : ∀ l : List Nat, (∀ i ∈ l, f i = .ok (g i)) → l.mapM f = .ok (l.map g) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      simp only [List.mapM_cons, hl a (List.mem_cons_self ..), ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)),
        List.map_cons]
      rfl
  exact this _ (fun i hi => h i (List.mem_range.mp hi))

/-- **Decoding an encoded array of integers gives it back**, every element representable. -/
theorem decode_intArray {it : IntType} {ys : List Int} {bs : List (AbstractByte BasicProvenance)}
    (henc : (Ty.Array (.Int it) ys.length).encode (.Tuple (ys.map .Int)) = .ok bs) (hsz : 0 < it.size) :
    (Ty.Array (.Int it) ys.length).decode bs = .ok (some (.Tuple (ys.map .Int))) ∧
      (∀ y ∈ ys, it.can_represent y = true) ∧ bs.length = it.size * ys.length := by
  have hes : (Ty.Int it).expectSize "WF ensures array element is sized" = Except.ok it.size := by
    simp [Ty.expectSize, Ty.layout, LayoutStrategy.size?, unwrapOr]; rfl
  simp only [Ty.encode, List.length_map, bne_self_eq_false, Bool.false_eq_true, ite_false, hes] at henc
  have hbind : ∀ {β : Type} (f : Nat → Result β), (Except.ok it.size : Result Nat) >>= f = f it.size :=
    fun _ => rfl
  obtain ⟨chunks, hc, rfl⟩ : ∃ chunks, (ys.map Value.Int).mapM (fun value => do
        let bytes ← (Ty.Int it).encode value
        if (bytes.length != it.size) = true then do
            specPanic "encode of Type::Array: wrong element size"
            pure bytes
          else pure bytes) = .ok chunks ∧ bs = chunks.flatten := by
    rw [hbind] at henc
    have key : ∀ r : Result (List (List (AbstractByte BasicProvenance))),
        (do let chunks ← r; pure chunks.flatten) = Except.ok bs → ∃ cs, r = .ok cs ∧ bs = cs.flatten := by
      intro r h
      cases r with
      | error e => cases h
      | ok cs => cases h; exact ⟨cs, rfl, rfl⟩
    exact key _ henc
  obtain ⟨hlen, hall⟩ := mapM_encodeInt_chunks it ys chunks hc
  have hcl : ∀ c ∈ chunks, c.length = it.size := by
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
    exact (hall i (by omega) hi).2
  have hflat : chunks.flatten.length = it.size * ys.length := by
    have : ∀ (l : List (List (AbstractByte BasicProvenance))), (∀ c ∈ l, c.length = it.size) →
        l.flatten.length = it.size * l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c l ih =>
        intro h
        simp only [List.flatten_cons, List.length_append, h c (List.mem_cons_self ..),
          ih (fun d hd => h d (List.mem_cons_of_mem _ hd)), List.length_cons, Nat.mul_succ]
        omega
    rw [this chunks hcl, hlen]
  have hdec : ∀ i (h : i < ys.length), decodeInt it (subsliceWithLength chunks.flatten (i * it.size) it.size) =
      .ok (some (.Int ys[i])) := by
    intro i h
    rw [subslice_flatten it.size chunks hcl i (by omega)]
    exact (decodeInt_of_encode (hall i h (by omega)).1 hsz).1
  refine ⟨?_, ?_, hflat⟩
  · simp only [Ty.decode, hes, hflat, Int.toNat_natCast, hbind, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [mapM_range_ok _ _ (fun i => some (Value.Int (ys.getD i 0))) (fun i hi => by
      rw [hdec i hi, ← List.getElem_eq_getD])]
    have h1 : ∀ l : List Nat, (l.map (fun i => some (Value.Int (Provenance := BasicProvenance) (ys.getD i 0)))).mapM id =
        some (l.map fun i => Value.Int (ys.getD i 0)) := by
      intro l; induction l <;> simp_all [List.mapM_cons]
    have h2 : (List.range ys.length).map (fun i => Value.Int (Provenance := BasicProvenance) (ys.getD i 0)) =
        ys.map Value.Int := by
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      rw [← List.getElem_eq_getD]
    simp only [bind, Except.bind, pure, Except.pure, h1, h2, Option.map_some]
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (decodeInt_of_encode (hall i hi (by omega)).1 hsz).2



/-- The allocation `al`, at the pointer `p` (its start), live and aligned for `it`, holds the
integers `ys` of type `it`: the encoding of the array of them. -/
def IntsAt (it : IntType) (ys : List Int) (p : ThinPointer BasicProvenance) (al : Allocation) : Prop :=
  al.live = true ∧ p.addr = al.addr ∧ Align.isAligned (it.align T) al.addr = true ∧
    ∃ bs, (Ty.Array (.Int it) ys.length).encode (.Tuple (ys.map .Int)) = .ok bs ∧ al.data = bs.toArray

/-- **A cell holding integers**: `read` of the array of `ys.length` integers at the cell's pointer
gives `ys`. -/
theorem read_ints {m : Machine BasicMemory} {ps : List (ThinPointer BasicProvenance)}
    {cells : List Allocation} (hC : CellsAt m ps cells) {c : Nat} {al : Allocation}
    (hc : cells[c]? = some al) {it : IntType} {ys : List Int} (hI : IntsAt it ys (ps.getD c default) al)
    (hsz : 0 < it.size) (o : Oracle) :
    ∃ p, ps[c]? = some p ∧ read m o p (.Array (.Int it) ys.length) = .ok (.Tuple (ys.map .Int)) := by
  obtain ⟨a, k, hp, hk⟩ := hC c al hc
  refine ⟨_, hp, ?_⟩
  obtain ⟨hlive, ha, hal, bs, he, hdata⟩ := hI
  rw [List.getD_eq_getElem?_getD, hp] at ha
  simp only [Option.getD_some] at ha
  subst ha
  obtain ⟨hdec, hrep, hlen⟩ := decode_intArray he hsz
  exact read_of_decode m o k al _ _ _ _ bs (sizeAlign_intArray it ys.length) hk hlive hal hdata hlen hdec
    (valueOk_intArray m it ys hrep).1

/-- `()` takes no bytes, aligned to 1. -/
theorem sizeAlign_unit : sizeAlign unit_type = .ok (0, 1) := rfl

/-- **A `()` result**: after an `EntryExit` call, `read` of the return place gives `()`, and the
cells are at the pointers `r.1`. -/
theorem EntryExit.read_unit {prog : Program}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExit prog unit_type post r m) (o : Oracle) :
    ∃ cells, post r.1 (.Tuple []) cells ∧ CellsAt m r.1 cells ∧ read m o r.2 unit_type = .ok (.Tuple []) := by
  obtain ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, addrs, hp, he, -, -, hr, hal,
    hps, rfl⟩ := h
  cases v with
  | Tuple vs =>
    cases vs with
    | nil =>
      refine ⟨cells, hp, by rw [hps]; exact cellsAt_entryReturned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal, ?_⟩
      rw [hr]
      have hbs : bs = [] := by
        have h0 : Size.alignTo 0 1 = 0 := by decide
        simp [unit_type, Ty.encode, TupleHeadLayout.head_size_and_align, h0, pure, Except.pure] at he
        exact he
      subst hbs
      exact read_of_decode _ o (pre ++ cells).length ⟨_, raddr, cellAlign unit_type, .Stack, true, ()⟩ unit_type 0 1
        _ [] sizeAlign_unit (by simp [entryReturned, soloMachine, AllocList.ofArray]) rfl
        (by simp [Align.isAligned]) rfl rfl (by
          have h0 : Size.alignTo 0 1 = 0 := by decide
          simp [unit_type, Ty.decode, TupleHeadLayout.head_size_and_align, h0]; rfl)
        (by simp [unit_type, Machine.check_value]; rfl)
    | cons x xs => simp [unit_type, Ty.encode, specPanic] at he
  | _ => simp [unit_type, Ty.encode, specPanic] at he


/-! ## Integers and `bool`s behind mutable references: reading the results -/

/-- The allocation `al`, at the pointer `p` (its start), live and aligned for `ty`, holds the
value `v` of type `ty`: its encoding. -/
def ValAt (ty : Ty) (v : Val BasicMemory) (p : ThinPointer BasicProvenance) (al : Allocation) : Prop :=
  al.live = true ∧ p.addr = al.addr ∧ Align.isAligned (cellAlign ty) al.addr = true ∧
    ∃ bs, ty.encode v = .ok bs ∧ al.data = bs.toArray

/-- **A cell holding an integer or a `bool`**: `read` at the cell's pointer gives it. -/
theorem read_valAt {m : Machine BasicMemory} {ps : List (ThinPointer BasicProvenance)}
    {cells : List Allocation} (hC : CellsAt m ps cells) {c : Nat} {al : Allocation}
    (hc : cells[c]? = some al) {ty : Ty} {v : Val BasicMemory} (hI : ValAt ty v (ps.getD c default) al)
    (hty : (∃ it i, ty = .Int it ∧ v = .Int i ∧ 0 < it.size) ∨ (ty = .Bool ∧ ∃ b, v = .Bool b)) (o : Oracle) :
    ∃ p, ps[c]? = some p ∧ read m o p ty = .ok v := by
  obtain ⟨a, k, hp, hk⟩ := hC c al hc
  refine ⟨_, hp, ?_⟩
  obtain ⟨hlive, ha, hal, bs, he, hdata⟩ := hI
  rw [List.getD_eq_getElem?_getD, hp] at ha
  simp only [Option.getD_some] at ha
  subst ha
  rcases hty with ⟨it, i, rfl, rfl, hsz⟩ | ⟨rfl, b, rfl⟩
  · rw [cellAlign_int] at hal
    exact read_int m o k al it i bs hk hlive hal (by simpa only [Ty.encode] using he) hdata hsz
  · simp only [Ty.encode] at he
    cases he
    exact read_bool m o k al b hk hlive hdata

/-- **A cell holding a value of any type**: `read` at the cell's pointer gives it back when its
encoding decodes back and it is well-formed in `m` (a safe pointer's well-formedness depends on
the machine). -/
theorem read_valAt_of_encode {m : Machine BasicMemory} {ps : List (ThinPointer BasicProvenance)}
    {cells : List Allocation} (hC : CellsAt m ps cells) {c : Nat} {al : Allocation}
    (hc : cells[c]? = some al) {ty : Ty} {v : Val BasicMemory} (hI : ValAt ty v (ps.getD c default) al)
    {s : Nat} (hsa : sizeAlign ty = .ok (s, cellAlign ty))
    (hrt : ∀ bs, ty.encode v = .ok bs →
      bs.length = s ∧ ty.decode bs = .ok (some v) ∧ m.check_value v ty = .ok ()) (o : Oracle) :
    ∃ p, ps[c]? = some p ∧ read m o p ty = .ok v := by
  obtain ⟨a, k, hp, hk⟩ := hC c al hc
  refine ⟨_, hp, ?_⟩
  obtain ⟨hlive, ha, hal, bs, he, hdata⟩ := hI
  rw [List.getD_eq_getElem?_getD, hp] at ha
  simp only [Option.getD_some] at ha
  subst ha
  obtain ⟨hl, hdec, hcv⟩ := hrt bs he
  exact read_of_decode m o k al _ _ _ _ bs hsa hk hlive hal hdata hl hdec hcv

/-! ### Results of any type -/

/-- **A result of any type that decodes back from its encoding**: after an `EntryExit` call,
`read` of the return place gives the value the summary's postcondition accepts, and the cells
are at the pointers `r.1`. `hrt` is the round trip of `rty`'s values (as `post` sees them). -/
theorem EntryExit.read_of_roundtrip {prog : Program} {rty : Ty}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExit prog rty post r m) (s : Nat) (hsa : sizeAlign rty = .ok (s, cellAlign rty))
    (hrt : ∀ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)), rty.encode v = .ok bs →
      bs.length = s ∧ rty.decode bs = .ok (some v) ∧ ∀ M : Machine BasicMemory, M.check_value v rty = .ok ())
    (o : Oracle) :
    ∃ v cells, post r.1 v cells ∧ CellsAt m r.1 cells ∧ read m o r.2 rty = .ok v := by
  obtain ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, addrs, hp, he, hfit, -, hr, hal,
    hps, rfl⟩ := h
  obtain ⟨hl, hdec, hcv⟩ := hrt v bs he
  refine ⟨v, cells, hp, by rw [hps]; exact cellsAt_entryReturned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal, ?_⟩
  rw [hr]
  exact read_of_decode _ o (pre ++ cells).length ⟨bs.toArray, raddr, cellAlign rty, .Stack, true, ()⟩ rty s
    (cellAlign rty) v bs hsa (by simp [entryReturned, soloMachine, AllocList.ofArray]) rfl hfit.2.1 rfl hl hdec
    (hcv _)

/-! ### Round trip of tuples whose fields round-trip at disjoint offsets -/

/-- The encoding of an integer has its type's size. -/
theorem encodeInt_length {it : IntType} {v : Int} {bs : List (AbstractByte BasicProvenance)}
    (henc : encodeInt it v = .ok bs) : bs.length = it.size := by
  simp only [encodeInt, unwrapOr] at henc
  cases hd : T.ENDIANNESS.encode it.signed it.size v with
  | none => simp [hd, specPanic] at henc
  | some data =>
    simp only [hd] at henc; cases henc
    rw [List.length_map]; exact Endianness.encode_length hd

theorem getElem?_subsliceWithLength {α : Type} (l : List α) (o n i : Nat) :
    (subsliceWithLength l o n)[i]? = if i < n then l[o + i]? else none := by
  simp only [subsliceWithLength, List.getElem?_take, List.getElem?_drop]

theorem getElem?_writeSubsliceAtIndex {α : Type} (l e : List α) (o j : Nat) (ho : o + e.length ≤ l.length) :
    (writeSubsliceAtIndex l o e)[j]? = if j < o then l[j]? else if j < o + e.length then e[j - o]? else l[j]? := by
  simp only [writeSubsliceAtIndex, List.append_assoc]
  have htk : (l.take o).length = o := by simp; omega
  by_cases h1 : j < o
  · rw [List.getElem?_append_left (by omega)]; simp [h1]
  · rw [List.getElem?_append_right (by omega), htk]
    by_cases h2 : j < o + e.length
    · rw [List.getElem?_append_left (by omega)]; simp [h1, h2]
    · rw [List.getElem?_append_right (by omega)]; simp [h1, h2, List.getElem?_drop]; congr 1; omega

theorem length_writeSubsliceAtIndex {α : Type} (l e : List α) (o : Nat) (ho : o + e.length ≤ l.length) :
    (writeSubsliceAtIndex l o e).length = l.length := by
  simp [writeSubsliceAtIndex]; omega

theorem subslice_write_self {α : Type} (l e : List α) (o : Nat) (ho : o + e.length ≤ l.length) :
    subsliceWithLength (writeSubsliceAtIndex l o e) o e.length = e := by
  apply List.ext_getElem?; intro i
  rw [getElem?_subsliceWithLength, getElem?_writeSubsliceAtIndex _ _ _ _ ho]
  by_cases h : i < e.length
  · simp [h, show o + i - o = i by omega]
  · simp [h]

/-- **Writes at disjoint offsets do not disturb each other.** -/
theorem subslice_write_disjoint {α : Type} (l e : List α) (o o' n : Nat) (ho : o + e.length ≤ l.length)
    (hd : o' + n ≤ o ∨ o + e.length ≤ o') :
    subsliceWithLength (writeSubsliceAtIndex l o e) o' n = subsliceWithLength l o' n := by
  apply List.ext_getElem?; intro i
  rw [getElem?_subsliceWithLength, getElem?_subsliceWithLength, getElem?_writeSubsliceAtIndex _ _ _ _ ho]
  by_cases h : i < n
  · simp only [h, ite_true]
    rcases hd with hd | hd
    · simp [show o' + i < o by omega]
    · simp [show ¬ o' + i < o by omega, show ¬ o' + i < o + e.length by omega]
  · simp [h]

/-- The size of a sized type, in bytes (0 for an unsized one). -/
def _root_.MiniRust.Ty.sizeN (ty : Ty) : Nat := ((ty.layout T).size?).getD 0

/-- A type whose values round-trip through their `n`-byte encodings: the encoding has `n` bytes,
decodes back, and the value is well-formed in every machine. -/
def RoundTrips (ty : Ty) (n : Nat) : Prop :=
  ∀ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)), ty.encode v = .ok bs →
    bs.length = n ∧ ty.decode bs = .ok (some v) ∧ ∀ M : Machine BasicMemory, M.check_value v ty = .ok ()

theorem roundTrips_int {it : IntType} (hsz : 0 < it.size) : RoundTrips (.Int it) it.size := by
  intro v bs h
  cases v with
  | Int i =>
    simp only [Ty.encode] at h
    obtain ⟨hd, hr⟩ := decodeInt_of_encode h hsz
    refine ⟨encodeInt_length h, by simpa [Ty.decode] using hd, fun M => ?_⟩
    simp [Machine.check_value, hr, ensureElseUB]; rfl
  | _ => simp [Ty.encode, specPanic, throwThe, MonadExceptOf.throw] at h

theorem roundTrips_bool : RoundTrips .Bool 1 := by
  intro v bs h
  cases v with
  | Bool b =>
    simp only [Ty.encode] at h; cases h
    refine ⟨rfl, ?_, fun M => ?_⟩
    · cases b <;> simp [Ty.decode, decodeBool] <;> rfl
    · simp [Machine.check_value]; rfl
  | _ => simp [Ty.encode, specPanic, throwThe, MonadExceptOf.throw] at h

/-- Two fields whose bytes do not overlap. -/
def Disj (a b : Offset × Ty) : Prop := a.1 + a.2.sizeN ≤ b.1 ∨ b.1 + b.2.sizeN ≤ a.1

instance (a b : Offset × Ty) : Decidable (Disj a b) := by unfold Disj; infer_instance

/-- The encoder's fold over the fields: every field's bytes hold its encoding. -/
theorem tuple_fold (s : Nat) :
    ∀ (zs ds : List ((Offset × Ty) × Val BasicMemory)) (init out : List (AbstractByte BasicProvenance)),
    (∀ z ∈ zs, z.1.1 + z.1.2.sizeN ≤ s ∧ ∀ e, z.1.2.encode z.2 = .ok e → e.length = z.1.2.sizeN) →
    ((ds ++ zs).map Prod.fst).Pairwise Disj →
    init.length = s →
    (∀ d ∈ ds, ∃ e, d.1.2.encode d.2 = .ok e ∧ subsliceWithLength init d.1.1 d.1.2.sizeN = e) →
    zs.foldlM (fun bytes (z : (Offset × Ty) × Val BasicMemory) => do
        pure (writeSubsliceAtIndex bytes z.1.1 (← z.1.2.encode z.2))) init = .ok out →
    out.length = s ∧ ∀ d ∈ ds ++ zs, ∃ e, d.1.2.encode d.2 = .ok e ∧ subsliceWithLength out d.1.1 d.1.2.sizeN = e
  | [], ds, init, out, _, _, hl, hds, h => by
    simp only [List.foldlM_nil, List.append_nil] at h ⊢; cases h; exact ⟨hl, hds⟩
  | z :: zs, ds, init, out, hz, hp, hl, hds, h => by
    simp only [List.foldlM_cons] at h
    cases he : z.1.2.encode z.2 with
    | error err => simp [he, bind, Except.bind] at h
    | ok e =>
      simp only [he, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨hzs, hzrt⟩ := hz z (List.mem_cons_self ..)
      have hel : e.length = z.1.2.sizeN := hzrt _ he
      have hfit : z.1.1 + e.length ≤ init.length := by dsimp only [Offset, Size] at *; omega
      have hp' : ((ds ++ [z]) ++ zs).map Prod.fst |>.Pairwise Disj := by simpa using hp
      have hdz : ∀ d ∈ ds, Disj d.1 z.1 := by
        intro d hd
        rw [List.map_append, List.pairwise_append] at hp
        exact hp.2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem (List.mem_cons_self ..))
      have := tuple_fold s zs (ds ++ [z]) _ out (fun z' h' => hz z' (List.mem_cons_of_mem _ h')) hp'
        (by rw [length_writeSubsliceAtIndex _ _ _ hfit, hl]) ?_ h
      · simpa using this
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨e', he', hs'⟩ := hds d hd
          refine ⟨e', he', ?_⟩
          rw [subslice_write_disjoint _ _ _ _ _ hfit (by rcases hdz d hd with h | h <;> (dsimp only [Offset, Size] at *; omega)), hs']
        · simp only [List.mem_singleton] at hd; subst hd
          exact ⟨e, he, by rw [← hel, subslice_write_self _ _ _ hfit]⟩

/-- The encoder's fold over the fields succeeds when every field encodes. -/
theorem tuple_fold_ok : ∀ (zs : List ((Offset × Ty) × Val BasicMemory)) (init : List (AbstractByte BasicProvenance)),
    (∀ z ∈ zs, ∃ e, z.1.2.encode z.2 = .ok e) →
    ∃ out, zs.foldlM (fun bytes (z : (Offset × Ty) × Val BasicMemory) => do
        pure (writeSubsliceAtIndex bytes z.1.1 (← z.1.2.encode z.2))) init = .ok out
  | [], init, _ => ⟨init, rfl⟩
  | z :: zs, init, h => by
    obtain ⟨e, he⟩ := h z (List.mem_cons_self ..)
    obtain ⟨out, ho⟩ := tuple_fold_ok zs (writeSubsliceAtIndex init z.1.1 e)
      (fun z' h' => h z' (List.mem_cons_of_mem _ h'))
    exact ⟨out, by simp only [List.foldlM_cons, he, bind, Except.bind, pure, Except.pure]; exact ho⟩

theorem foldlM_attach_zip {α β γ δ : Type} (l : List α) (vs : List β) (init : γ)
    (F : γ → {x // x ∈ l} × β → Except δ γ) (G : γ → α × β → Except δ γ)
    (hF : ∀ b x v, F b (x, v) = G b (x.1, v)) :
    (l.attach.zip vs).foldlM F init = (l.zip vs).foldlM G init := by
  have : l.zip vs = (l.attach.zip vs).map (Prod.map Subtype.val id) := by
    rw [← List.zip_map_left]; simp
  rw [this, List.foldlM_map]
  congr 1; funext b x; obtain ⟨x, v⟩ := x; exact hF b x v

theorem mapM_attach_eq {α β δ : Type} (l : List α) (F : {x // x ∈ l} → Except δ β) (G : α → Except δ β)
    (hF : ∀ x, F x = G x.1) : l.attach.mapM F = l.mapM G := by
  have : F = G ∘ Subtype.val := funext hF
  subst this
  rw [← List.mapM_map]; simp

theorem mapM_zip_ok {α β δ : Type} (G : α → Except δ (Option β)) :
    ∀ (l : List α) (vs : List β), l.length = vs.length → (∀ p ∈ l.zip vs, G p.1 = .ok (some p.2)) →
    l.mapM G = .ok (vs.map some)
  | [], [], _, _ => rfl
  | a :: l, v :: vs, hl, h => by
    simp only [List.mapM_cons, h (a, v) (List.mem_cons_self ..),
      mapM_zip_ok G l vs (by simpa using hl) (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    rfl

theorem mapM_id_map_some {β : Type} : ∀ (vs : List β), (vs.map some).mapM id = some vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, List.mapM_cons, mapM_id_map_some vs]; rfl

theorem forIn_ok {γ δ : Type} : ∀ (l : List γ) (body : γ → PUnit → Except δ (ForInStep PUnit)),
    (∀ x ∈ l, body x () = .ok (.yield ())) → forIn l () body = .ok ()
  | [], _, _ => rfl
  | x :: l, body, h => by
    simp only [List.forIn_cons, h x (List.mem_cons_self ..)]
    exact forIn_ok l body (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem mem_zip_of_mem_zip_attach {α β : Type} {l : List α} {vs : List β} {v : β} {p : α} {h : p ∈ l}
    (hx : (v, ⟨p, h⟩) ∈ vs.zip l.attach) : (p, v) ∈ l.zip vs := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  simp only [List.getElem_zip, List.getElem_attach, Prod.mk.injEq, Subtype.mk.injEq] at he
  simp only [List.length_zip, List.length_attach] at hi
  apply List.mem_iff_getElem.mpr
  exact ⟨i, by simp; omega, by simp [List.getElem_zip, he.1, he.2]⟩

/-- **A tuple whose fields round-trip at disjoint offsets within its size round-trips.** -/
theorem roundTrips_tuple (fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hf : ∀ p ∈ fields, (p.2.layout T).size? = some p.2.sizeN ∧
      p.1 + p.2.sizeN ≤ head.head_size_and_align.1 ∧ RoundTrips p.2 p.2.sizeN)
    (hd : fields.Pairwise Disj) :
    RoundTrips (.Tuple fields head none) head.head_size_and_align.1 := by
  intro v bs h
  cases v with
  | Tuple values =>
    by_cases hlen : values.length = fields.length
    · simp only [Ty.encode, Option.isSome_none, Bool.false_eq_true, ite_false, hlen, bne_self_eq_false] at h
      rw [foldlM_attach_zip _ _ _ _ (fun bytes (z : (Offset × Ty) × Val BasicMemory) => do
        pure (writeSubsliceAtIndex bytes z.1.1 (← z.1.2.encode z.2))) (fun _ _ _ => rfl)] at h
      have hz : ∀ z ∈ fields.zip values, z.1.1 + z.1.2.sizeN ≤ head.head_size_and_align.1 ∧
          RoundTrips z.1.2 z.1.2.sizeN := fun z hz => (hf z.1 (List.of_mem_zip hz).1).2
      obtain ⟨hbl, hall⟩ := tuple_fold _ (fields.zip values) [] _ bs
        (fun z hz' => ⟨(hz z hz').1, fun e he => ((hz z hz').2 _ _ he).1⟩)
        (by rw [List.nil_append, List.map_fst_zip (by omega)]; exact hd) (by simp) (by simp) h
      simp only [List.nil_append] at hall
      have hfv : ∀ p ∈ fields.zip values, p.1.2.decode (subsliceWithLength bs p.1.1 p.1.2.sizeN) =
          .ok (some p.2) ∧ ∀ M : Machine BasicMemory, M.check_value p.2 p.1.2 = .ok () := by
        intro p hp
        obtain ⟨e, he, hs⟩ := hall p hp
        obtain ⟨-, hdec, hcv⟩ := (hz p hp).2 _ _ he
        exact ⟨by rw [hs, hdec], hcv⟩
      refine ⟨hbl, ?_, fun M => ?_⟩
      · simp only [Ty.decode, Option.isSome_none, Bool.false_eq_true, ite_false, hbl, bne_self_eq_false]
        rw [mapM_attach_eq fields _ (fun p : Offset × Ty => do
            let sz ← p.2.expectSize "WF ensures all sized tuple fields are sized"
            p.2.decode (subsliceWithLength bs p.1 sz)), mapM_zip_ok _ fields values hlen.symm ?_]
        · show (Except.ok (values.map some) >>= _ : Result _) = _
          simp only [bind, Except.bind, mapM_id_map_some]; rfl
        rotate_left
        · intro x; rfl
        · intro p hp
          have hsz : p.1.2.expectSize "WF ensures all sized tuple fields are sized" = .ok p.1.2.sizeN := by
            simp only [Ty.expectSize, (hf p.1 (List.of_mem_zip hp).1).1, unwrapOr]; rfl
          simp only [hsz, bind, Except.bind, (hfv p hp).1]
      · simp only [Machine.check_value, Option.isSome_none, Bool.false_eq_true, ite_false]
        have hens : ensureElseUB (values.length == fields.length) "Value::Tuple: invalid number of fields" =
            (.ok () : Result Unit) := by simp [hlen, ensureElseUB]; rfl
        rw [hens]
        simp only [bind, Except.bind]
        rw [forIn_ok]
        · rfl
        · intro x hx
          obtain ⟨v, ⟨p, hpf⟩⟩ := x
          have hp : (p, v) ∈ fields.zip values := mem_zip_of_mem_zip_attach hx
          simp only [(hfv _ hp).2 M]; rfl
    · simp [Ty.encode, hlen, specPanic, throwThe, MonadExceptOf.throw] at h
      cases h
  | _ => simp [Ty.encode, specPanic, throwThe, MonadExceptOf.throw] at h

theorem layout_size_int (it : IntType) : ((Ty.Int it).layout T).size? = some (Ty.Int it).sizeN := rfl
theorem layout_size_bool : (Ty.Bool.layout T).size? = some Ty.Bool.sizeN := rfl
theorem sizeN_int (it : IntType) : (Ty.Int it).sizeN = it.size := rfl
theorem sizeN_bool : Ty.Bool.sizeN = 1 := rfl
theorem layout_size_tuple (fs : List (Offset × Ty)) (h : TupleHeadLayout) :
    ((Ty.Tuple fs h none).layout T).size? = some (Ty.Tuple fs h none).sizeN := rfl
theorem sizeN_tuple (fs : List (Offset × Ty)) (h : TupleHeadLayout) :
    (Ty.Tuple fs h none).sizeN = h.head_size_and_align.1 := rfl

theorem sizeAlign_tuple (fs : List (Offset × Ty)) (h : TupleHeadLayout) :
    sizeAlign (.Tuple fs h none) = .ok h.head_size_and_align := rfl

/-- The result of a tuple type that round-trips (`roundTrips_tuple`). -/
theorem EntryExit.read_tuple {prog : Program} {fs : List (Offset × Ty)} {hd : TupleHeadLayout}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExit prog (.Tuple fs hd none) post r m)
    (hrt : RoundTrips (.Tuple fs hd none) hd.head_size_and_align.1) (o : Oracle) :
    ∃ v cells, post r.1 v cells ∧ CellsAt m r.1 cells ∧ read m o r.2 (.Tuple fs hd none) = .ok v :=
  h.read_of_roundtrip _ (by rw [sizeAlign_tuple]; rfl) hrt o

/-- `EntryExit.read_of_roundtrip` for `EntryExitH`: the machine's shape, the cells, and the
result `read` gives back. -/
theorem EntryExitH.read_of_roundtrip {prog : Program} {rty : Ty}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExitH prog rty post r m) (s : Nat) (hsa : sizeAlign rty = .ok (s, cellAlign rty))
    (hrt : RoundTrips rty s) (o : Oracle) :
    ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)) (pre cells junk : List Allocation)
      (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
      (vp : Map VTableName (ThinPointer BasicProvenance)) (acc : List Access)
      (cf : StackFrame BasicMemory) (nb : BbName) (out : String) (c : Nat) (raddr : Int),
      post r.1 v cells (pre.length + cells.length + 1) junk ∧ CellsAt m r.1 cells ∧
      read m o r.2 rty = .ok v ∧ r.2 = ⟨raddr, some (⟨(pre ++ cells).length⟩, ())⟩ ∧
      m = entryReturned prog gp fp vp pre cells rty bs raddr junk acc cf [] nb out c := by
  obtain ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, addrs, hp, he, hfit, hr, hal,
    hps, rfl⟩ := h
  obtain ⟨hl, hdec, hcv⟩ := hrt v bs he
  refine ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, hp,
    by rw [hps]; exact cellsAt_entryReturned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal, ?_, hr, rfl⟩
  rw [hr]
  exact read_of_decode _ o (pre ++ cells).length ⟨bs.toArray, raddr, cellAlign rty, .Stack, true, ()⟩ rty s
    (cellAlign rty) v bs hsa (by simp [entryReturned, soloMachine, AllocList.ofArray]) rfl hfit.2.1 rfl hl hdec
    (hcv _)


/-! ### Storing one integer into a cell holding integers -/

/-- `mapM` in `Except` of a list with one element replaced, whose new image is `b`. -/
theorem mapM_set_ok {α β ε : Type} (f : α → Except ε β) (a : α) (b : β) (hb : f a = .ok b) :
    ∀ (l : List α) (cs : List β) (i : Nat), l.mapM f = .ok cs → (l.set i a).mapM f = .ok (cs.set i b)
  | [], cs, i, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | x :: l, cs, i, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok c =>
      cases hl : l.mapM f with
      | error e => simp [hx, hl, bind, Except.bind] at h
      | ok cs' =>
        simp only [hx, hl, bind, Except.bind, pure, Except.pure] at h
        cases h
        cases i with
        | zero => simp [List.mapM_cons, hb, hl, bind, Except.bind, pure, Except.pure]
        | succ i =>
          simp [List.mapM_cons, hx, mapM_set_ok f a b hb l cs' i hl, bind, Except.bind, pure, Except.pure]

/-- Writing `n` bytes of `B` at offset `off` of an array: the positions `off .. off + n` get them,
the others stay. -/
theorem foldl_set_range {α : Type} [Inhabited α] (A B : Array α) (off : Nat) :
    ∀ n, off + n ≤ A.size → n ≤ B.size →
    ((List.range n).foldl (fun d i => d.set! (off + i) B[i]!) A).size = A.size ∧
    ∀ j, j < A.size → ((List.range n).foldl (fun d i => d.set! (off + i) B[i]!) A)[j]! =
      if off ≤ j ∧ j < off + n then B[j - off]! else A[j]!
  | 0, _, _ => by simp
  | n + 1, h1, h2 => by
    obtain ⟨hs, hg⟩ := foldl_set_range A B off n (by omega) (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fun d i => d.set! (off + i) B[i]!) A (List.range n) = F at hs hg ⊢
    rw [Array.set!_eq_setIfInBounds]
    refine ⟨by rw [Array.size_setIfInBounds, hs], fun j hj => ?_⟩
    have hj' : j < F.size := by omega
    rw [getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj'), Array.getElem_setIfInBounds hj']
    by_cases hjn : off + n = j
    · subst hjn; simp
    · rw [ite_eq_right hjn, ← getElem!_pos _ j hj', hg j hj]
      by_cases hlt : off ≤ j ∧ j < off + n
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- Writing the bytes `mid'` over the block `mid` (as long) of `pre ++ mid ++ post`. -/
theorem foldl_set_block {α : Type} [Inhabited α] (pre mid mid' post : List α) (h : mid'.length = mid.length) :
    (List.range mid'.toArray.size).foldl (fun d i => d.set! (pre.length + i) mid'.toArray[i]!)
      (pre ++ mid ++ post).toArray = (pre ++ mid' ++ post).toArray := by
  obtain ⟨hs, hg⟩ := foldl_set_range (pre ++ mid ++ post).toArray mid'.toArray pre.length mid'.toArray.size
    (by simp only [List.size_toArray, List.length_append, h]; omega) (le_refl _)
  apply Array.ext
  · rw [hs]; simp only [List.size_toArray, List.length_append, h]
  · intro j hj1 hj2
    have hj : j < (pre ++ mid ++ post).toArray.size := by rw [← hs]; exact hj1
    have := hg j hj
    rw [getElem!_pos _ j hj1] at this
    rw [this]
    have hm : mid'.toArray.size = mid'.length := List.size_toArray
    rw [hm]
    simp only [List.size_toArray, List.length_append] at hj hj2
    by_cases hb : pre.length ≤ j ∧ j < pre.length + mid'.length
    · rw [ite_eq_left hb, getElem!_pos _ _ (by rw [hm]; omega)]
      simp only [List.getElem_toArray]
      rw [List.getElem_append_left (by simp only [List.length_append, List.size_toArray] at *; omega), List.getElem_append_right (by omega)]
    · rw [ite_eq_right hb, getElem!_pos _ _ (by simp only [List.size_toArray, List.length_append]; omega)]
      simp only [List.getElem_toArray]
      by_cases hlt : j < pre.length
      · simp only [List.getElem_append, List.length_append, hlt, dite_true,
          show j < pre.length + mid.length by omega, show j < pre.length + mid'.length by omega]
      · rw [List.getElem_append_right (by simp only [List.length_append, List.size_toArray] at *; omega), List.getElem_append_right (by simp only [List.length_append, List.size_toArray] at *; omega)]
        simp only [List.length_append, h]

/-- `Ty.encode` of an array of integers, in terms of the `mapM` of its elements' encodings. -/
theorem encode_intArray_eq (it : IntType) (ys : List Int) :
    (Ty.Array (.Int it) ys.length).encode (.Tuple (ys.map .Int)) =
      (do let chunks ← (ys.map Value.Int).mapM (fun value => do
            let bytes ← (Ty.Int it).encode value
            if (bytes.length != it.size) = true then do
                specPanic "encode of Type::Array: wrong element size"
                pure bytes
              else pure bytes)
          pure chunks.flatten : Result (List (AbstractByte BasicProvenance))) := by
  have hes : (Ty.Int it).expectSize "WF ensures array element is sized" = Except.ok it.size := by
    simp [Ty.expectSize, Ty.layout, LayoutStrategy.size?, unwrapOr]; rfl
  simp only [Ty.encode, List.length_map, bne_self_eq_false, Bool.false_eq_true, ite_false, hes]
  rfl

/-- **Storing one integer into an encoded array of integers**: the encoding of `ys` is
`pre ++ old ++ post`, with element `i`'s bytes `old` after `i * it.size` bytes, and the encoding
of `ys.set i y` is `pre ++ cs ++ post`, `cs` the encoding of `y`. -/
theorem encode_intArray_set {it : IntType} {ys : List Int} {bs cs : List (AbstractByte BasicProvenance)}
    {i : Nat} {y : Int}
    (henc : (Ty.Array (.Int it) ys.length).encode (.Tuple (ys.map .Int)) = .ok bs) (hi : i < ys.length)
    (hy : encodeInt it y = .ok cs) :
    ∃ pre old post : List (AbstractByte BasicProvenance), bs = pre ++ old ++ post ∧
      pre.length = i * it.size ∧ old.length = it.size ∧
      (Ty.Array (.Int it) (ys.set i y).length).encode (.Tuple ((ys.set i y).map .Int)) =
        .ok (pre ++ cs ++ post) := by
  rw [encode_intArray_eq] at henc ⊢
  have key : ∀ r : Result (List (List (AbstractByte BasicProvenance))),
      (do let chunks ← r; pure chunks.flatten) = Except.ok bs → ∃ ch, r = .ok ch ∧ bs = ch.flatten := by
    intro r h
    cases r with
    | error e => cases h
    | ok ch => cases h; exact ⟨ch, rfl, rfl⟩
  obtain ⟨chunks, hc, rfl⟩ := key _ henc
  obtain ⟨hlen, hall⟩ := mapM_encodeInt_chunks it ys chunks hc
  have hcl : cs.length = it.size := encodeInt_length hy
  generalize hF : (fun value => do
        let bytes ← (Ty.Int it).encode value
        if (bytes.length != it.size) = true then do
            specPanic "encode of Type::Array: wrong element size"
            pure bytes
          else pure bytes : Value BasicProvenance → Result (List (AbstractByte BasicProvenance))) = F at hc ⊢
  have e_bind : ∀ {α β ε : Type} (a : α) (f : α → Except ε β), (Except.ok a >>= f) = f a := fun _ _ => rfl
  have hf : F (.Int y) = .ok cs := by
    rw [← hF]
    simp only [Ty.encode, hy, e_bind, hcl, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rfl
  have hset := mapM_set_ok F _ _ hf _ _ i hc
  rw [← List.map_set] at hset
  have hchunk : ∀ c ∈ chunks, c.length = it.size := by
    intro c hc'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    exact (hall j (by omega) hj).2
  have hpre : (chunks.take i).flatten.length = i * it.size := by
    have : ∀ (l : List (List (AbstractByte BasicProvenance))), (∀ c ∈ l, c.length = it.size) →
        l.flatten.length = l.length * it.size := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c l ih =>
        intro h
        simp only [List.flatten_cons, List.length_append, h c (List.mem_cons_self ..),
          ih (fun d hd => h d (List.mem_cons_of_mem _ hd)), List.length_cons, Nat.succ_mul]
        omega
    rw [this _ (fun c hc' => hchunk c (List.mem_of_mem_take hc')), List.length_take]
    rw [Nat.min_eq_left (by omega)]
  have hsplit : chunks = chunks.take i ++ chunks[i]'(by omega) :: chunks.drop (i + 1) := by simp
  refine ⟨(chunks.take i).flatten, chunks[i]'(by omega), (chunks.drop (i + 1)).flatten, ?_, hpre,
    (hall i hi (by omega)).2, ?_⟩
  · conv => lhs; rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  · rw [hset]
    rw [List.set_eq_take_append_cons_drop]
    simp only [show i < chunks.length by omega, ite_true]
    simp

/-- **A cell holding integers, after one of them is overwritten**: the bytes of `y` written at
element `i` (as `BasicMemory::store` writes them) make it hold `ys.set i y`. -/
theorem IntsAt.set {it : IntType} {ys : List Int} {p : ThinPointer BasicProvenance} {al : Allocation}
    {i : Nat} {y : Int} {cs : List (AbstractByte BasicProvenance)}
    (hI : IntsAt it ys p al) (hi : i < ys.length) (hy : encodeInt it y = .ok cs) :
    IntsAt it (ys.set i y) p
      { al with data := ((List.range cs.toArray.size).foldl
          (fun d j => d.set! (i * it.size + j) cs.toArray[j]!) al.data) } := by
  obtain ⟨hlive, hpa, halign, bs, henc, hdata⟩ := hI
  obtain ⟨pre, old, post, rfl, hpre, hold, henc'⟩ := encode_intArray_set henc hi hy
  have hcl : cs.length = old.length := by rw [encodeInt_length hy, hold]
  refine ⟨hlive, hpa, halign, pre ++ cs ++ post, henc', ?_⟩
  simp only [hdata, ← hpre]
  exact foldl_set_block pre old cs post hcl

/-- **`BasicMemory::store` of one integer into a cell holding integers**: at element `i` (offset
`i * it.size`, aligned), the store succeeds and the cell holds `ys.set i y`. -/
theorem store_intsAt (mem : BasicMemory) (k : Nat) (alloc : Allocation) (algn : Align)
    {it : IntType} {ys : List Int} {p : ThinPointer BasicProvenance}
    {i : Nat} {y : Int} {cs : List (AbstractByte BasicProvenance)}
    (hk : mem.allocations.arr[k]? = some alloc) (hI : IntsAt it ys p alloc) (hi : i < ys.length)
    (hy : encodeInt it y = .ok cs) (hsz : 0 < it.size)
    (hal : Align.isAligned algn (alloc.addr + (i * it.size : Nat)) = true) :
    ∃ alloc' : Allocation,
      (BasicMemory.store ⟨alloc.addr + (i * it.size : Nat), some (⟨k⟩, ())⟩ cs.toArray algn
          (fun e _ _ => pure e)).run' mem =
        (.ok (), { mem with allocations := mem.allocations.set k alloc' }) ∧
      IntsAt it (ys.set i y) p alloc' ∧ alloc'.addr = alloc.addr ∧ alloc'.align = alloc.align ∧
      alloc'.kind = alloc.kind ∧ alloc'.live = alloc.live ∧ alloc'.data.size = alloc.data.size := by
  have hI' := hI.set hi hy
  obtain ⟨hlive, -, -, bs, henc, hdata⟩ := hI
  obtain ⟨-, -, hbl⟩ := decode_intArray henc hsz
  have hcl : cs.length = it.size := encodeInt_length hy
  have hoff : alloc.addr + ((i * it.size : Nat) : Int) - alloc.addr = ((i * it.size : Nat) : Int) := by
    rw [Int.add_comm, Int.add_sub_cancel]
  have hsize : alloc.data.size = it.size * ys.length := by rw [hdata, List.size_toArray, hbl]
  have hin : i * it.size + it.size ≤ it.size * ys.length := by
    rw [Nat.mul_comm it.size]; exact Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right _ hi)
  refine ⟨_, ?_, hI', rfl, rfl, rfl, rfl, ?_⟩
  · simp only [BasicMemory.store, hal, Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind,
      MemM.run'_get, MemM.run'_ofResult, BasicMemory.check_ptr, MachineM.bindK_ok, hk, hlive,
      Allocation.size, hoff, List.size_toArray, hcl, hsize]
    simp (config := {decide := true}) only [Int.natCast_nonneg, Int.not_lt.mpr, decide_false,
      Bool.false_or, Bool.false_eq_true, ite_false,
      show ¬ (((i * it.size : Nat) : Int) + (it.size : Int) > ((it.size * ys.length : Nat) : Int)) by omega]
    rw [show (pure (some ((⟨k⟩ : AllocId), (), Int.toNat ((i * it.size : Nat) : Int))) : Result _) =
      .ok (some ((⟨k⟩ : AllocId), (), i * it.size)) by simp; rfl]
    have hs0 : ¬ it.size = 0 := Nat.pos_iff_ne_zero.mp hsz
    simp only [hs0, ite_false, MachineM.bindK_ok, MemM.run'_bind, MemM.run'_get, hk, MemM.run'_ofResult,
      MemM.run'_modify]
    rw [show (pure alloc.extra : Result Unit) = .ok alloc.extra from rfl, MachineM.bindK_ok]
    simp [hlive]
  · obtain ⟨hs, -⟩ := foldl_set_range alloc.data cs.toArray (i * it.size) cs.toArray.size
      (by simp [hcl]; omega) (le_refl _)
    exact hs

end Entry
end MiniRust
