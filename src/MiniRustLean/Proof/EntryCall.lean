import MiniRustLean.Proof.EntrySummary

/-!
# The entry function's summary from a summary in the call form, with arguments in cells

`EntrySummaryH` speaks of `entryMachine`, whose allocations are a term over the image. A summary of a
function is proved in the call form (`Proof/Call.lean`): the caller's allocations are a list `A`, then
the callee's locals. `EntrySummaryH.of_call` connects the two once for every image (`ArgsSummary.entry`
does it for arguments without cells): the caller's allocations are `A`, those before the call (`pre`)
then the arguments' cells, followed by the return place (allocation `A.length`); the callee may change
the cells, and leaves `A'`, equal to `A` below `pre`. What the postcondition is given of `A'` are the
cells, `A'.drop pre.length`.
-/

namespace MiniRust
namespace Entry

open Init (AddrFit)

/-- The arguments' cells of the image `img`, placed from allocation `n` on at `addrs`: the
allocations between the caller's own and the return place in `entryMachine`. -/
def imageCells (img : Image BasicMemory) (n : Nat) (addrs : List Int) : List Allocation :=
  (placedCells n img.cells addrs (img.contents (cellPtrs n addrs))).map filledAlloc

/-- The allocations of the entry function's argument locals `lts` at `addrs`, holding `vs`. -/
def argLocals : List (LocalName × Ty) → List Int → List (Val BasicMemory) → List Allocation
  | q :: lts, a :: addrs, v :: vs =>
    ⟨(encBytes q.2 v).toArray, a, cellAlign q.2, .Stack, true, ()⟩ :: argLocals lts addrs vs
  | _, _, _ => []

theorem placedCells_argLocals : ∀ (lts : List (LocalName × Ty)) (addrs : List Int)
    (vs : List (Val BasicMemory)) (n : Nat),
    (placedCells n (lts.map fun q => (q.2, .Stack)) addrs vs).map filledAlloc = argLocals lts addrs vs
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | q :: lts, a :: addrs, v :: vs, n => by
    simp only [List.map_cons, placedCells, argLocals, filledAlloc, placedCells_argLocals lts addrs vs]

/-- **`ArgsSummary` from the call form with the arguments' allocations as `argLocals`** (arguments
without cells): the callee's return local at `x0` and its argument locals at `xs`, as a list the call
tactics and the summaries' statements have, instead of `cellAllocs` and `placedCells`. -/
theorem ArgsSummary.of_call {prog : Program} {fe : Function} {rty : Ty} {lts : List (LocalName × Ty)}
    {vs : List (Val BasicMemory)} {post : Val BasicMemory → Prop}
    (h : ∀ (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
      (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
      (pre : List Allocation) (r : Nat) (raddr : Int) (acc : List Access) (cf : StackFrame BasicMemory)
      (callers : List (StackFrame BasicMemory)) (out : String) (c : Nat) (x0 : Int) (xs : List Int)
      (nb : BbName) (ub : Option BbName),
      (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre →
      RetSlot pre r raddr (cellSize rty) (cellAlign rty) → AddrFit (cellSize rty) (cellAlign rty) raddr →
      AddrFit (cellSize rty) (cellAlign rty) x0 →
      List.Forall₂ (fun q a => AddrFit (cellSize q.2) (cellAlign q.2) a) lts xs →
      Reaches o
        (fun m => ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)), post v ∧
          rty.encode v = .ok bs ∧ CallExit prog gp fp vp pre r raddr (cellAlign rty) bs.toArray cf callers nb out m)
        (fun _ _ => False)
        (soloMachine prog gp fp vp
          (pre ++ ⟨Array.replicate (cellSize rty) .Uninit, x0, cellAlign rty, .Stack, true, ()⟩ ::
            argLocals lts xs vs)
          acc (entryFrame fe lts pre.length (x0 :: xs) (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩ :: cf :: callers)
          out c)) :
    ArgsSummary prog fe rty lts vs post := by
  intro o gp fp vp pre r raddr acc cf callers out c laddrs nb ub hfn hgl hslot hret hlocs
  obtain ⟨x0, xs, rfl, h0, hxs⟩ : ∃ x0 xs, laddrs = x0 :: xs ∧
      AddrFit (cellSize rty) (cellAlign rty) x0 ∧
      List.Forall₂ (fun q a => AddrFit (cellSize q.2) (cellAlign q.2) a) lts xs := by
    simp only [localCells] at hlocs
    rcases hlocs with _ | ⟨h0, hr⟩
    exact ⟨_, _, rfl, h0, by simpa [List.forall₂_map_left_iff] using hr⟩
  have := h o gp fp vp pre r raddr acc cf callers out c x0 xs nb ub hfn hgl hslot hret h0 hxs
  simpa only [List.take_succ_cons, List.take_zero, List.tail_cons, cellAllocs, placedCells_argLocals,
    List.append_assoc, List.cons_append, List.nil_append] using this

/-- **`EntrySummaryH` from the call form.** For every caller, with `A` its allocations and the
arguments' cells, the return place at `raddr` (allocation `A.length`), the callee's return local
at `x0` and its argument locals at `xs`: from the machine right after the call, every run
reaches the callee's return, the allocations below the return place now `A'`, unchanged below the
cells, with the postcondition on the cells. -/
theorem EntrySummaryH.of_call {prog : Program} {fe : Function} {rty : Ty} {lts : List (LocalName × Ty)}
    {img : Image BasicMemory}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop}
    (hcon : ∀ ps : List (ThinPointer BasicProvenance), (img.contents ps).length = img.cells.length)
    (h : ∀ (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
      (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
      (pre : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory)
      (callers : List (StackFrame BasicMemory)) (out : String) (c : Nat) (addrs : List Int)
      (raddr x0 : Int) (xs : List Int) (nb : BbName) (ub : Option BbName) (A : List Allocation),
      (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre → CellsFit img.cells addrs →
      A = pre ++ imageCells img pre.length addrs → A.length = pre.length + img.cells.length →
      AddrFit (cellSize rty) (cellAlign rty) raddr → AddrFit (cellSize rty) (cellAlign rty) x0 →
      List.Forall₂ (fun q a => AddrFit (cellSize q.2) (cellAlign q.2) a) lts xs →
      Reaches o
        (fun m => ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance))
          (A' junk : List Allocation) (acc' : List Access) (out' : String) (c' : Nat),
          A'.length = A.length ∧ (∀ i, i < pre.length → A'[i]? = A[i]?) ∧
          post (cellPtrs pre.length addrs) v (A'.drop pre.length) (A.length + 1) junk ∧
          rty.encode v = .ok bs ∧
          m = soloMachine prog gp fp vp (A' ++ ⟨bs.toArray, raddr, cellAlign rty, .Stack, true, ()⟩ :: junk)
            acc' ({ cf with next_block := nb, next_stmt := 0 } :: callers) out' c')
        (fun _ _ => False)
        (soloMachine prog gp fp vp
          (A ++ [⟨Array.replicate (cellSize rty) .Uninit, raddr, cellAlign rty, .Stack, true, ()⟩] ++
            ⟨Array.replicate (cellSize rty) .Uninit, x0, cellAlign rty, .Stack, true, ()⟩ ::
              argLocals lts xs (img.args (cellPtrs pre.length addrs)))
          acc (entryFrame fe lts (A.length + 1) (x0 :: xs) (some nb) ub ⟨raddr, some (⟨A.length⟩, ())⟩ ::
            cf :: callers) out c)) :
    EntrySummaryH prog fe rty lts img post := by
  intro o gp fp vp pre acc cf callers out c addrs raddr laddrs nb ub hfn hgl hcells hret hlocs
  obtain ⟨x0, xs, rfl, h0, hxs⟩ : ∃ x0 xs, laddrs = x0 :: xs ∧
      AddrFit (cellSize rty) (cellAlign rty) x0 ∧
      List.Forall₂ (fun q a => AddrFit (cellSize q.2) (cellAlign q.2) a) lts xs := by
    simp only [localCells] at hlocs
    rcases hlocs with _ | ⟨h0, hr⟩
    exact ⟨_, _, rfl, h0, by simpa [List.forall₂_map_left_iff] using hr⟩
  have hAl : (pre ++ imageCells img pre.length addrs).length = pre.length + img.cells.length := by
    rw [List.length_append, imageCells, List.length_map,
      length_placedCells _ _ _ _ hcells.length_eq.symm (hcon _)]
  have := h o gp fp vp pre acc cf callers out c addrs raddr x0 xs nb ub _ hfn hgl hcells rfl hAl hret h0 hxs
  have hm : entryMachine prog gp fp vp pre acc cf callers out c fe rty lts img addrs raddr (x0 :: xs) nb ub =
      soloMachine prog gp fp vp
          ((pre ++ imageCells img pre.length addrs) ++
              [⟨Array.replicate (cellSize rty) .Uninit, raddr, cellAlign rty, .Stack, true, ()⟩] ++
            ⟨Array.replicate (cellSize rty) .Uninit, x0, cellAlign rty, .Stack, true, ()⟩ ::
              argLocals lts xs (img.args (cellPtrs pre.length addrs)))
          acc (entryFrame fe lts ((pre ++ imageCells img pre.length addrs).length + 1) (x0 :: xs) (some nb) ub
            ⟨raddr, some (⟨(pre ++ imageCells img pre.length addrs).length⟩, ())⟩ :: cf :: callers) out c := by
    simp only [entryMachine, imageCells, cellAllocs, List.tail_cons, List.take_succ_cons, List.take_zero,
      placedCells_argLocals, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
    simp only [← Nat.add_assoc, Nat.add_sub_cancel]
  rw [hm]
  refine this.mono ?_ (fun _ _ h => h)
  rintro m ⟨v, bs, A', junk, acc', out', c', hl, hsame, hp, he, rfl⟩
  have hle : pre.length ≤ A'.length := by rw [hl, hAl]; omega
  have hpre : A' = pre ++ A'.drop pre.length := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < pre.length
    · rw [List.getElem?_append_left hk, hsame k hk, List.getElem?_append_left hk]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop,
        show pre.length + (k - pre.length) = k by omega]
  have hd : (A'.drop pre.length).length = img.cells.length := by rw [List.length_drop, hl, hAl]; omega
  refine ⟨v, bs, A'.drop pre.length, junk, acc', out', c', ?_, he, hd, ?_⟩
  · rw [hd, ← hAl]; exact hp
  · rw [entryReturned, ← hpre]

/-- The bounds of `AddrFit` as `LocalAddr`'s three facts, for a type of `n` bytes aligned to `a`. -/
theorem AddrFit.of_cell {ty : Ty} {x : Int} {n a : Nat} (h : AddrFit (cellSize ty) (cellAlign ty) x)
    (hn : cellSize ty = n) (ha : cellAlign ty = a) :
    x % a = 0 ∧ 0 < x ∧ x + n < 18446744073709551616 := by
  subst hn ha; exact AddrFit.bounds h

end Entry
end MiniRust
