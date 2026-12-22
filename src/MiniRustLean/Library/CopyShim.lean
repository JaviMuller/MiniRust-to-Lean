import MiniRustLean.Library.BundlesVec
import MiniRustLean.Proof.Compose
import MiniRustLean.Library.VecCopy
import MiniRustLean.Proof.ElemAlign

/-!
# `copy_nonoverlapping::<T>`'s shim, for every `T`

`ptr::copy_nonoverlapping::<T>` ends in `minimize`'s shim `shim CopyNonOverlapping(T)` (patch 12; generic bundle
`CopyShim`, `rust/vec3.json` fn 505, 509, 513): `Assume`s of its preconditions (the count is at most `M`, the
largest count whose bytes fit in `isize`; both pointers aligned to `al` and non-null; the two ranges disjoint), then
a loop that copies the `sz * cnt` bytes one at a time, with their provenance. `Library/VecCopy.lean` with the size
`sz`, the alignment `al` and the bound `M` as parameters; `copyShim_summary` states the whole call.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix

-- `copy_nonoverlapping::<T>`'s body (`minimize`'s shim, patch 12): a byte loop.
minirust_generic_library CopyShim from "rust/vec3.json" fn 505 also 509, 513

/-- The copy shim's frame at its loop head (block 7), locals 4 (the byte count) and 5 (the
counter) at `a4`, `a5`. -/
def copyShimLoopFrame (ns : CopyShim.Names) (M : Int) (sz al : Nat) (k : Nat) (x0 x1 x2 x3 a4 a5 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := CopyShim.shim_CopyNonOverlapping_i64_ ns M sz al
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 5⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨7⟩
    next_stmt := 0
    extra := () }

/-- The copy shim's frame right after the `Call` (block 0): the arguments `src`, `dst`, `count` at
`x1` to `x3` (local 0, `()`, at `x0`). `copy_nonoverlapping` returns the shim's `()` into the
dangling zero-sized place `⟨1, none⟩`, as `minimize` emits it. -/
def copyShimFrame (ns : CopyShim.Names) (M : Int) (sz al : Nat) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := CopyShim.shim_CopyNonOverlapping_i64_ ns M sz al
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨0⟩
    next_stmt := 0
    extra := () }

/-- The copy loop's invariant after `i` bytes: the destination holds `S`'s first `i` bytes, then
the rest of `T`. -/
def CopyShimInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : CopyShim.Names) (M : Int) (sz al : Nat)
    (pre : List Allocation) (cnt : Int) (ks kd : Nat) (sa ad : Int) (ald : Nat) (kkd : AllocationKind)
    (sl S tl T tr : List (AbstractByte BasicProvenance)) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String) (i : Nat)
    (m : Machine BasicMemory) : Prop :=
  ∃ (acc : List Access) (c : Nat), i ≤ S.length ∧
    m = soloMachine prog gp fp vp
      ((pre.set kd ⟨(tl ++ (S.take i ++ (T.drop i ++ tr))).toArray, ad, ald, kkd, true, ()⟩) ++
        [⟨#[], x0, 1, .Stack, true, ()⟩,
         ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
         ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
         ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩,
         ⟨u64Bytes (sz * cnt), a4, 8, .Stack, true, ()⟩,
         ⟨u64Bytes i, a5, 8, .Stack, true, ()⟩])
      acc (copyShimLoopFrame ns M sz al pre.length x0 x1 x2 x3 a4 a5 nb ub :: cf :: callers) out c

/-- One iteration of the copy loop. -/
theorem copyShim_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim.Names) (M : Int) (sz al : Nat) (hb : CopyShim.Body prog ns M sz al) (hp : CopyShim.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String)
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance))
    (hS : pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩) (hSl : S.length = sz * cnt)
    (has : LocalAddr sa 1 (sl.length + S.length + sr.length))
    (hT : pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩) (hTl : T.length = sz * cnt)
    (had : LocalAddr ad 1 (tl.length + T.length + tr.length)) (hsd : ks ≠ kd)
    (i : Nat) (hi : i < S.length) (m : Machine BasicMemory)
    (hm : CopyShimInv prog gp fp vp ns M sz al pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out i m) :
    Reaches o (fun (m' : Machine BasicMemory) => ∃ j, CopyShimInv prog gp fp vp ns M sz al pre cnt ks kd sa ad ald
        kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers nb ub out j m' ∧
        S.length - j < S.length - i)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  minirust_open hb hp
  minirust_facts
  simp only [copyShimLoopFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  iterate 4 minirust_step
  have h1 : (ad + ↑tl.length + ↑i - ad).toNat - tl.length - i = 0 := by omega
  have h2 : (sa + ↑sl.length + ↑i - sa).toNat = sl.length + i := by omega
  simp (disch := omega) only [h1, h2, List.getElem_take, List.getElem_drop, Nat.add_zero,
    List.getElem_append_right, List.getElem_append_left, Nat.add_sub_cancel_left]
  rw [take_append_drop_set S T tr i hi (by omega)]
  exact Reaches.here ⟨i + 1, ⟨_, _, by omega, rfl⟩, by omega⟩

/-- The copy loop's exit: the shim returns. -/
theorem copyShim_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim.Names) (M : Int) (sz al : Nat) (hb : CopyShim.Body prog ns M sz al) (hp : CopyShim.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String)
    (ks : Nat) (sa : Int) (sl S : List (AbstractByte BasicProvenance))
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance))
    (hSl : S.length = sz * cnt) (hTl : T.length = sz * cnt)
    (m : Machine BasicMemory)
    (hm : CopyShimInv prog gp fp vp ns M sz al pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out S.length m) :
    Reaches o (CallExitZ prog gp fp vp
        (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  minirust_open hb hp
  rw [List.take_length, List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp only [copyShimLoopFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitZ
  refine ⟨_, _, _, ?_, rfl⟩
  simp

/-- The whole copy loop, from the invariant at `i = 0` to the shim's exit. -/
theorem copyShim_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim.Names) (M : Int) (sz al : Nat) (hb : CopyShim.Body prog ns M sz al) (hp : CopyShim.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String)
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance))
    (hS : pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩) (hSl : S.length = sz * cnt)
    (has : LocalAddr sa 1 (sl.length + S.length + sr.length))
    (hT : pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩) (hTl : T.length = sz * cnt)
    (had : LocalAddr ad 1 (tl.length + T.length + tr.length)) (hsd : ks ≠ kd)
    (m : Machine BasicMemory)
    (hm : CopyShimInv prog gp fp vp ns M sz al pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out 0 m) :
    ReachesF o (callers.length + 2) (CallExitZ prog gp fp vp
        (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  refine Reaches.cycleEx (CopyShimInv prog gp fp vp ns M sz al pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1
      x2 x3 a4 a5 cf callers nb ub out) (fun j => S.length - j) ?_
      (by minirust_inv_depth CopyShimInv) 0 _ hm
  intro j m hm
  by_cases hj : j < S.length
  · exact (copyShim_loop_step o prog gp fp vp ns M sz al hb hp cnt hc hc' hcs pre x0 x1 x2 x3 a4 a5
      cf callers nb ub out ks sa als kks sl S sr kd ad ald kkd tl T tr hS hSl has hT hTl had hsd
      j hj m hm).mono (fun _ h => .inl h) (fun _ _ h => h)
  · have hjd : j = S.length := by obtain ⟨_, _, h, _⟩ := hm; omega
    subst hjd
    exact (copyShim_loop_exit o prog gp fp vp ns M sz al hb hp cnt hc hc' hcs pre x0 x1 x2 x3 a4 a5
      cf callers nb ub out ks sa sl S kd ad ald kkd tl T tr hSl hTl _ hm).mono
      (fun _ h => .inr h) (fun _ _ h => h)

set_option hygiene false in
/-- Close a goal at the copy loop's head with `copyShim_loop`: the invariant at `i = 0`. -/
local macro "copy_close" : tactic => `(tactic| (
  apply copyShim_loop o prog gp fp vp ns M sz al hb' hp' cnt hc hc' hcs pre x0 x1 x2 x3 _ _ cf callers nb ub
    out ks sa als kks sl S sr kd ad ald kkd tl T tr hS hSl has hT hTl had hsd
  refine ⟨?_, ?_, Nat.zero_le _, ?_⟩
  on_goal 3 =>
    rw [List.take_zero, List.drop_zero, List.nil_append, ← List.append_assoc,
      List.set_of_getElem?_eq hT]
    try simp only [show cnt * (sz : Int) = sz * cnt from Int.mul_comm _ _]
    rfl))

/-- **`copy_nonoverlapping::<T>`'s shim(src, dst, cnt)**, `0 < cnt ≤ M`: the `sz * cnt` bytes
`S` at `src` (offset `sl.length` of allocation `ks`) are copied over the `sz * cnt` bytes `T` at
`dst` (offset `tl.length` of another allocation `kd`), byte by byte with their provenance; the
two ranges do not overlap. The shim returns into a dangling zero-sized place (`CallExitZ`). -/
theorem copyShim_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim.Names) (M : Int) (sz al : Nat) (hb : CopyShim.Body prog ns M sz al) (hp : CopyShim.Ptrs fp ns)
    (hsz : 0 < sz) (hal : ElemAlign al) (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M)
    (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      (sa + sl.length) % al = 0 → LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩ → T.length = sz * cnt →
      (ad + tl.length) % al = 0 → LocalAddr ad 1 (tl.length + T.length + tr.length) →
      ks ≠ kd →
      (ad + tl.length + sz * cnt ≤ sa + sl.length ∨ sa + sl.length + sz * cnt ≤ ad + tl.length) →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyShimFrame ns M sz al k x0 x1 x2 x3 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd tl T tr
    hk h0 h0' hx1 hx2 hx3 hS hSl hsl has hT hTl htl had hsd hov
  subst hk
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  have hcs0 : 0 < cnt * (sz : Int) := Int.mul_pos (by omega) (by omega)
  have hcomm : cnt * (sz : Int) = sz * cnt := Int.mul_comm _ _
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    omega
  have hal0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have hcs' : cnt * (sz : Int) < 9223372036854775808 := by rw [Int.mul_comm]; exact hcs
  minirust_facts
  -- the alignment checks divide the addresses by `al` (`Int.tdiv`, `Int.tmod`)
  have hq1 := Int.tdiv_nonneg (a := sa + (sl.length : Int)) (b := (al : Int)) (by omega) (by omega)
  have hq2 := Int.tdiv_le_self (a := sa + (sl.length : Int)) (al : Int) (by omega)
  have hq3 := Int.tdiv_nonneg (a := ad + (tl.length : Int)) (b := (al : Int)) (by omega) (by omega)
  have hq4 := Int.tdiv_le_self (a := ad + (tl.length : Int)) (al : Int) (by omega)
  have hm1 : (sa + (sl.length : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact hsl
  have hm2 : (ad + (tl.length : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact htl
  simp only [copyShimFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  -- the `Assume`s (bounds, alignment, non-null, no overlap), then the counter: at the loop head,
  -- in each of the two ways the ranges do not overlap
  minirust_steps_to_block 7 0
  all_goals copy_close

end MiniRust.Library
