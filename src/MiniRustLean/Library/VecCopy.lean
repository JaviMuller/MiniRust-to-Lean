import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.Compose

/-!
# `copy_nonoverlapping::<i64>`, in every program

`<[i64]>::to_vec` (`ConvertVec::to_vec`) copies the slice into a fresh buffer with
`ptr::copy_nonoverlapping`, which `minimize` translates to the shim
`shim CopyNonOverlapping(i64)` (bundle `CopyI64`, `rust/vec2.json` fn 337). The shim checks its
preconditions with `Assume` (the byte count fits in `isize`, both pointers aligned and non-null,
the two ranges disjoint) and then copies the `8 * cnt` bytes one at a time, with their
provenance. `copyI64_summary` states the whole call: the destination bytes become the source
bytes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix

-- `copy_nonoverlapping::<i64>`'s body (`minimize`'s shim, patch 12): a byte loop.
minirust_library CopyI64 from "rust/vec2.json" fn 337

/-- Writing byte `i` of `S` over byte `i` of `T`: the copied prefix grows by one. -/
theorem take_append_drop_set {α} (S T R : List α) (i : Nat) (hi : i < S.length) (hT : i < T.length) :
    S.take i ++ ((T.drop i).set 0 S[i] ++ R) = S.take (i + 1) ++ (T.drop (i + 1) ++ R) := by
  rw [List.drop_eq_getElem_cons hT, List.set_cons_zero, List.take_succ_eq_append_getElem hi,
    List.append_assoc, List.singleton_append, List.cons_append]

/-- The copy shim's frame at its loop head (block 7), locals 4 (the byte count) and 5 (the
counter) at `a4`, `a5`. -/
def copyI64LoopFrame (ns : CopyI64.Names) (k : Nat) (x0 x1 x2 x3 a4 a5 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := CopyI64.shim_CopyNonOverlapping_i64_ ns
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
def copyI64Frame (ns : CopyI64.Names) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := CopyI64.shim_CopyNonOverlapping_i64_ ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨0⟩
    next_stmt := 0
    extra := () }

/-- The copy loop's invariant after `i` bytes: the destination holds `S`'s first `i` bytes, then
the rest of `T`. -/
def CopyI64Inv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : CopyI64.Names)
    (pre : List Allocation) (cnt : Int) (ks kd : Nat) (sa ad : Int) (kkd : AllocationKind)
    (sl S tl T tr : List (AbstractByte BasicProvenance)) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String) (i : Nat)
    (m : Machine BasicMemory) : Prop :=
  ∃ (acc : List Access) (c : Nat), i ≤ S.length ∧
    m = soloMachine prog gp fp vp
      ((pre.set kd ⟨(tl ++ (S.take i ++ (T.drop i ++ tr))).toArray, ad, 8, kkd, true, ()⟩) ++
        [⟨#[], x0, 1, .Stack, true, ()⟩,
         ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
         ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
         ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩,
         ⟨u64Bytes (8 * cnt), a4, 8, .Stack, true, ()⟩,
         ⟨u64Bytes i, a5, 8, .Stack, true, ()⟩])
      acc (copyI64LoopFrame ns pre.length x0 x1 x2 x3 a4 a5 nb ub :: cf :: callers) out c

/-- One iteration of the copy loop. -/
theorem copyI64_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyI64.Names) (hb : CopyI64.Body prog ns) (hp : CopyI64.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ 1152921504606846975)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String)
    (ks : Nat) (sa : Int) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
    (kd : Nat) (ad : Int) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance))
    (hS : pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, 8, kks, true, ()⟩) (hSl : S.length = 8 * cnt)
    (has : BoxAddr sa (sl.length + S.length + sr.length))
    (hT : pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, 8, kkd, true, ()⟩) (hTl : T.length = 8 * cnt)
    (had : BoxAddr ad (tl.length + T.length + tr.length)) (hsd : ks ≠ kd)
    (i : Nat) (hi : i < S.length) (m : Machine BasicMemory)
    (hm : CopyI64Inv prog gp fp vp ns pre cnt ks kd sa ad kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out i m) :
    Reaches o (fun (m' : Machine BasicMemory) => ∃ j, CopyI64Inv prog gp fp vp ns pre cnt ks kd sa ad
        kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers nb ub out j m' ∧
        S.length - j < S.length - i)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  minirust_open hb hp
  minirust_facts
  simp only [copyI64LoopFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  iterate 4 minirust_step
  have h1 : (ad + ↑tl.length + ↑i - ad).toNat - tl.length - i = 0 := by omega
  have h2 : (sa + ↑sl.length + ↑i - sa).toNat = sl.length + i := by omega
  simp (disch := omega) only [h1, h2, List.getElem_take, List.getElem_drop, Nat.add_zero,
    List.getElem_append_right, List.getElem_append_left, Nat.add_sub_cancel_left]
  rw [take_append_drop_set S T tr i hi (by omega)]
  exact Reaches.here ⟨i + 1, ⟨_, _, by omega, rfl⟩, by omega⟩

/-- The copy loop's exit: the shim returns. -/
theorem copyI64_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyI64.Names) (hb : CopyI64.Body prog ns) (hp : CopyI64.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ 1152921504606846975)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String)
    (ks : Nat) (sa : Int) (sl S : List (AbstractByte BasicProvenance))
    (kd : Nat) (ad : Int) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance))
    (hSl : S.length = 8 * cnt) (hTl : T.length = 8 * cnt)
    (m : Machine BasicMemory)
    (hm : CopyI64Inv prog gp fp vp ns pre cnt ks kd sa ad kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out S.length m) :
    Reaches o (CallExitZ prog gp fp vp
        (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, 8, kkd, true, ()⟩) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  minirust_open hb hp
  rw [List.take_length, List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp only [copyI64LoopFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitZ
  refine ⟨_, _, _, ?_, rfl⟩
  simp

/-- The whole copy loop, from the invariant at `i = 0` to the shim's exit. -/
theorem copyI64_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyI64.Names) (hb : CopyI64.Body prog ns) (hp : CopyI64.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ 1152921504606846975)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String)
    (ks : Nat) (sa : Int) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
    (kd : Nat) (ad : Int) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance))
    (hS : pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, 8, kks, true, ()⟩) (hSl : S.length = 8 * cnt)
    (has : BoxAddr sa (sl.length + S.length + sr.length))
    (hT : pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, 8, kkd, true, ()⟩) (hTl : T.length = 8 * cnt)
    (had : BoxAddr ad (tl.length + T.length + tr.length)) (hsd : ks ≠ kd)
    (m : Machine BasicMemory)
    (hm : CopyI64Inv prog gp fp vp ns pre cnt ks kd sa ad kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out 0 m) :
    ReachesF o (callers.length + 2) (CallExitZ prog gp fp vp
        (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, 8, kkd, true, ()⟩) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  refine Reaches.cycleEx (CopyI64Inv prog gp fp vp ns pre cnt ks kd sa ad kkd sl S tl T tr x0 x1
      x2 x3 a4 a5 cf callers nb ub out) (fun j => S.length - j) ?_
      (by minirust_inv_depth CopyI64Inv) 0 _ hm
  intro j m hm
  by_cases hj : j < S.length
  · exact (copyI64_loop_step o prog gp fp vp ns hb hp cnt hc hc' pre x0 x1 x2 x3 a4 a5
      cf callers nb ub out ks sa kks sl S sr kd ad kkd tl T tr hS hSl has hT hTl had hsd
      j hj m hm).mono (fun _ h => .inl h) (fun _ _ h => h)
  · have hjd : j = S.length := by obtain ⟨_, _, h, _⟩ := hm; omega
    subst hjd
    exact (copyI64_loop_exit o prog gp fp vp ns hb hp cnt hc hc' pre x0 x1 x2 x3 a4 a5
      cf callers nb ub out ks sa sl S kd ad kkd tl T tr hSl hTl _ hm).mono
      (fun _ h => .inr h) (fun _ _ h => h)

set_option hygiene false in
/-- Close a goal at the copy loop's head with `copyI64_loop`: the invariant at `i = 0`. -/
local macro "copy_close" : tactic => `(tactic| (
  apply copyI64_loop o prog gp fp vp ns hb' hp' cnt hc hc' pre x0 x1 x2 x3 _ _ cf callers nb ub
    out ks sa kks sl S sr kd ad kkd tl T tr hS hSl has hT hTl had hsd
  refine ⟨?_, ?_, Nat.zero_le _, ?_⟩
  on_goal 3 =>
    rw [List.take_zero, List.drop_zero, List.nil_append, ← List.append_assoc,
      List.set_of_getElem?_eq hT]
    try simp only [show cnt * 8 = 8 * cnt from Int.mul_comm _ _]
    rfl))

/-- **`copy_nonoverlapping::<i64>`'s shim(src, dst, cnt)**, `0 < cnt < 2^60`: the `8 * cnt` bytes
`S` at `src` (offset `sl.length` of allocation `ks`) are copied over the `8 * cnt` bytes `T` at
`dst` (offset `tl.length` of another allocation `kd`), byte by byte with their provenance; the
two ranges do not overlap. The shim returns into a dangling zero-sized place (`CallExitZ`). -/
theorem copyI64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyI64.Names) (hb : CopyI64.Body prog ns) (hp : CopyI64.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, 8, kks, true, ()⟩ → S.length = 8 * cnt →
      sl.length % 8 = 0 → BoxAddr sa (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, 8, kkd, true, ()⟩ → T.length = 8 * cnt →
      tl.length % 8 = 0 → BoxAddr ad (tl.length + T.length + tr.length) →
      ks ≠ kd →
      (ad + tl.length + 8 * cnt ≤ sa + sl.length ∨ sa + sl.length + 8 * cnt ≤ ad + tl.length) →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, 8, kkd, true, ()⟩) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyI64Frame ns k x0 x1 x2 x3 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 x2 x3 acc cf callers nb ub c out ks sa kks sl S sr kd ad kkd tl T tr
    hk h0 h0' hx1 hx2 hx3 hS hSl hsl has hT hTl htl had hsd hov
  subst hk
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  minirust_facts
  simp only [copyI64Frame, soloMachine, ptrBytes, u64Bytes] at ⊢
  -- the `Assume`s (bounds, alignment, non-null, no overlap), then the counter: at the loop head,
  -- in each of the two ways the ranges do not overlap
  minirust_steps_to_block 7 0
  all_goals copy_close

end MiniRust.Library
