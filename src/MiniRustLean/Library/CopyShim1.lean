import MiniRustLean.Library.VecCopyTo

/-!
# `copy_nonoverlapping::<T>` and `copy_to_nonoverlapping`, for every `T` of alignment 1

`minimize`'s copy shim has no alignment checks for such a type (`u8`, `bool`, a field-less enum), so its body is not an instance of
the one in `Library/CopyShim.lean`. The statements are those of `Library/CopyShim.lean` and `Library/VecCopyTo.lean`, without the
alignment.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.ElemAlign

-- `copy_nonoverlapping::<T>`'s body (`minimize`'s shim, patch 12): a byte loop.
minirust_generic_library CopyShim1 from "rust/vec10.json" fn 213 also 223, 227, 231

/-- The copy shim's frame at its loop head (block 5), locals 4 (the byte count) and 5 (the
counter) at `a4`, `a5`. -/
def copyShim1LoopFrame (ns : CopyShim1.Names) (M : Int) (sz : Nat) (k : Nat) (x0 x1 x2 x3 a4 a5 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := CopyShim1.shim_CopyNonOverlapping_u8_ ns M sz
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 5⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- The copy shim's frame right after the `Call` (block 0): the arguments `src`, `dst`, `count` at
`x1` to `x3` (local 0, `()`, at `x0`). `copy_nonoverlapping` returns the shim's `()` into the
dangling zero-sized place `⟨1, none⟩`, as `minimize` emits it. -/
def copyShim1Frame (ns : CopyShim1.Names) (M : Int) (sz : Nat) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := CopyShim1.shim_CopyNonOverlapping_u8_ ns M sz
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨0⟩
    next_stmt := 0
    extra := () }

/-- The copy loop's invariant after `i` bytes: the destination holds `S`'s first `i` bytes, then
the rest of `T`. -/
def CopyShim1Inv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : CopyShim1.Names) (M : Int) (sz : Nat)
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
      acc (copyShim1LoopFrame ns M sz pre.length x0 x1 x2 x3 a4 a5 nb ub :: cf :: callers) out c

/-- One iteration of the copy loop. -/
theorem copyShim1_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim1.Names) (M : Int) (sz : Nat) (hb : CopyShim1.Body prog ns M sz) (hp : CopyShim1.Ptrs fp ns)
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
    (hm : CopyShim1Inv prog gp fp vp ns M sz pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out i m) :
    Reaches o (fun (m' : Machine BasicMemory) => ∃ j, CopyShim1Inv prog gp fp vp ns M sz pre cnt ks kd sa ad ald
        kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers nb ub out j m' ∧
        S.length - j < S.length - i)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  minirust_open hb hp
  minirust_facts
  simp only [copyShim1LoopFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  iterate 4 minirust_step
  have h1 : (ad + ↑tl.length + ↑i - ad).toNat - tl.length - i = 0 := by omega
  have h2 : (sa + ↑sl.length + ↑i - sa).toNat = sl.length + i := by omega
  simp (disch := omega) only [h1, h2, List.getElem_take, List.getElem_drop, Nat.add_zero,
    List.getElem_append_right, List.getElem_append_left, Nat.add_sub_cancel_left]
  rw [take_append_drop_set S T tr i hi (by omega)]
  exact Reaches.here ⟨i + 1, ⟨_, _, by omega, rfl⟩, by omega⟩

/-- The copy loop's exit: the shim returns. -/
theorem copyShim1_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim1.Names) (M : Int) (sz : Nat) (hb : CopyShim1.Body prog ns M sz) (hp : CopyShim1.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (out : String)
    (ks : Nat) (sa : Int) (sl S : List (AbstractByte BasicProvenance))
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance))
    (hSl : S.length = sz * cnt) (hTl : T.length = sz * cnt)
    (m : Machine BasicMemory)
    (hm : CopyShim1Inv prog gp fp vp ns M sz pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out S.length m) :
    Reaches o (CallExitZ prog gp fp vp
        (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  minirust_open hb hp
  rw [List.take_length, List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp only [copyShim1LoopFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitZ
  refine ⟨_, _, _, ?_, rfl⟩
  simp

/-- The whole copy loop, from the invariant at `i = 0` to the shim's exit. -/
theorem copyShim1_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim1.Names) (M : Int) (sz : Nat) (hb : CopyShim1.Body prog ns M sz) (hp : CopyShim1.Ptrs fp ns)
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
    (hm : CopyShim1Inv prog gp fp vp ns M sz pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1 x2 x3 a4 a5 cf callers
      nb ub out 0 m) :
    ReachesF o (callers.length + 2) (CallExitZ prog gp fp vp
        (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  refine Reaches.cycleEx (CopyShim1Inv prog gp fp vp ns M sz pre cnt ks kd sa ad ald kkd sl S tl T tr x0 x1
      x2 x3 a4 a5 cf callers nb ub out) (fun j => S.length - j) ?_
      (by minirust_inv_depth CopyShim1Inv) 0 _ hm
  intro j m hm
  by_cases hj : j < S.length
  · exact (copyShim1_loop_step o prog gp fp vp ns M sz hb hp cnt hc hc' hcs pre x0 x1 x2 x3 a4 a5
      cf callers nb ub out ks sa als kks sl S sr kd ad ald kkd tl T tr hS hSl has hT hTl had hsd
      j hj m hm).mono (fun _ h => .inl h) (fun _ _ h => h)
  · have hjd : j = S.length := by obtain ⟨_, _, h, _⟩ := hm; omega
    subst hjd
    exact (copyShim1_loop_exit o prog gp fp vp ns M sz hb hp cnt hc hc' hcs pre x0 x1 x2 x3 a4 a5
      cf callers nb ub out ks sa sl S kd ad ald kkd tl T tr hSl hTl _ hm).mono
      (fun _ h => .inr h) (fun _ _ h => h)

set_option hygiene false in
/-- Close a goal at the copy loop's head with `copyShim1_loop`: the invariant at `i = 0`. -/
local macro "copy_close" : tactic => `(tactic| (
  apply copyShim1_loop o prog gp fp vp ns M sz hb' hp' cnt hc hc' hcs pre x0 x1 x2 x3 _ _ cf callers nb ub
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
theorem copyShim1_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyShim1.Names) (M : Int) (sz : Nat) (hb : CopyShim1.Body prog ns M sz) (hp : CopyShim1.Ptrs fp ns)
    (hsz : 0 < sz) (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M)
    (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩ → T.length = sz * cnt →
      LocalAddr ad 1 (tl.length + T.length + tr.length) →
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
          acc (copyShim1Frame ns M sz k x0 x1 x2 x3 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd tl T tr
    hk h0 h0' hx1 hx2 hx3 hS hSl has hT hTl had hsd hov
  subst hk
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  have hcs0 : 0 < cnt * (sz : Int) := Int.mul_pos (by omega) (by omega)
  have hcomm : cnt * (sz : Int) = sz * cnt := Int.mul_comm _ _
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    omega
  have hcs' : cnt * (sz : Int) < 9223372036854775808 := by rw [Int.mul_comm]; exact hcs
  minirust_facts
  simp only [copyShim1Frame, soloMachine, ptrBytes, u64Bytes] at ⊢
  -- the `Assume`s (bounds, non-null, no overlap), then the counter: at the loop head,
  -- in each of the two ways the ranges do not overlap
  minirust_steps_to_block 5 0
  all_goals copy_close

-- `ptr::copy_nonoverlapping::<T>(src, dst, count)`: the precondition check (skipped), then the shim.
minirust_generic_library CopyNonoverlapping1 from "rust/vec10.json" fn 172 also 180, 185, 190 uses CopyShim1

/-- `copy_nonoverlapping`'s frame right after the `Call` (block 8 is its start block): the
return place (`()`) and the arguments `self`, `dest`, `count` at `x0` to `x3`. -/
def copyNonoverlapping1Frame (ns : CopyNonoverlapping1.Names) (sz : Nat) (M : Int) (k : Nat) (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CopyNonoverlapping1.ptr_copy_nonoverlapping ns sz M
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨8⟩
    next_stmt := 0
    extra := () }

/-- **`ptr::copy_nonoverlapping::<T>(src, dst, cnt)`**, `0 < cnt ≤ M`: as
`copyShim1_summary`, the `sz * cnt` bytes `S` at `src` copied over the `sz * cnt` bytes `T` at `dst`
(non-overlapping ranges of different allocations), the result `()` in the return slot `r`. -/
theorem copyNonoverlapping1_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyNonoverlapping1.Names) (sz : Nat) (M : Int) (hb : CopyNonoverlapping1.Body prog ns sz M)
    (hp : CopyNonoverlapping1.Ptrs fp ns) (hsz : 0 < sz)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩ → T.length = sz * cnt →
      LocalAddr ad 1 (tl.length + T.length + tr.length) →
      ks ≠ kd → r ≠ kd →
      (ad + tl.length + sz * cnt ≤ sa + sl.length ∨ sa + sl.length + sz * cnt ≤ ad + tl.length) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyNonoverlapping1Frame ns sz M k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out
          c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd tl T tr
    hk hslot hr hr' h0 h0' h1 h2 h3 hS hSl has hT hTl had hsd hrd hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hcs0 : 0 < cnt * (sz : Int) := Int.mul_pos (by omega) (by omega)
  have hcomm : cnt * (sz : Int) = sz * cnt := Int.mul_comm _ _
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    omega
  minirust_facts
  simp only [soloMachine, copyNonoverlapping1Frame, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyShim1.shim_CopyNonOverlapping_u8_]
  minirust_call' (copyShim1_summary o prog gp fp vp ns.CopyShim1 M sz h_CopyShim1 p_CopyShim1 hsz cnt hc hc' hcs) entering 4
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_exit


-- `<*const T>::copy_to_nonoverlapping(self, dest, count)`, with `ptr::copy_nonoverlapping::<T>`.
minirust_generic_library CopyToNonoverlapping1 from "rust/vec10.json" fn 128 also 140, 150, 160 uses CopyNonoverlapping1

/-- `copy_to_nonoverlapping`'s frame right after the `Call` (block 2 is its start block): the
return place (`()`) and the arguments `self`, `dest`, `count` at `x0` to `x3`. -/
def copyToNonoverlapping1Frame (ns : CopyToNonoverlapping1.Names) (sz : Nat) (M : Int) (k : Nat) (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CopyToNonoverlapping1.const_ptr_copy_to_nonoverlapping ns sz M
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`<*const T>::copy_to_nonoverlapping(src, dst, cnt)`**, `0 < cnt ≤ M`: as
`copyShim1_summary`, the `sz * cnt` bytes `S` at `src` copied over the `sz * cnt` bytes `T` at `dst`
(non-overlapping ranges of different allocations), the result `()` in the return slot `r`. -/
theorem copyToNonoverlapping1_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyToNonoverlapping1.Names) (sz : Nat) (M : Int) (hb : CopyToNonoverlapping1.Body prog ns sz M)
    (hp : CopyToNonoverlapping1.Ptrs fp ns) (hsz : 0 < sz)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩ → T.length = sz * cnt →
      LocalAddr ad 1 (tl.length + T.length + tr.length) →
      ks ≠ kd → r ≠ kd →
      (ad + tl.length + sz * cnt ≤ sa + sl.length ∨ sa + sl.length + sz * cnt ≤ ad + tl.length) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyToNonoverlapping1Frame ns sz M k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out
          c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd tl T tr
    hk hslot hr hr' h0 h0' h1 h2 h3 hS hSl has hT hTl had hsd hrd hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hcs0 : 0 < cnt * (sz : Int) := Int.mul_pos (by omega) (by omega)
  have hcomm : cnt * (sz : Int) = sz * cnt := Int.mul_comm _ _
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    omega
  minirust_facts
  simp only [soloMachine, copyToNonoverlapping1Frame, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyNonoverlapping1.ptr_copy_nonoverlapping]
  minirust_call' (copyNonoverlapping1_summary o prog gp fp vp ns.CopyNonoverlapping1 sz M h_CopyNonoverlapping1 p_CopyNonoverlapping1 hsz cnt hc hc' hcs) entering 4
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_exit

/-- **`<*const T>::copy_to_nonoverlapping(src, dst, cnt)` into a whole allocation of uninitialised bytes** (a new
buffer): `copyToNonoverlapping1_summary`; the allocation `kd` then holds `S`. -/
theorem copyToNonoverlapping1_fresh_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyToNonoverlapping1.Names) (sz : Nat) (M : Int) (hb : CopyToNonoverlapping1.Body prog ns sz M)
    (hp : CopyToNonoverlapping1.Ptrs fp ns) (hsz : 0 < sz)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨Array.replicate (sz * cnt).toNat .Uninit, ad, ald, kkd, true, ()⟩ →
      LocalAddr ad 1 (sz * cnt).toNat →
      ks ≠ kd → r ≠ kd →
      (ad + sz * cnt ≤ sa + sl.length ∨ sa + sl.length + sz * cnt ≤ ad) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kd ⟨S.toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd ad).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyToNonoverlapping1Frame ns sz M k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out
          c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd
    hk hslot hr hr' h0 h0' h1 h2 h3 hS hSl has hT had hsd hrd hov
  have h := copyToNonoverlapping1_summary o prog gp fp vp ns sz M hb hp hsz cnt hc hc' hcs pre k r raddr x0 x1 x2 x3
    acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd [] (List.replicate (sz * cnt).toNat .Uninit) [] hk hslot
    hr hr' h0 h0' h1 h2 h3 hS hSl has (by simpa using hT) (by simp; omega)
    (by simpa [LocalAddr] using had) hsd hrd (by simpa using hov)
  simpa using h

end MiniRust.Library
