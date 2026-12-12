import MiniRustLean.Library.FinishGrow
import MiniRustLean.Library.DropList
import MiniRustLean.Library.GlobalDealloc

/-!
# `RawVec::<i64>::grow_one`, in every program

The growth of a full `Vec<i64>` with capacity `cap > 0`, a summary per function:
`setPtrAndCap_summary` (`RawVecInner::set_ptr_and_cap`), `growAmortized_summary`
(`RawVecInner::grow_amortized`: the new capacity `max 4 (2 * cap)`, then `finish_grow`), and
`growOne_summary` (`RawVec::grow_one`). Each ends in `CallExitH`: the old buffer dead, the new
one a live heap allocation that holds the old bytes followed by uninitialised ones.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

attribute [local minirust_simps] Int.toNat_add_add_sub Nat.add_sub_add_left List.drop_length_add
  List.drop_add_length List.drop_left List.take_left' List.drop_append_of_le_length
  List.take_append_of_le_length List.drop_length List.take_length

-- `RawVecInner::set_ptr_and_cap(&mut self, ptr, cap)`.
minirust_library SetPtrAndCap from "rust/lib.json" fn 162

/-- `set_ptr_and_cap`'s frame right after the `Call` (locals 0–3: return slot, `self`, `ptr`,
`cap`; block 4 is its start block). -/
def setPtrAndCapFrame (ns : SetPtrAndCap.Names) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := SetPtrAndCap.RawVecInner_set_ptr_and_cap ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **`self.set_ptr_and_cap(ptr, n)`** of a `RawVecInner` (at `ax + dl.length` in allocation
`kx`) with `ptr` a `NonNull<[u8]>` to `(kn, an)`: the capacity becomes `n` and the buffer pointer
`(kn, an)`. -/
theorem setPtrAndCap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SetPtrAndCap.Names) (hb : SetPtrAndCap.Body prog ns) (hp : SetPtrAndCap.Ptrs fp ns)
    (cap n l : Int) (hn : 0 ≤ n) (hn' : n < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (kn : Nat) (an : Int),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 8 < 18446744073709551616 →
      pre[kx]? = some
        ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r →
      0 < an → an < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kx
            ⟨(dl ++ (u64Bytes n).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an ++ (u64Bytes l).toList).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩])
          acc (setPtrAndCapFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab kn an hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' hX hdl hax hrk han han'
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  simp only [u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [setPtrAndCapFrame, soloMachine, ptrBytes, u64Bytes, List.toList_toArray,
    List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_set_of_getElem? _ _ _ _ _ hrk.symm hR]
  refine ⟨_, _, _, ?_, rfl⟩
  simp


-- `RawVecInner::grow_amortized(&mut self, len, additional, elem_layout)`.
minirust_library GrowAmortized from "rust/lib.json" fn 128 uses CheckedAdd, CmpMax, MinNonZeroCap,
  FinishGrow, SetPtrAndCap

/-- `grow_amortized`'s frame right after the `Call` (locals 0–4: return slot, `self`, `len`,
`additional`, `elem_layout`; block 30 is its start block). -/
def growAmortizedFrame (ns : GrowAmortized.Names) (k : Nat) (x0 x1 x2 x3 x4 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := GrowAmortized.RawVecInner_grow_amortized ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨30⟩
    next_stmt := 0
    extra := () }

/-- **`self.grow_amortized(cap, 1, Layout::new::<i64>())`** of a full `RawVecInner` (capacity
`0 < cap < 2^58`, at `ax + dl.length` in allocation `kx`; its buffer `kb` holds `8 * cap` bytes
`db`): `Ok(())`; the capacity becomes `n = max 4 (2 * cap)` and the buffer a new heap allocation
`kn` of `8 * n` bytes holding `db` followed by uninitialised bytes; `kb` dead. -/
theorem growAmortized_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowAmortized.Names) (hb : GrowAmortized.Body prog ns) (hp : GrowAmortized.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 288230376151711744) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 8 < 18446744073709551616 →
      x4 % 8 = 0 → 0 < x4 → x4 + 16 < 18446744073709551616 →
      pre[kx]? = some
        ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (fun m => ∃ kn an, k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 8 * max 4 (2 * cap) < 18446744073709551616) ∧
          CallExitH prog gp fp vp
            ((pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩).set kx
              ⟨(dl ++ (u64Bytes (max 4 (2 * cap))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8,
                kd, true, ()⟩) r raddr 8
            ((u64Bytes 18446744073709551615).toList ++
              List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(db ++ List.replicate ((8 * max 4 (2 * cap)).toNat - db.length)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true,
                ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cap, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 1, x3, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x4, 8, .Stack, true, ()⟩])
          acc (growAmortizedFrame ns k x0 x1 x2 x3 x4 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk hslot
    hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' h4 h4' h4'' hX hdl hax hrk hxb hB
    hdb hab
  subst hk
  have hCA := hb.CheckedAdd; have pCA := hp.CheckedAdd
  have hMx := hb.CmpMax; have pMx := hp.CmpMax
  have hMn := hb.MinNonZeroCap; have pMn := hp.MinNonZeroCap
  have hF := hb.FinishGrow; have pF := hp.FinishGrow
  have hS := hb.SetPtrAndCap; have pS := hp.SetPtrAndCap
  have := hCA.num_checked_add; have := pCA.num_checked_add
  have := hMx.cmp_max; have := pMx.cmp_max
  have := hMn.raw_vec_min_non_zero_cap; have := pMn.raw_vec_min_non_zero_cap
  have := hF.RawVecInner_finish_grow; have := pF.RawVecInner_finish_grow
  have := hS.RawVecInner_set_ptr_and_cap; have := pS.RawVecInner_set_ptr_and_cap
  revert hCA pCA hMx pMx hMn pMn hF pF hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hCA pCA hMx pMx hMn pMn hF pF hS pS
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hrb : r ≠ kb := by rintro rfl; rw [hR] at hB; simp at hB
  have hB' : ∀ hh : kb < pre.length, pre[kb] = ⟨db.toArray, ab, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hB)
  have hX0 := hX
  simp only [u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  obtain ⟨hb0, hb1, hb2⟩ := id hab
  have hmax1 : max (cap * 2) (cap + 1) = 2 * cap := by omega
  have hn1 : cap < max 4 (2 * cap) := by omega
  have hn2 : max 4 (2 * cap) < 576460752303423488 := by omega
  simp only [growAmortizedFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_steps_to [CheckedAdd.num_checked_add]
  minirust_call (checkedAdd_summary o prog gp fp vp ns.CheckedAdd hCA pCA cap 1 (by omega)
    (by omega) (by omega)) entering 3 as junkC hjunkC
  simp only [soloMachine, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [CmpMax.cmp_max]
  minirust_call (cmpMax_summary o prog gp fp vp ns.CmpMax hMx pMx (cap * 2) (cap + 1) (by omega)
    (by omega) (by omega) (by omega)) entering 3 as junkM1 hjunkM1
  rw [hmax1]
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [MinNonZeroCap.raw_vec_min_non_zero_cap]
  minirust_call (minNonZeroCap8_summary o prog gp fp vp ns.MinNonZeroCap hMn pMn) entering 2
    as junkZ hjunkZ
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [CmpMax.cmp_max]
  minirust_call (cmpMax_summary o prog gp fp vp ns.CmpMax hMx pMx 4 (2 * cap) (by omega)
    (by omega) (by omega) (by omega)) entering 3 as junkM2 hjunkM2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_steps_to [FinishGrow.RawVecInner_finish_grow]
  have hF2 :=
    finishGrow_summary o prog gp fp vp ns.FinishGrow hF pF cap (max 4 (2 * cap)) hc hn1 hn2
  minirust_call_h hF2 entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junkF, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SetPtrAndCap.RawVecInner_set_ptr_and_cap]
  minirust_call (setPtrAndCap_summary o prog gp fp vp ns.SetPtrAndCap hS pS cap (max 4 (2 * cap))
    (8 * max 4 (2 * cap)) (by omega) (by omega)) entering 4 as junkS hjunkS
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  -- `kx`'s new bytes as the machine wrote them: one right-nested list after `dl`
  simp only [List.append_assoc, List.cons_append,
    List.nil_append]
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj
    simp only [CallJunk.append_iff, CallJunk.cons_iff, CallJunk.nil, List.length_set]
    simp only [true_and, and_true, reduceCtorEq, false_and, or_false]
    and_intros <;> first
      | exact CallJunk.of_dead ‹_›
      | exact CallJunk.of_eq hcj (by omega)
  case post => minirust_lookup_close hpost

-- `RawVec::<i64>::grow_one(&mut self)`, with `RawVecInner::grow_one` and `as_inner` inline.
minirust_library GrowOne from "rust/lib.json" fn 64 uses GrowAmortized

/-- `RawVec::grow_one`'s frame right after the `Call` (locals 0–1: return slot, `self`; block 2
is its start block). -/
def growOneFrame (ns : GrowOne.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := GrowOne.RawVec_grow_one ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`self.grow_one()`** of a full `RawVec<i64>` (capacity `0 < cap < 2^58`, at
`ax + dl.length` in allocation `kx`; its buffer `kb` holds `8 * cap` bytes `db`): the capacity
becomes `max 4 (2 * cap)` and the buffer a new heap allocation `kn` holding `db` followed by
uninitialised bytes; `kb` dead. -/
theorem growOne_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowOne.Names) (hb : GrowOne.Body prog ns) (hp : GrowOne.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 288230376151711744) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some
        ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (fun m => ∃ kn an, k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 8 * max 4 (2 * cap) < 18446744073709551616) ∧
          CallExitH prog gp fp vp
            ((pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩).set kx
              ⟨(dl ++ (u64Bytes (max 4 (2 * cap))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8,
                kd, true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(db ++ List.replicate ((8 * max 4 (2 * cap)).toNat - db.length)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true,
                ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (growOneFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' hX hdl hax hrk hxb hB hdb hab
  subst hk
  have hG := hb.GrowAmortized; have pG := hp.GrowAmortized
  have := hG.RawVecInner_grow_amortized; have := pG.RawVecInner_grow_amortized
  revert hG pG
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hG pG
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hrb : r ≠ kb := by rintro rfl; rw [hR] at hB; simp at hB
  have hB' : ∀ hh : kb < pre.length, pre[kb] = ⟨db.toArray, ab, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hB)
  have hX0 := hX
  simp only [u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [growOneFrame, soloMachine, ptrBytes, u64Bytes, List.toList_toArray] at ⊢
  minirust_steps_to [GrowAmortized.RawVecInner_grow_amortized]
  have hGA := growAmortized_summary o prog gp fp vp ns.GrowAmortized hG pG cap hc hc'
  minirust_call_h hGA entering 5
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junkG, accs, chs, hcj, hpost, rfl⟩ := hexit
  simp only [soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2⟩, ?hx⟩
  case hk => omega
  unfold CallExitH
  -- the `()` result writes nothing: `r` keeps its allocation
  rw [List.set_eq_self_of_getElem? (l := (_ : List Allocation)) (i := r)
    (a := (⟨#[], raddr, 1, .Stack, true, ()⟩ : Allocation)) ?hr]
  case hr => rw [List.getElem?_set_ne hrk, List.getElem?_set_ne (Ne.symm hrb)]; exact hR
  simp only [List.append_assoc, List.cons_append,
    List.nil_append]
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj =>
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj
    simp only [CallJunk.cons_iff, List.length_set]
    simp only [true_and, and_true, reduceCtorEq, false_and, or_false]
    exact CallJunk.of_eq hcj (by omega)
  case post => minirust_lookup_close hpost

end MiniRust.Library
