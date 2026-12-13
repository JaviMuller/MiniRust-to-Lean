import MiniRustLean.Library.GrowAmortized
import MiniRustLean.Library.GrowEmpty
import MiniRustLean.Library.VecPush

/-!
# `Vec::<i64>::push` of a full vector, in every program

`vecPushGrow_summary`: `self.push(v)` when the length equals the capacity `0 < cap < 2^58`. The
call grows the buffer through `RawVec::grow_one` (`Library/GrowAmortized.lean`): the old buffer
dies, the new one (`8 * max 4 (2 * cap)` bytes) holds the old bytes, then `v`, then uninitialised
bytes. `vecPushGrow0_summary`: the push into an empty `Vec` (capacity 0), whose `grow_one`
allocates a first buffer of 32 bytes (`Library/GrowEmpty.lean`). `Library/VecPush.lean` is the
push into spare capacity.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

-- `Vec::<i64>::push(&mut self, v)`, its growth through `RawVec::grow_one`.
minirust_library VecPushGrow from "rust/lib.json" fn 21 uses GrowOne

/-- `push`'s frame right after the `Call` (locals 0–2: return slot, `self`, `value`; block 3 is
its start block). -/
def vecPushGrowFrame (ns : VecPushGrow.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecPushGrow.Vec_push ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`self.push(v)`** of a full `Vec<i64>` (length = capacity `0 < cap < 2^58`, at
`ax + dl.length` in allocation `kx`; its buffer `kb` holds `8 * cap` bytes `db`): the buffer
becomes a new heap allocation `kn` of `8 * max 4 (2 * cap)` bytes holding `db`, then `v`, then
uninitialised bytes; `kb` dead; capacity `max 4 (2 * cap)`, length `cap + 1`. -/
theorem vecPushGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPushGrow.Names) (hb : VecPushGrow.Body prog ns) (hp : VecPushGrow.Ptrs fp ns)
    (cap v : Int) (hc : 0 < cap) (hc' : cap < 288230376151711744) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) cap ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → (db.length : Int) = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 8 * max 4 (2 * cap) < 18446744073709551616) ∧
          CallExitH prog gp fp vp
            ((pre.set kb ⟨db.toArray, ab, 8, .Heap, false, ()⟩).set kx
              ⟨(dl ++ vecHdr (max 4 (2 * cap)) (ptrBytes kn an) (cap + 1) ++ dr).toArray, ax, 8, kd,
                true, ()⟩) r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(db ++ i64Bytes v ++ List.replicate ((8 * max 4 (2 * cap)).toNat - db.length - 8)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes v).toArray, x2, 8, .Stack, true, ()⟩])
          acc (vecPushGrowFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hdl hax hrk hxb hB hdb hab
  subst hk
  have hG := hb.GrowOne; have pG := hp.GrowOne
  have := hG.RawVec_grow_one; have := pG.RawVec_grow_one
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
  -- `grow_one` sees the `RawVecInner` (capacity, pointer); the length is in its `dr`
  have hXg : pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++
      ((u64Bytes cap).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hX]; simp only [vecHdr, List.append_assoc]
  have haxg : BoxAddr ax (dl.length + 16 + ((u64Bytes cap).toList ++ dr).length) := by
    have h8 : ((u64Bytes cap).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [h8, show dl.length + 16 + (8 + dr.length) = dl.length + 24 + dr.length by omega]
    exact hax
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  obtain ⟨hb0, hb1, hb2⟩ := id hab
  simp only [vecPushGrowFrame, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons,
    List.map_nil] at ⊢
  minirust_steps_to [GrowOne.RawVec_grow_one]
  minirust_call_h (growOne_summary o prog gp fp vp ns.GrowOne hG pG cap hc hc') entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  -- the new buffer is in `grow_one`'s `junk`, after the 33 allocations made before the call
  obtain ⟨j, rfl⟩ : ∃ j, kn = pre.length + (j + 33) := ⟨kn - (pre.length + 33), by omega⟩
  minirust_lookup at hpost
  replace hpost : junk[j]? = some _ := getElem?_of_index_eq hpost (by omega)
  have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
  have hJ' := fun hh : j < junk.length =>
    Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  -- the element goes right after `db` in the new buffer
  have hwr : cap * 8 + 8 ≤ (db.length : Int) + ((List.replicate ((8 * max 4 (2 * cap)).toNat -
      db.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).length : Nat) := by
    have ht : (((8 * max 4 (2 * cap)).toNat : Nat) : Int) = 8 * max 4 (2 * cap) :=
      Int.toNat_of_nonneg (by omega)
    have hm : 2 * cap ≤ max 4 (2 * cap) := le_max_right _ _
    rw [List.length_replicate]; omega
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (j + 33), an, by omega, ⟨ha0, ha1, ha2⟩, ?_⟩
  unfold CallExitH
  -- the `()` result writes nothing: `r` keeps its allocation
  rw [List.set_eq_self_of_getElem? (l := (_ : List Allocation)) (i := r)
    (a := (⟨#[], raddr, 1, .Stack, true, ()⟩ : Allocation)) ?hr]
  case hr => rw [List.getElem?_set_ne hrk, List.getElem?_set_ne (Ne.symm hrb)]; exact hR
  simp only [vecHdr, u64Bytes, List.toList_toArray, List.append_assoc, List.cons_append,
    List.nil_append]
  refine ⟨_, _, _, ?cj, ?post, rfl⟩
  case cj =>
    simp only [CallJunk.cons_iff, CallJunk.append_iff, true_and, and_true, reduceCtorEq,
      false_and, or_false]
    refine ⟨CallJunk.set_heap ?junk rfl ?len, ?dead⟩
    case junk => exact CallJunk.of_eq hcj (by minirust_lookup_disch)
    case len => simp only [List.mem_singleton, List.length_set]; omega
    case dead => apply CallJunk.of_dead; simp
  case post =>
    minirust_lookup
    rw [List.set8_sub _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega),
      show (cap * 8).toNat - db.length = 0 by omega]
    simp only [List.take_zero, List.nil_append, List.drop_replicate, Nat.zero_add,
      List.cons_append, signed64_emod_emod]

/-- **`self.push(v)`** of an empty `Vec<i64>` (capacity and length 0, at `ax + dl.length` in
allocation `kx`, any pointer bytes `pb`): the buffer becomes a new heap allocation `kn` of 32
bytes holding `v`, then uninitialised bytes; capacity 4, length 1. -/
theorem vecPushGrow0_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPushGrow.Names) (hb : VecPushGrow.Body prog ns) (hp : VecPushGrow.Ptrs fp ns)
    (v : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl pb dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr 0 pb 0 ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      pb.length = 8 → dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 32 < 18446744073709551616) ∧
          CallExitH prog gp fp vp
            (pre.set kx ⟨(dl ++ vecHdr 4 (ptrBytes kn an) 1 ++ dr).toArray, ax, 8, kd, true, ()⟩)
            r raddr 1 #[] [kn]
            (fun allocs => allocs[kn]? = some
              ⟨(i64Bytes v ++ List.replicate 24
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes v).toArray, x2, 8, .Stack, true, ()⟩])
          acc (vecPushGrowFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl pb dr hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hpb hdl hax hrk
  subst hk
  have hG := hb.GrowOne; have pG := hp.GrowOne
  have := hG.RawVec_grow_one; have := pG.RawVec_grow_one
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
  -- `grow_one` sees the `RawVecInner` (capacity, pointer); the length is in its `dr`
  have hXg : pre[kx]? = some ⟨(dl ++ (u64Bytes 0).toList ++ pb ++
      ((u64Bytes 0).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hX]; simp only [vecHdr, List.append_assoc]
  have haxg : BoxAddr ax (dl.length + 16 + ((u64Bytes 0).toList ++ dr).length) := by
    have h8 : ((u64Bytes 0).toList ++ dr).length = 8 + dr.length := by simp [u64Bytes]; omega
    rw [h8, show dl.length + 16 + (8 + dr.length) = dl.length + 24 + dr.length by omega]
    exact hax
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5 p6 p7,
      pb = [p0, p1, p2, p3, p4, p5, p6, p7] := by
    match pb, hpb with
    | [p0, p1, p2, p3, p4, p5, p6, p7], _ => exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩
  simp only [vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [vecPushGrowFrame, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons,
    List.map_nil] at ⊢
  minirust_steps_to [GrowOne.RawVec_grow_one]
  minirust_call_h (growOne0_summary o prog gp fp vp ns.GrowOne hG pG) entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  -- the new buffer is in `grow_one`'s `junk`, after the 33 allocations made before the call
  obtain ⟨j, rfl⟩ : ∃ j, kn = pre.length + (j + 33) := ⟨kn - (pre.length + 33), by omega⟩
  minirust_lookup at hpost
  replace hpost : junk[j]? = some _ := getElem?_of_index_eq hpost (by omega)
  have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
  have hJ' := fun hh : j < junk.length =>
    Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append,
    List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (j + 33), an, by omega, ⟨ha0, ha1, ha2⟩, ?_⟩
  unfold CallExitH
  -- the `()` result writes nothing: `r` keeps its allocation
  rw [List.set_eq_self_of_getElem? (l := (_ : List Allocation)) (i := r)
    (a := (⟨#[], raddr, 1, .Stack, true, ()⟩ : Allocation)) ?hr]
  case hr => rw [List.getElem?_set_ne hrk]; exact hR
  simp only [vecHdr, u64Bytes, List.toList_toArray, List.append_assoc, List.cons_append,
    List.nil_append]
  refine ⟨_, _, _, ?cj, ?post, rfl⟩
  case cj =>
    simp only [CallJunk.cons_iff, CallJunk.append_iff, true_and, and_true, reduceCtorEq,
      false_and, or_false]
    refine ⟨CallJunk.set_heap ?junk rfl ?len, ?dead⟩
    case junk => exact CallJunk.of_eq hcj (by minirust_lookup_disch)
    case len => simp only [List.mem_singleton, List.length_set]; omega
    case dead => apply CallJunk.of_dead; simp
  case post =>
    minirust_lookup
    simp only [signed64_emod_emod, List.replicate_succ, List.replicate_zero]

end MiniRust.Library
