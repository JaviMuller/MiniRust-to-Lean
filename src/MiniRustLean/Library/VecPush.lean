import MiniRustLean.Library.Vec
import MiniRustLean.Library.GlobalDealloc
import MiniRustLean.Library.BoxNew

/-!
# `Vec::<i64>::push`, in every program

`vecPushFast_summary`: a push while the length is below the capacity (no reallocation) stores
the element at `len` and increments `len`. The push that reallocates (`grow_one`) is in
`Library/VecGrow.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Eight consecutive `set`s from `i` write the list `[b0, …, b7]` over `l` at `i`. -/
theorem List.set8 {α} (l : List α) (i : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : α) (h : i + 8 ≤ l.length) :
    ((((((((l.set i b0).set (i + 1) b1).set (i + 2) b2).set (i + 3) b3).set (i + 4) b4).set
      (i + 5) b5).set (i + 6) b6).set (i + 7) b7) =
      l.take i ++ [b0, b1, b2, b3, b4, b5, b6, b7] ++ l.drop (i + 8) := by
  apply List.ext_getElem?
  intro j
  rcases Nat.lt_or_ge j i with hj | hj
  · rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_take]; omega)]
    simp (disch := omega) only [List.getElem?_set_ne, List.getElem?_take_of_lt]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hl : (l.take i).length = i := by rw [List.length_take]; omega
    rw [List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ 8 ≤ d)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hd
    all_goals try (simp (disch := first | omega | (simp only [List.length_set]; omega)) only [List.getElem?_set_ne,
      List.getElem?_set_self, Nat.add_zero, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ]; done)
    rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp (disch := omega) only [List.getElem?_set_ne, List.getElem?_drop, List.length_cons,
      List.length_nil]
    congr 1; omega

attribute [local minirust_simps] Int.toNat_add_add_sub Nat.add_sub_add_left List.drop_length_add
  List.drop_add_length List.drop_left List.take_left' List.drop_append_of_le_length
  List.take_append_of_le_length List.drop_length List.take_length

-- `Vec::<i64>::push(&mut self, v)`.
minirust_library VecPush from "rust/lib.json" fn 21

/-- `Vec::push`'s frame right after the `Call` (locals 0–2: return slot, `self`, `value`). -/
def vecPushFrame (ns : VecPush.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecPush.Vec_push ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`Vec::<i64>::push(&mut v, x)` without reallocation**: with `v` a `Vec` header (`vecHdr cap
(ptr to kb) n`) at `kx` and `n < cap`, the element is stored at byte `8 * n` of the buffer `kb`
and the header's length becomes `n + 1`. -/
theorem vecPushFast_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecPush.Names) (hb : VecPush.Body prog ns) (hp : VecPush.Ptrs fp ns)
    (n cap v : Int) (hn : 0 ≤ n) (hnc : n < cap) (hc : cap ≤ 1152921504606846975) :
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
      pre[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r → kx ≠ kb →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → db.length = 8 * cap →
      BoxAddr ab db.length →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kb ⟨(db.take (8 * n).toNat ++ i64Bytes v ++ db.drop ((8 * n).toNat + 8)).toArray,
              ab, 8, .Heap, true, ()⟩).set kx
            ⟨(dl ++ vecHdr cap (ptrBytes kb ab) (n + 1) ++ dr).toArray, ax, 8, kd, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes v).toArray, x2, 8, .Stack, true, ()⟩])
          acc (vecPushFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab db hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hdl hax hrk hxb hB hdb hab
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hB' : ∀ hh : kb < pre.length, pre[kb] = ⟨db.toArray, ab, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hB)
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hb0, hb1, hb2⟩ := hab
  have hrb : r ≠ kb := by
    rintro rfl; rw [hB] at hR; simp at hR
  have hR2 : (pre.set kb ⟨(db.take (8 * n).toNat ++ i64Bytes v ++ db.drop ((8 * n).toNat + 8)).toArray,
      ab, 8, .Heap, true, ()⟩)[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hrb)]; exact hR
  have hlen : (n * 8).toNat + 8 ≤ db.length := by omega
  simp only [vecPushFrame, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil,
    vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc]
    at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc] at hR2
  rw [List.set_set_of_getElem? _ _ _ _ _ hrk.symm hR2]
  rw [show n * 8 = 8 * n by omega, List.set8 db _ _ _ _ _ _ _ _ _ (by omega)]
  simp only [signed64_emod_emod, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨_, _, _, ?_, rfl⟩
  simp

end MiniRust.Library
