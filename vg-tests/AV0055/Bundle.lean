import AV0055.FromRing
import AV0055.ToRing
import AV0055.DequeueRing

/-! AV-0055: `dequeue` for any program that holds it, and what each of its four cases leaves. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

theorem ringList_tail (xs : List Int) (n : Nat) (h : 0 < xs.length) :
    ringList (xs ++ List.replicate n 0) ((0 + 1) % (xs ++ List.replicate n (0 : Int)).length) (xs.length - 1) = xs.tail := by
  have hl : (xs ++ List.replicate n (0 : Int)).length = xs.length + n := by simp
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i + 1 < xs.length := by simp at h2; omega
  have e : (1 % (xs.length + n) + i) % (xs.length + n) = i + 1 := by
    rw [Nat.mod_eq_of_lt (show 1 < xs.length + n by omega), Nat.mod_eq_of_lt (by omega)]; omega
  simp only [List.getElem_map, List.getElem_range, hl, Nat.zero_add, e, List.getElem_tail]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]; rfl

theorem mem_ring {xs : List Int} {n : Nat} {P : Int → Prop} (h : ∀ x ∈ xs, P x) (h0 : P 0) : ∀ y ∈ xs ++ List.replicate n (0 : Int), P y := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.eq_of_mem_replicate hy]; exact h0

minirust_generic_library Deq from "program.json" fn 3 uses ToRing, DeqRing, FromRing

/-- The machine after `dequeue` returned: the argument's buffer `kb` freed, the return place `r` with the head `v` and the new ring (elements `tl`,
buffer `p`), every other allocation that the call made dead. -/
def DeqExit (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (r : Nat) (raddr : Int) (kb : Nat) (ab : Int) (v : Int) (tl : List Int) (n : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (p : Option (Nat × Int)) (junk : List Allocation) (accs : List Access) (chs : Nat) (A : List Allocation),
    A = (vecFree pre 8 (some (kb, ab)) (i64Data (v :: tl))).set r
      ⟨(i64Bytes v ++ (vecHdr tl.length (vecPtr 8 p) tl.length ++ (u64Bytes ((tl.length + 1 + n : Nat) : Int)).toList)).toArray, raddr, 8, .Stack, true, ()⟩ ++ junk ∧
    (∀ (j : Nat) (a : Allocation), junk[j]? = some a → a.live = false ∨ ∃ an, p = some (pre.length + j, an)) ∧
    (∀ (k : Nat) (a : Int), p = some (k, a) → pre.length ≤ k) ∧ VecBuf 8 8 A tl.length p (i64Data tl) ∧
    m = soloMachine prog gp fp vp A accs ({ cf with next_block := nb, next_stmt := 0 } :: callers) out chs

/-- `DeqExit` before the elements' abstraction, `tl` not empty: the new buffer `kn` holds `tl`; what else the call left on the heap (`rs`) is dead. -/
def DeqNe (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (r : Nat) (raddr : Int) (kb : Nat) (ab : Int) (v : Int) (tl : List Int) (c : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (kn : Nat) (an : Int) (rs : List Nat), pre.length ≤ kn ∧ LocalAddr an 8 (8 * tl.length) ∧
    CallExitH prog gp fp vp (vecFree pre 8 (some (kb, ab)) (i64Data (v :: tl))) r raddr 8
      (i64Bytes v ++ (vecHdr tl.length (ptrBytes kn an) tl.length ++ (u64Bytes c).toList)).toArray (kn :: rs)
      (fun allocs => allocs[kn]? = some ⟨(i64Data tl).toArray, an, 8, .Heap, true, ()⟩ ∧ ∀ i ∈ rs, ∃ a : Allocation, allocs[i]? = some a ∧ a.live = false)
      cf callers nb out m

/-- `DeqExit` before the elements' abstraction, no element left: what the call left on the heap (`rs`) is dead. -/
def DeqZero (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (r : Nat) (raddr : Int) (kb : Nat) (ab : Int) (v : Int) (tl : List Int) (c : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ rs : List Nat, CallExitH prog gp fp vp (vecFree pre 8 (some (kb, ab)) (i64Data (v :: tl))) r raddr 8
      (i64Bytes v ++ (vecHdr 0 (vecPtr 8 none) 0 ++ (u64Bytes c).toList)).toArray rs
      (fun allocs => ∀ i ∈ rs, ∃ a : Allocation, allocs[i]? = some a ∧ a.live = false) cf callers nb out m

theorem DeqNe.exit {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {kb : Nat} {ab : Int} {v : Int} {tl : List Int} {n : Nat}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h0 : 0 < tl.length) (hb : 8 * tl.length ≤ I64_MAX)
    (h : DeqNe prog gp fp vp pre r raddr kb ab v tl ((tl.length + 1 + n : Nat) : Int) cf callers nb out m) :
    DeqExit prog gp fp vp pre r raddr kb ab v tl n cf callers nb out m := by
  obtain ⟨kn, an, rs, hk, hal, junk, accs, chs, hcj, ⟨hp, hd⟩, rfl⟩ := h
  refine ⟨some (kn, an), junk, accs, chs, _, rfl, ?_, ?_, ?_, rfl⟩
  · intro j a ha
    rcases hcj j a ha with h | ⟨-, h⟩
    · exact .inl h.1
    · rw [vecFree_length] at h
      rcases List.mem_cons.mp h with h | h
      · exact .inr ⟨an, by rw [h]⟩
      · obtain ⟨b, hb1, hb2⟩ := hd _ h
        rw [List.getElem?_append_right (by simp), List.length_set, vecFree_length, Nat.add_sub_cancel_left, ha] at hb1
        obtain rfl := Option.some.inj hb1
        exact .inl hb2
  · intro k a h
    cases h; exact hk
  · refine ⟨h0, hb, hp, ?_, ?_⟩
    · rw [i64Data_length]; exact_mod_cast hal
    · rw [i64Data_length]

theorem DeqZero.exit {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {kb : Nat} {ab : Int} {v : Int} {n : Nat}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : DeqZero prog gp fp vp pre r raddr kb ab v [] ((0 + 1 + n : Nat) : Int) cf callers nb out m) :
    DeqExit prog gp fp vp pre r raddr kb ab v [] n cf callers nb out m := by
  obtain ⟨rs, junk, accs, chs, hcj, hd, rfl⟩ := h
  refine ⟨none, junk, accs, chs, _, rfl, ?_, ?_, ⟨rfl, rfl⟩, rfl⟩
  · intro j a ha
    rcases hcj j a ha with h | ⟨-, h⟩
    · exact .inl h.1
    · rw [vecFree_length] at h
      obtain ⟨b, hb1, hb2⟩ := hd _ h
      rw [List.getElem?_append_right (by simp), List.length_set, vecFree_length, Nat.add_sub_cancel_left, ha] at hb1
      obtain rfl := Option.some.inj hb1
      exact .inl hb2
  · intro k a h; cases h

end MiniRust.VGTest.AV0055
