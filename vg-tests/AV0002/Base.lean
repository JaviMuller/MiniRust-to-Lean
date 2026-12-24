import MiniRustLean.Library.RangeNext
import MiniRustLean.Library.RangeIntoIter
import MiniRustLean.Library.SliceIterNext
import MiniRustLean.Library.VecIndex
import MiniRustLean.Library.VecIter
import MiniRustLean.Library.VecDeref
import MiniRustLean.Library.Slices
import MiniRustLean.Library.ScalarFns
import MiniRustLean.Library.DropOwned
import MiniRustLean.Library.VecFromElem
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.TypedTuple
import MiniRustLean.Proof.SliceRef
import MiniRustLean.Library.MapForEach
import MiniRustLean.Library.CollectRange
import MiniRustLean.Frontend.Elab
import AV0002.Bundle

/-! AV-0002: the bytes of rows and distances, the relation `Ext` (which allocations a part of the run changes, kills or leaves alive),
and what `map` and `collect` do (`MapTo`, `CollectTo`). -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## The relation between the allocations at two loop heads -/

/-- The shape of an allocation: all but its bytes. -/
def sh (a : Allocation) : Int × Nat × AllocationKind × Bool × Nat := (a.addr, a.align, a.kind, a.live, a.data.size)

/-- The allocation is dead: a local, or freed. -/
def Dead (a : Allocation) : Prop := a.live = false

/-- From the allocations `P` to `P'`: only `S` changed its bytes, `K` died, everything new but `N` is dead. -/
structure Ext (S N K : Nat → Prop) (P P' : List Allocation) : Prop where
  len : P.length ≤ P'.length
  keep : ∀ i, i < P.length → ¬ S i → ¬ K i → P'[i]? = P[i]?
  shape : ∀ i, i < P.length → ¬ K i → (P'[i]?).map sh = (P[i]?).map sh
  dead : ∀ i, i < P.length → K i → ∀ a, P'[i]? = some a → Dead a
  new : ∀ i, P.length ≤ i → ¬ N i → ∀ a, P'[i]? = some a → Dead a

abbrev No : Nat → Prop := fun _ => False

theorem Dead.of_shape {a b : Allocation} (h : sh a = sh b) (hb : Dead b) : Dead a := by
  simp only [sh, Prod.mk.injEq] at h
  exact h.2.2.2.1.trans hb

theorem Ext.refl (S N : Nat → Prop) (P : List Allocation) : Ext S N No P P :=
  ⟨Nat.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h.elim, fun i h _ a h' => by rw [List.getElem?_eq_none h] at h'; cases h'⟩

theorem Ext.dead_after {S N K : Nat → Prop} {P P' : List Allocation} (h : Ext S N K P P') {i : Nat} (hi : i < P.length) (hP : ∀ a, P[i]? = some a → Dead a) :
    ∀ a, P'[i]? = some a → Dead a := by
  intro a ha
  by_cases hK : K i
  · exact h.dead i hi hK a ha
  · have := h.shape i hi hK
    rw [ha, List.getElem?_eq_getElem hi] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact Dead.of_shape this (hP _ (List.getElem?_eq_getElem hi))

/-- One run after another. -/
theorem Ext.trans {S N K S' N' K' S'' N'' K'' : Nat → Prop} {P P' P'' : List Allocation} (h : Ext S N K P P') (h' : Ext S' N' K' P' P'')
    (hS : ∀ i, i < P.length → (S i ∨ S' i) → ¬ K'' i → S'' i) (hK : ∀ i, i < P.length → (K'' i ↔ K i ∨ K' i))
    (hN : ∀ i, P.length ≤ i → i < P'.length → N i → ¬ K' i → N'' i) (hN' : ∀ i, P'.length ≤ i → N' i → N'' i) : Ext S'' N'' K'' P P'' := by
  have hl := h.len
  refine ⟨hl.trans h'.len, fun i hi hs hk => ?_, fun i hi hk => ?_, fun i hi hk a ha => ?_, fun i hi hn a ha => ?_⟩
  · have hk' := mt (hK i hi).mpr hk
    exact (h'.keep i (by omega) (fun hs' => hs (hS i hi (.inr hs') hk)) (fun h => hk' (.inr h))).trans
      (h.keep i hi (fun hs' => hs (hS i hi (.inl hs') hk)) (fun h => hk' (.inl h)))
  · have hk' := mt (hK i hi).mpr hk
    exact (h'.shape i (by omega) (fun h => hk' (.inr h))).trans (h.shape i hi (fun h => hk' (.inl h)))
  · rcases (hK i hi).mp hk with hk | hk
    · exact h'.dead_after (by omega) (h.dead i hi hk) a ha
    · exact h'.dead i (by omega) hk a ha
  · by_cases hi' : i < P'.length
    · by_cases hk : K' i
      · exact h'.dead i hi' hk a ha
      · exact h'.dead_after hi' (h.new i hi fun hN0 => hn (hN i hi hi' hN0 hk)) a ha
    · exact h'.new i (by omega) (fun hN0 => hn (hN' i (by omega) hN0)) a ha

theorem Ext.slot {S N K : Nat → Prop} {P P' : List Allocation} (h : Ext S N K P P') {i : Nat} {a : Int} {s al : Nat} (hs : RetSlot P i a s al) (hk : ¬ K i) :
    RetSlot P' i a s al := by
  obtain ⟨d, h1, h2, h3⟩ := hs.elim
  have h4 := h.shape i h2 hk
  rw [h3, Option.map_some] at h4
  obtain ⟨b, h5, h6⟩ := Option.map_eq_some_iff.mp h4
  simp only [sh, Prod.mk.injEq] at h6
  unfold RetSlot
  rw [h5]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.trans h1⟩

theorem Ext.get {S N K : Nat → Prop} {P P' : List Allocation} (h : Ext S N K P P') {i : Nat} {a : Allocation} (hs : P[i]? = some a) (hS : ¬ S i) (hk : ¬ K i) :
    P'[i]? = some a := (h.keep i (List.getElem?_eq_some_iff.mp hs).1 hS hk).trans hs

theorem Ext.buf {S N K : Nat → Prop} {P P' : List Allocation} (h : Ext S N K P P') {sz al cap : Nat} {q : Option (Nat × Int)} {d : Bytes}
    (hB : VecBuf sz al P cap q d) (hS : ∀ i a, q = some (i, a) → ¬ S i ∧ ¬ K i) : VecBuf sz al P' cap q d :=
  hB.frame fun i a hq => h.keep i (hB.lt_length i a hq) (hS i a hq).1 (hS i a hq).2

/-! ### `Ext` of an executed memory: `(P.set i a).set j b … ++ tail` -/

/-- Same length, same shapes but at `K`, where the allocations are dead. -/
structure ShEq (K : Nat → Prop) (P L : List Allocation) : Prop where
  len : L.length = P.length
  shape : ∀ i, ¬ K i → (L[i]?).map sh = (P[i]?).map sh

theorem ShEq.refl (K : Nat → Prop) (P : List Allocation) : ShEq K P P := ⟨rfl, fun _ _ => rfl⟩

theorem ShEq.set {K : Nat → Prop} {P L : List Allocation} {j : Nat} {a : Allocation} (h : ShEq K P L) (hj : K j ∨ (P[j]?).map sh = some (sh a)) :
    ShEq K P (L.set j a) := by
  refine ⟨by simpa using h.len, fun i hk => ?_⟩
  rw [List.getElem?_set]
  split
  · next e =>
    subst e
    have hj := hj.resolve_left hk
    split
    · rw [hj]; rfl
    · next hl =>
      rw [List.getElem?_eq_none (by rw [← h.len]; omega)] at hj; cases hj
  · exact h.shape i hk

/-- The new allocations, from id `b` on, are dead but for `N`. -/
def NewOk (N : Nat → Prop) (b : Nat) (tl : List Allocation) : Prop := ∀ j a, tl[j]? = some a → ¬ N (b + j) → Dead a

theorem NewOk.nil (N : Nat → Prop) (b : Nat) : NewOk N b [] := fun _ _ h => by simp at h
theorem NewOk.cons {N : Nat → Prop} {b : Nat} {x : Allocation} {tl : List Allocation} (hx : N b ∨ Dead x) (h : NewOk N (b + 1) tl) : NewOk N b (x :: tl) := by
  intro j a hj hn
  cases j with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact hx.resolve_left hn
  | succ j => exact h j a (by simpa using hj) (by rwa [show b + 1 + j = b + (j + 1) by omega])
theorem NewOk.append {N : Nat → Prop} {b : Nat} {l tl : List Allocation} (hl : NewOk N b l) (h : NewOk N (b + l.length) tl) : NewOk N b (l ++ tl) := by
  intro j a hj hn
  by_cases hj' : j < l.length
  · rw [List.getElem?_append_left hj'] at hj; exact hl j a hj hn
  · rw [List.getElem?_append_right (by omega)] at hj
    exact h _ a hj (by rwa [show b + l.length + (j - l.length) = b + j by omega])
theorem NewOk.of_dead {N : Nat → Prop} {b : Nat} {l : List Allocation} (h : ∀ a ∈ l, a.live = false ∧ a.kind = .Stack) : NewOk N b l :=
  fun _ a hj _ => (h a (List.mem_of_getElem? hj)).1

/-- The killed indices `K` hold dead allocations, one store after the other (the last one first). -/
theorem dead_set {K : Nat → Prop} {L : List Allocation} {j : Nat} {b : Allocation} (hb : b.live = false)
    (h : ∀ i, K i ∧ i ≠ j → ∀ a, L[i]? = some a → Dead a) : ∀ i, K i → ∀ a, (L.set j b)[i]? = some a → Dead a := by
  intro i hi a ha
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set] at ha
    simp only [ite_true] at ha
    split at ha
    · cases ha; exact hb
    · cases ha
  · rw [List.getElem?_set_ne (fun h => hij h.symm)] at ha
    exact h i ⟨hi, hij⟩ a ha

theorem dead_keep {K : Nat → Prop} {L : List Allocation} {j : Nat} {b : Allocation} (hj : ¬ K j)
    (h : ∀ i, K i → ∀ a, L[i]? = some a → Dead a) : ∀ i, K i → ∀ a, (L.set j b)[i]? = some a → Dead a := by
  intro i hi a ha
  rw [List.getElem?_set_ne (show j ≠ i from fun h => hj (by rw [h]; exact hi))] at ha
  exact h i hi a ha

theorem dead_start {K : Nat → Prop} {L : List Allocation} {n : Nat} (h : ∀ i, K i → ∀ a, L[i]? = some a → Dead a) :
    ∀ i, i < n → K i → ∀ a, L[i]? = some a → Dead a := fun i _ => h i

/-- Every killed index is dead. -/
macro "dead_exec" : tactic => `(tactic| (
  refine dead_start ?_
  repeat first
    | refine dead_set rfl ?_
    | (refine dead_keep ?_ ?_; · (try beta_reduce); omega)
  exact fun i h => absurd h (by (try beta_reduce); omega)))

theorem Ext.of_exec {S N K : Nat → Prop} {P L tl : List Allocation} (hL : ShEq K P L) (hK : ∀ i, i < P.length → ¬ S i → ¬ K i → L[i]? = P[i]?)
    (hD : ∀ i, i < P.length → K i → ∀ a, L[i]? = some a → Dead a) (hN : NewOk N P.length tl) : Ext S N K P (L ++ tl) := by
  have hl := hL.len
  refine ⟨by simp [hl], fun i hi hs hk => ?_, fun i hi hk => ?_, fun i hi hk a ha => ?_, fun i hi hn a ha => ?_⟩
  · rw [List.getElem?_append_left (by omega)]; exact hK i hi hs hk
  · rw [List.getElem?_append_left (by omega)]; exact hL.shape i hk
  · rw [List.getElem?_append_left (by omega)] at ha; exact hD i hi hk a ha
  · rw [List.getElem?_append_right (by omega)] at ha
    exact hN _ a ha (by rwa [show P.length + (i - L.length) = i by omega])

theorem Ext.of_exec0 {S N K : Nat → Prop} {P L : List Allocation} (hL : ShEq K P L) (hK : ∀ i, i < P.length → ¬ S i → ¬ K i → L[i]? = P[i]?)
    (hD : ∀ i, i < P.length → K i → ∀ a, L[i]? = some a → Dead a) : Ext S N K P L := by
  simpa only [List.append_nil] using Ext.of_exec hL hK hD (NewOk.nil N P.length)

/-- `dead_set` for a list of indices, in the order of the stores (the last one first). -/
theorem dead_cons {l : List Nat} {L : List Allocation} {j : Nat} {b : Allocation} (hb : b.live = false)
    (h : ∀ i, i ∈ l → ∀ a, L[i]? = some a → Dead a) : ∀ i, i ∈ j :: l → ∀ a, (L.set j b)[i]? = some a → Dead a :=
  dead_set hb fun i hi => h i ((List.mem_cons.mp hi.1).resolve_left hi.2)

theorem dead_of_list {K : Nat → Prop} {l : List Nat} {L : List Allocation} (hl : ∀ i, K i → i ∈ l)
    (h : ∀ i, i ∈ l → ∀ a, L[i]? = some a → Dead a) : ∀ i, K i → ∀ a, L[i]? = some a → Dead a := fun i hi => h i (hl i hi)

theorem mem_off {k n : Nat} {l : List Nat} (h : ∀ m, m < n → m ∈ l) {i : Nat} (h1 : k ≤ i) (h2 : i < k + n) : i ∈ l.map (k + ·) :=
  List.mem_map.mpr ⟨i - k, h _ (by omega), by omega⟩

/-- `NewOk` of an explicit list of allocations and callees' dead ones. -/
macro "new_ok" : tactic => `(tactic| (
  repeat first
    | exact NewOk.nil _ _
    | (refine NewOk.cons ?_ ?_; · first | exact .inr rfl | exact .inl (by (try beta_reduce); first | omega | (simp only [List.length_cons, List.length_append, List.length_nil]; omega)))
    | (refine NewOk.append ?_ ?_; · first | exact NewOk.of_dead (by assumption) | (refine NewOk.of_dead ?_; minirust_junk_parts))
    | exact NewOk.of_dead (by assumption)))

/-- `Ext` of an executed memory without deaths among the old allocations; `h` finds the shapes of the ones written. -/
macro "ext_exec" "[" hs:term,* "]" : tactic => do
  let alts ← hs.getElems.mapM fun h => `(tactic| exact $h)
  `(tactic| (
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ (fun _ _ h => False.elim h) ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first $[| $alts:tactic]*)
  · intro i hi hs _
    (try dsimp only at hs)
    repeat rw [List.getElem?_set_ne (by omega)]
  · new_ok))

theorem sh_of {P : List Allocation} {j : Nat} {a b : Allocation} (h : P[j]? = some b) (e : sh b = sh a) : (P[j]?).map sh = some (sh a) := by
  rw [h, Option.map_some, e]

open Lean Elab Tactic Meta in
/-- `keep_only [h, …]`: clears every other hypothesis (the propositions; `omega` reads them all). -/
elab "keep_only" "[" hs:ident,* "]" : tactic => withMainContext do
  let keep ← hs.getElems.mapM fun h => getFVarId h
  let mut g ← getMainGoal
  for d in (← getLCtx).foldr (fun d l => d :: l) [] do
    if d.isImplementationDetail || keep.contains d.fvarId then continue
    if ← isProp d.type then g ← g.tryClear d.fvarId
  replaceMainGoal [g]

/-- A lookup in an executed memory: of one of the slots written. -/
macro "look" : tactic => `(tactic| (
  repeat rw [List.append_assoc]
  rw [List.getElem?_append_left (by (try simp only [List.length_set]); omega)]
  repeat rw [List.getElem?_set_ne (by omega)]
  exact List.getElem?_set_self (by (try simp only [List.length_set]); omega)))

theorem VecBuf.set_ne {sz al : Nat} {A : List Allocation} {cap k j : Nat} {a : Int} {d : Bytes} {x : Allocation} (h : VecBuf sz al A cap (some (k, a)) d)
    (hj : j ≠ k) : VecBuf sz al (A.set j x) cap (some (k, a)) d :=
  h.frame fun k' a' e => by cases e; exact List.getElem?_set_ne hj

/-- The conclusions about the locals made on the way: order of ids, addresses, slots, lookups. -/
macro "fresh_addr" : tactic => `(tactic| exact ⟨by omega, by omega, by omega⟩)

/-- A slot, or a lookup, among the allocations made on the way. -/
macro "fresh_slot" : tactic => `(tactic| first
  | minirust_call_side
  | (unfold RetSlot; minirust_lookup; done)
  | (unfold RetSlot; minirust_lookup; first | rfl | (simp; done))
  | (minirust_lookup; first | done | rfl))

theorem SliceRef.set_ne {sz al : Nat} {A : List Allocation} {n k j : Nat} {a : Int} {x : Allocation} (h : SliceRef sz al A n (some (k, a)))
    (hj : j ≠ k) : SliceRef sz al (A.set j x) n (some (k, a)) :=
  h.frame fun k' a' e => by cases e; exact List.getElem?_set_ne hj

/-- A callee's slice through writes to other slots; a return slot behind earlier callees' allocations. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      repeat (first | assumption | refine SliceRef.append _ ?_ | refine SliceRef.set_ne ?_ (by omega))
      done))
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (unfold RetSlot; minirust_lookup; first | done | rfl | (simp; done)))

/-- A callee's `VecBuf` through writes to other slots. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      repeat (first | assumption | refine VecBuf.append ?_ _ | refine VecBuf.set_ne ?_ (by omega))
      done))

/-! ## The bytes of a row -/

/-- The bytes of an edge `(v, w)`. -/
def pairBytes (e : Nat × Int) : Bytes := (u64Bytes e.1).toList ++ i64Bytes e.2
/-- The bytes of a row. -/
def rowData (es : List (Nat × Int)) : Bytes := es.flatMap pairBytes

theorem pairBytes_length (e : Nat × Int) : (pairBytes e).length = 16 := rfl

theorem rowData_length (es : List (Nat × Int)) : (rowData es).length = 16 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [rowData, List.flatMap_cons, List.length_append, pairBytes_length, List.length_cons, ← rowData, ih]; omega

theorem row_split {es : List (Nat × Int)} {j : Nat} (sp : Bytes) (h : j < es.length) :
    (rowData es ++ sp).drop (16 * j) = (u64Bytes es[j].1).toList ++ (i64Bytes es[j].2 ++ (rowData (es.drop (j + 1)) ++ sp)) := by
  have e : es = es.take j ++ es[j] :: es.drop (j + 1) := by simp
  have hA : (rowData (es.take j)).length = 16 * j := by rw [rowData_length, List.length_take, Nat.min_eq_left (by omega)]
  conv => lhs; rw [e]
  simp only [rowData, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [← rowData, List.drop_left' hA]
  simp only [pairBytes, List.append_assoc]

theorem row_load1 {es : List (Nat × Int)} {sp : Bytes} {j : Nat} (h : j < es.length) :
    List.take 8 (List.drop (16 * (j : Int)).toNat (rowData es ++ sp)) = (u64Bytes es[j].1).toList := by
  rw [show (16 * (j : Int)).toNat = 16 * j by omega, row_split sp h, List.take_left' (by simp [u64Bytes])]

theorem row_load2 {es : List (Nat × Int)} {sp : Bytes} {j : Nat} (h : j < es.length) :
    List.take 8 (List.drop (16 * (j : Int) + 8).toNat (rowData es ++ sp)) = i64Bytes es[j].2 := by
  rw [show (16 * (j : Int) + 8).toNat = 16 * j + 8 by omega, ← List.drop_drop, row_split sp h, List.drop_left' (by simp [u64Bytes]),
    List.take_left' (i64Bytes_length _)]

theorem row_sliceRef {A : List Allocation} {kr : Nat} {ar : Int} {rcap : Nat} {es : List (Nat × Int)} {sp : Bytes} (h : VecBuf 16 8 A rcap (some (kr, ar)) (rowData es ++ sp))
    {j m : Nat} (hm : j + (m + 1) = es.length) : SliceRef 16 8 A (m + 1) (some (kr, ar + 16 * j)) := by
  obtain ⟨h1, h2, h3, ⟨h4, h5, h6⟩, h7⟩ := h
  have hl := rowData_length es
  have e : rowData es ++ sp = (rowData es).take (16 * j) ++ (rowData es).drop (16 * j) ++ sp := by rw [List.take_append_drop]
  have l1 : ((rowData es).take (16 * j)).length = 16 * j := by rw [List.length_take]; omega
  have l2 : ((rowData es).drop (16 * j)).length = 16 * (m + 1) := by rw [List.length_drop]; omega
  refine ⟨ar, 8, .Heap, (rowData es).take (16 * j), (rowData es).drop (16 * j), sp, by rw [← e]; exact h3, l2, by rw [l1]; push_cast; rfl, by omega, ⟨by omega, h5, ?_⟩, ?_⟩
  · rw [← List.length_append, ← List.length_append, ← e]; exact h6
  · simp only [List.length_append] at h7; omega

/-! ## The bytes of the distances -/

theorem buf_load' {xs : List Int} {sp : Bytes} {m : Nat} (h : m < xs.length) :
    List.take 8 (List.drop (8 * (m : Int)).toNat (i64Data xs ++ sp)) = i64Bytes xs[m] := by
  have hl := i64Data_length xs
  have := i64Data_load xs m h
  rw [show ((m : Int) * 8).toNat = 8 * m by omega] at this
  rw [show (8 * (m : Int)).toNat = 8 * m by omega, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), this]
  rfl

/-- The target of a run as a variable (its machine has bound variables, which the tactics would find). -/
theorem Reaches.post_var {o : Oracle} {I : Machine BasicMemory → Prop} {Q : Outcome → Machine BasicMemory → Prop} {m : Machine BasicMemory}
    (h : ∀ J : Machine BasicMemory → Prop, (∀ m', I m' → J m') → Reaches o J Q m) : Reaches o I Q m := h I fun _ h => h

/-! ## The drop of the distances -/

/-- `drop_in_place::<Vec<T>>` for a `T` that owns nothing, in the form of a call. -/
theorem dropVec_call (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : DropVec.Names) (sz al : Nat) (hb : DropVec.Body prog ns sz al) (hp : DropVec.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf sz al pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.ptr_drop_in_place_103 (vecPtr al p) n pre pre)
    (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap : Nat)
    (n : Int) (d : Bytes) :
    pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 → pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → VecBuf sz al pre cap p d → (∀ kb ab, p = some (kb, ab) → kx ≠ kb) → 0 ≤ n → n ≤ cap →
    Reaches o (CallExitZ prog gp fp vp (vecFree pre al p d) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 (DropVec.ptr_drop_in_place ns sz al) 5 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro hk h0 h1 hX hdl hax hB hxn hn0 hnc
  obtain ⟨-, -, f, ls, bl, st, hf, hn, H⟩ :=
    dropVec o prog gp fp vp ns sz al hb hp hsz hsz2 hal kx ax kd kd dl dr dl dr pre pre p cap n d hX hX rfl rfl hdl hax hxn hn0 hnc hB (hd pre p cap n d hB hn0 hnc)
  have e : f = DropVec.ptr_drop_in_place ns sz al := Option.some.inj (hn.symm.trans hb.ptr_drop_in_place)
  have hs : st = 5 := by
    have := congrArg (fun f : Function => f.start.id) (hf.symm.trans e)
    exact this
  subst hs
  rw [← e]
  simpa only [List.append_nil] using H [] k x0 x1 acc cf callers nb ub c out (by simpa using hk) h0 h1

/-- The bytes of `None::<Vec<Option<i64>>>`. -/
def noneBytes : Bytes := List.replicate 8 (.Init 255 none) ++ List.replicate 16 .Uninit

/-! ## A store into the distances -/

/-- The 8 bytes of `v` stored at element `k`. -/
theorem buf_set8 {ys : List Int} {sp : Bytes} {k : Nat} (hk : k < ys.length) (v : Int) (b0 b1 b2 b3 b4 b5 b6 b7 : AbstractByte BasicProvenance)
    (hb : i64Bytes v = [b0, b1, b2, b3, b4, b5, b6, b7]) :
    (((((((((i64Data ys ++ sp).set (8 * (k : Int)).toNat b0).set ((8 * (k : Int)).toNat + 1) b1).set ((8 * (k : Int)).toNat + 2) b2).set
      ((8 * (k : Int)).toNat + 3) b3).set ((8 * (k : Int)).toNat + 4) b4).set ((8 * (k : Int)).toNat + 5) b5).set ((8 * (k : Int)).toNat + 6) b6).set
      ((8 * (k : Int)).toNat + 7) b7) = i64Data (ys.set k v) ++ sp := by
  have h := i64Data_set ys k hk v
  have hl := i64Data_length ys
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb
  rw [show ((k : Int) * 8).toNat = 8 * k by omega] at h
  rw [show (8 * (k : Int)).toNat = 8 * k by omega]
  iterate 8 rw [List.set_append_left _ _ (by (try simp only [List.length_set]); omega)]
  rw [h]

theorem VecBuf.write {sz al : Nat} {A : List Allocation} {cap k : Nat} {a : Int} {d d' d'' : Bytes} (h : VecBuf sz al A cap (some (k, a)) d)
    (hl : d'.length = d.length) (e : d'' = d') : VecBuf sz al (A.set k ⟨d''.toArray, a, al, .Heap, true, ()⟩) cap (some (k, a)) d' := by
  subst e
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h3).1, by rw [hl]; exact h4, hl.trans h5⟩

theorem sh_buf {P : List Allocation} {kd : Nat} {ad : Int} {d d' : Bytes} (h : P[kd]? = some ⟨d.toArray, ad, 8, .Heap, true, ()⟩) (hl : d'.length = d.length) :
    (P[kd]?).map sh = some (sh ⟨d'.toArray, ad, 8, .Heap, true, ()⟩) := by
  rw [h, Option.map_some]
  simp only [sh, List.size_toArray, hl]
/-! ## The closure of `map` -/

/-- The bytes of an `Option<i64>`. -/
def optB : Option Int → Bytes
  | none => (u64Bytes 0).toList ++ List.replicate 8 .Uninit
  | some x => (u64Bytes 1).toList ++ i64Bytes x

theorem optB_length (x : Option Int) : (optB x).length = 16 := by cases x <;> simp [optB, u64Bytes, i64Bytes, i64LE]

/-- What the closure returns: no path, or the distance. -/
def obs (x : Int) : Option Int := if x = 9223372036854775807 then none else some x

/-! ## `map` and `collect`, by what they do -/

/-- `slice::Iter<i64>`, `Map` of it with a closure that captures nothing, `Vec<Option<i64>>`. -/
abbrev iterT : Ty := .Tuple [(0, .Tuple [(0, .Ptr (.Raw .None))] ⟨8, 8, none⟩ none), (8, .Ptr (.Raw .None)), (16, .Tuple [] ⟨0, 1, none⟩ none)] ⟨16, 8, none⟩ none
abbrev unitT : Ty := .Tuple [] ⟨0, 1, none⟩ none
abbrev mapT : Ty := .Tuple [(0, iterT), (16, unitT)] ⟨16, 8, none⟩ none
abbrev vecT : Ty :=
  .Tuple [(0, .Tuple [(0, .Tuple [(8, .Tuple [(0, .Tuple [(0, .Ptr (.Raw .None))] ⟨8, 8, none⟩ none), (8, unitT)] ⟨8, 8, none⟩ none),
    (0, .Tuple [(0, .Int ⟨.Unsigned, 8⟩)] ⟨8, 8, none⟩ none), (16, unitT)] ⟨16, 8, none⟩ none), (16, unitT)] ⟨16, 8, none⟩ none), (16, .Int ⟨.Unsigned, 8⟩)] ⟨24, 8, none⟩ none

/-- The buffer of the collected `Vec`: one `Option<i64>` for each number. -/
def outB (xs : List Int) : Bytes := xs.flatMap fun x => optB (obs x)

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))

/-- `map` pairs the iterator with the closure, in any memory (`Fn2To`'s lies behind the empty one). -/
def MapTo (n : FnName) : Prop := ∀ (kd : Nat) (a b : Int), 0 < a → a < 18446744073709551616 → 0 < b → b < 18446744073709551616 →
  Fn2To o prog gp fp vp n ⟨iterT, 16, 8⟩ ⟨unitT, 0, 1⟩ ⟨mapT, 16, 8⟩ (ptrBytes kd a ++ ptrBytes kd b) [] [] (ptrBytes kd a ++ ptrBytes kd b) []

/-- `collect` of the numbers `xs`, a slice in the allocation `kd`: a new buffer with one `Option<i64>` for each. -/
def CollectTo (n : FnName) : Prop := (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn vecT mapT ls bl st ∧ FnIn prog n f ∧
  ∀ (xs : List Int) (sp : Bytes) (kd : Nat) (ad : Int) (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre[kd]? = some ⟨(i64Data xs ++ sp).toArray, ad, 8, .Heap, true, ()⟩ → LocalAddr ad 8 (i64Data xs ++ sp).length → (∀ x ∈ xs, I64 x) →
    0 < xs.length → (16 : Int) * xs.length < 4611686018427387904 →
    pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 16 →
    Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
        (an % 8 = 0 ∧ 0 < an ∧ an + 16 * xs.length < 18446744073709551616 ∧ Fresh pre an (16 * xs.length)) ∧
        CallExitH prog gp fp vp pre r raddr 8 (vecHdr xs.length (vecPtr 8 (some (kn, an))) xs.length).toArray [kn]
          (fun allocs => allocs[kn]? = some ⟨(outB xs).toArray, an, 8, .Heap, true, ()⟩) cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kd ad ++ ptrBytes kd (ad + 8 * xs.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c)
end

end MiniRust.VGTest.AV0002
