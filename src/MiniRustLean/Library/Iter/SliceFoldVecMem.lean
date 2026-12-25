import MiniRustLean.Library.Bundles.FoldVec
import MiniRustLean.Library.Iter.SliceFoldLoop
import MiniRustLean.Proof.ClosureHeap
import MiniRustLean.Proof.EntryVec

/-!
# The memory of `slice::Iter::fold` with a `Vec` as accumulator

The caller's allocations, the accumulator's (`Owns`) and the dead ones during the fold (`FoldMem`), the call of the closure in it, and the locals of the fold.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- What lives in `L` (the ids `n`, `n + 1`, …) is in `ids`. -/
def DeadOut (n : Nat) (ids : List Nat) (L : List Allocation) : Prop := ∀ i a, L[i]? = some a → n + i ∉ ids → a.live = false

theorem DeadOut.nil (n : Nat) (ids : List Nat) : DeadOut n ids [] := fun i a h => by simp at h

theorem DeadOut.append_iff {n : Nat} {ids : List Nat} {A B : List Allocation} : DeadOut n ids (A ++ B) ↔ DeadOut n ids A ∧ DeadOut (n + A.length) ids B := by
  refine ⟨fun h => ⟨fun i a hi => h i a ?_, fun i a hi hn => h (A.length + i) a ?_ (by rwa [← Nat.add_assoc])⟩, fun ⟨hA, hB⟩ i a hi hn => ?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
  · rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; exact hi
  · by_cases hl : i < A.length
    · rw [List.getElem?_append_left hl] at hi; exact hA i a hi hn
    · rw [List.getElem?_append_right (by omega)] at hi
      exact hB _ a hi (by rwa [show n + A.length + (i - A.length) = n + i by omega])

theorem DeadOut.cons_iff {n : Nat} {ids : List Nat} {x : Allocation} {B : List Allocation} : DeadOut n ids (x :: B) ↔ (n ∉ ids → x.live = false) ∧ DeadOut (n + 1) ids B := by
  have h := DeadOut.append_iff (n := n) (ids := ids) (A := [x]) (B := B)
  simp only [List.singleton_append, List.length_singleton] at h
  rw [h]
  refine and_congr ⟨fun h => h 0 x rfl, fun h i a hi => ?_⟩ Iff.rfl
  match i, hi with
  | 0, hi => cases hi; exact h
  | i + 1, hi => simp at hi

theorem DeadOut.of_dead {n : Nat} {ids : List Nat} {J : List Allocation} (h : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : DeadOut n ids J :=
  fun _ a hi _ => (h a (List.mem_of_getElem? hi)).1

/-- **The memory of a fold whose accumulator owns `ids`**: the caller's allocations `P` (at the start `P0`, the accumulator's `ids0`), `m` locals of the
fold, and `J` behind them. -/
structure FoldMem (P0 : List Allocation) (ids0 : List Nat) (m : Nat) (P J : List Allocation) (ids : List Nat) : Prop where
  len : P.length = P0.length
  keep : ∀ i, i ∉ ids0 → P[i]? = P0[i]?
  sub : ∀ i ∈ ids, (i ∈ ids0 ∧ i < P0.length) ∨ P0.length + m ≤ i
  lt : ∀ i ∈ ids, i < P0.length + m + J.length
  deadP : ∀ i a, i ∈ ids0 → i ∉ ids → P[i]? = some a → a.live = false
  deadJ : DeadOut (P0.length + m) ids J

/-- The accumulator `a` in every memory that holds what `P` and `J` have at `ids`. -/
def OwnAt (Own : Owns) (P J : List Allocation) (m : Nat) (a : Bytes) (ids : List Nat) : Prop :=
  ∀ E : List Allocation, (∀ i ∈ ids, i < P.length → E[i]? = P[i]?) → (∀ i, i < J.length → P.length + m + i ∈ ids → E[P.length + m + i]? = J[i]?) → Own E a ids

theorem OwnAt.of {Own : Owns} {P J M : List Allocation} {m : Nat} {a : Bytes} {ids : List Nat} (h : Own M a ids)
    (hf : ∀ M N a ids, Own M a ids → (∀ i ∈ ids, N[i]? = M[i]?) → Own N a ids)
    (hr : ∀ i ∈ ids, i < P.length ∨ P.length + m ≤ i ∧ i < P.length + m + J.length)
    (h1 : ∀ i ∈ ids, i < P.length → M[i]? = P[i]?) (h2 : ∀ i, i < J.length → P.length + m + i ∈ ids → M[P.length + m + i]? = J[i]?) : OwnAt Own P J m a ids :=
  fun E g1 g2 => hf M E a ids h fun i hi => by
    rcases hr i hi with hl | ⟨hl, hl2⟩
    · rw [g1 i hi hl, h1 i hi hl]
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [g2 q (by omega) hi, h2 q (by omega) hi]

/-- The end of the fold: its locals and temporaries `R` are dead but for the accumulator's allocations. -/
theorem FoldMem.exit {P0 P J R : List Allocation} {ids0 ids : List Nat} {m r : Nat} {x : Allocation} (h : FoldMem P0 ids0 m P J ids) (hr : r < P0.length) (hr0 : r ∉ ids0)
    (hR : DeadOut P0.length ids R) : HeapStep P0 (P.set r x ++ R) r ids0 ids ∧ r ∉ ids := by
  refine ⟨⟨by rw [List.length_append, List.length_set, h.len]; omega, fun i hi h1 h2 => ?_, fun i hi => (h.sub i hi).imp And.left fun _ => by omega, fun i a hi hn ha => ?_⟩, fun hc => ?_⟩
  · rw [List.getElem?_append_left (by rw [List.length_set, h.len]; exact hi), List.getElem?_set_ne (Ne.symm h1), h.keep i h2]
  · by_cases hl : i < P0.length
    · rw [List.getElem?_append_left (by rw [List.length_set, h.len]; exact hl)] at ha
      rcases hi with hi | hi
      · rw [List.getElem?_set_ne (fun h => hr0 (by rw [h]; exact hi))] at ha; exact h.deadP i a hi hn ha
      · omega
    · rw [List.getElem?_append_right (by rw [List.length_set, h.len]; omega), List.length_set, h.len] at ha
      exact hR _ a ha (by rwa [show P0.length + (i - P0.length) = i by omega])
  · rcases h.sub r hc with ⟨h1, -⟩ | h1
    · exact hr0 h1
    · omega

/-- What a call that takes the accumulator and returns one in the temporary `r'` does to the fold's memory: the caller's allocations `P'`, the locals `Lc` as
before, `J'` in the place of `J`, the temporaries `T` as before but for the return place, and new allocations `J2`. -/
theorem FoldMem.step {P0 P Lc J T M : List Allocation} {ids0 ids ids' : List Nat} {r' : Nat} {x : Allocation} (h : FoldMem P0 ids0 Lc.length P J ids)
    (hr : r' < T.length) (hs : HeapStep (P ++ (Lc ++ (J ++ T))) M (P0.length + Lc.length + J.length + r') ids ids')
    (hx : M[P0.length + Lc.length + J.length + r']? = some x) (hlt : ∀ i ∈ ids', i < M.length) :
    ∃ P' J' J2, M = P' ++ (Lc ++ (J' ++ (T.set r' x ++ J2))) ∧ J'.length = J.length ∧ P'.length = P0.length ∧ (∀ i, i ∉ ids0 → P'[i]? = P0[i]?) ∧
      ∀ T2 T3, T2.length = T.length → (∀ a ∈ T2, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ T3, a.live = false ∧ a.kind = .Stack) →
        FoldMem P0 ids0 Lc.length P' (J' ++ (T2 ++ (J2 ++ T3))) ids' ∧
        ∀ (Own : Owns) (a : Bytes), (∀ M N a ids, Own M a ids → (∀ i ∈ ids, N[i]? = M[i]?) → Own N a ids) → Own M a ids' →
          OwnAt Own P' (J' ++ (T2 ++ (J2 ++ T3))) Lc.length a ids' := by
  have hPl := h.len
  have hEl : (P ++ (Lc ++ (J ++ T))).length = P0.length + Lc.length + J.length + T.length := by simp only [List.length_append]; omega
  have hle := hs.le
  rw [hEl] at hle
  have hkeep := hs.keep
  have hdead := hs.dead
  have hsub := hs.sub
  rw [hEl] at hkeep hdead hsub
  have hids : ∀ i ∈ ids, i < P0.length ∨ (P0.length + Lc.length ≤ i ∧ i < P0.length + Lc.length + J.length) := fun i hi => by
    have := h.lt i hi
    rcases h.sub i hi with ⟨-, h⟩ | h
    · exact .inl h
    · exact .inr ⟨h, this⟩
  have hids' : ∀ i ∈ ids', (i ∈ ids0 ∧ i < P0.length) ∨ (P0.length + Lc.length ≤ i ∧ i < P0.length + Lc.length + J.length) ∨ P0.length + Lc.length + J.length + T.length ≤ i := fun i hi => by
    rcases hsub i hi with hi | hi
    · have := h.lt i hi
      rcases h.sub i hi with h | h
      · exact .inl h
      · exact .inr (.inl ⟨h, this⟩)
    · exact .inr (.inr hi)
  have hPE : ∀ i, i < P0.length → (P ++ (Lc ++ (J ++ T)))[i]? = P[i]? := fun i hi => List.getElem?_append_left (by omega)
  have hLE : ∀ i, i < Lc.length → (P ++ (Lc ++ (J ++ T)))[P0.length + i]? = Lc[i]? := fun i hi => by
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]; congr 1; omega
  have hJE : ∀ i, i < J.length → (P ++ (Lc ++ (J ++ T)))[P0.length + Lc.length + i]? = J[i]? := fun i hi => by
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]; congr 1; omega
  have hTE : ∀ i, (P ++ (Lc ++ (J ++ T)))[P0.length + Lc.length + J.length + i]? = T[i]? := fun i => by
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]; congr 1; omega
  have hl1 : (M.take P0.length).length = P0.length := by rw [List.length_take]; omega
  have hl2 : ((M.drop (P0.length + Lc.length)).take J.length).length = J.length := by rw [List.length_take, List.length_drop]; omega
  have hJ1 : ∀ i, i < J.length → ((M.drop (P0.length + Lc.length)).take J.length)[i]? = M[P0.length + Lc.length + i]? := fun i hi => by
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  refine ⟨M.take P0.length, (M.drop (P0.length + Lc.length)).take J.length, M.drop (P0.length + Lc.length + J.length + T.length), ?_, hl2, hl1, ?_, ?_⟩
  · refine List.ext_getElem? fun i => ?_
    by_cases c1 : i < P0.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt c1]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c1)
    rw [List.getElem?_append_right (by omega), hl1, Nat.add_sub_cancel_left]
    by_cases c2 : i < Lc.length
    · rw [List.getElem?_append_left c2, hkeep _ (by omega) (by omega) (fun hc => by have := hids _ hc; omega), hLE i c2]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c2)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc]
    by_cases c3 : i < J.length
    · rw [List.getElem?_append_left (by omega), hJ1 i c3]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c3)
    rw [List.getElem?_append_right (by omega), hl2, Nat.add_sub_cancel_left, ← Nat.add_assoc]
    by_cases c4 : i < T.length
    · rw [List.getElem?_append_left (by rw [List.length_set]; exact c4)]
      by_cases c5 : i = r'
      · subst c5; rw [List.getElem?_set_self c4, hx]
      · rw [List.getElem?_set_ne (Ne.symm c5), hkeep _ (by omega) (by omega) (fun hc => by have := hids _ hc; omega), hTE i]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c4)
    rw [List.getElem?_append_right (by rw [List.length_set]; omega), List.length_set, Nat.add_sub_cancel_left, List.getElem?_drop, ← Nat.add_assoc]
  · intro i hi
    by_cases c1 : i < P0.length
    · rw [List.getElem?_take_of_lt c1, hkeep i (by omega) (by omega) (fun hc => by
        rcases h.sub i hc with ⟨h, -⟩ | h
        · exact hi h
        · omega), hPE i c1, h.keep i hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · intro T2 T3 hT2l hT2 hT3
    have hJl : ((M.drop (P0.length + Lc.length)).take J.length ++ (T2 ++ (M.drop (P0.length + Lc.length + J.length + T.length) ++ T3))).length =
        M.length - (P0.length + Lc.length) + T3.length := by
      simp only [List.length_append, hl2, List.length_drop]; omega
    refine ⟨⟨hl1, ?_, fun i hi => ?_, fun i hi => ?_, fun i a h1 h2 h3 => ?_, ?_⟩, fun Own a hf hO => OwnAt.of hO hf (fun i hi => ?_) (fun i hi h1 => ?_) (fun i hi h1 => ?_)⟩
    · intro i hi
      by_cases c1 : i < P0.length
      · rw [List.getElem?_take_of_lt c1, hkeep i (by omega) (by omega) (fun hc => by
          rcases h.sub i hc with ⟨h, -⟩ | h
          · exact hi h
          · omega), hPE i c1, h.keep i hi]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rcases hids' i hi with h1 | h1 | h1
      · exact .inl h1
      · exact .inr h1.1
      · exact .inr (by omega)
    · have := hlt i hi
      rw [hJl]; omega
    · have c1 : i < P0.length := by have := (List.getElem?_eq_some_iff.mp h3).1; omega
      rw [List.getElem?_take_of_lt c1] at h3
      by_cases c2 : i ∈ ids
      · exact hdead i a (.inl c2) h2 h3
      · rw [hkeep i (by omega) (by omega) c2, hPE i c1] at h3
        exact h.deadP i a h1 c2 h3
    · rw [DeadOut.append_iff, DeadOut.append_iff, DeadOut.append_iff, hl2, hT2l]
      refine ⟨fun i a h3 h2 => ?_, .of_dead hT2, fun i a h3 h2 => ?_, .of_dead hT3⟩
      · have c1 : i < J.length := by have := (List.getElem?_eq_some_iff.mp h3).1; omega
        rw [hJ1 i c1] at h3
        by_cases c2 : P0.length + Lc.length + i ∈ ids
        · exact hdead _ a (.inl c2) h2 h3
        · rw [hkeep _ (by omega) (by omega) c2, hJE i c1] at h3
          exact h.deadJ i a h3 c2
      · rw [List.getElem?_drop] at h3
        exact hdead _ a (.inr (by omega)) h2 h3
    · have := hlt i hi
      rw [hl1, hJl]
      rcases hids' i hi with h1 | h1 | h1
      · exact .inl h1.2
      · exact .inr ⟨by omega, by omega⟩
      · exact .inr ⟨by omega, by omega⟩
    · rw [List.getElem?_take_of_lt (by omega)]
    · rw [hl1] at h1 ⊢
      have := hlt _ h1
      have hh := hids' _ h1
      by_cases c1 : i < J.length
      · rw [List.getElem?_append_left (by omega), hJ1 i c1]
      obtain ⟨q, rfl⟩ : ∃ q, i = J.length + (T.length + q) := ⟨i - J.length - T.length, by omega⟩
      rw [List.getElem?_append_right (by omega), hl2, List.getElem?_append_right (by omega), hT2l, List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop]
      congr 1; omega

/-- **A call of the closure from inside the fold**: with the fold's memory `P ++ (Lc ++ (J ++ T))` (`FoldMem`; the environment is the local `q` of `Lc`, the
return place the first of the round's temporaries `T`) the call leaves the locals as they are and a memory that again is the fold's, whatever becomes of its
temporaries. `E` is the caller's memory as a variable, so that a call of any shape can use the lemma. -/
theorem FoldClosureH.inFold {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {es ea : Nat} {A X : VTy} {eb x : Bytes} {pre : List Allocation} {Own Own' : Owns}
    (h : FoldClosureH o prog gp fp vp n es ea A X eb x pre Own Own') (hOk : OwnsOk A Own') {P0 P Lc J : List Allocation} {ids0 ids : List Nat} {a : Bytes}
    (hm : FoldMem P0 ids0 Lc.length P J ids) (hO : OwnAt Own P J Lc.length a ids) (htk : P0.take pre.length = pre) (hpl : pre.length ≤ P0.length)
    (hids0 : ∀ i ∈ ids0, pre.length ≤ i) (q : Nat) {ae : Int} {ab : Nat} {kd : AllocationKind}
    (hLe : Lc[q]? = some ⟨eb.toArray, ae, ab, kd, true, ()⟩) (hal : ae % ea = 0) (hae : LocalAddr ae 1 eb.length) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn3 A.ty (mutRefTy es ea) A.ty X.ty ls bl st ∧ FnIn prog n f ∧
    ∀ (T E : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      E = P ++ (Lc ++ (J ++ T)) → E.length = k → r = P0.length + Lc.length + J.length → RetSlot E r raddr A.sz A.al → LocalAddr raddr A.al A.sz →
      LocalAddr x0 A.al A.sz → LocalAddr x1 8 8 → LocalAddr x2 A.al A.sz → LocalAddr x3 X.al X.sz →
      Reaches o (fun mc => ∃ (P' J' J2 : List Allocation) (a' : Bytes) (ids' : List Nat) (acc : List Access) (c : Nat),
          P'.length = P0.length ∧ J'.length = J.length ∧ (∀ i, i ∉ ids0 → P'[i]? = P0[i]?) ∧ a'.length = A.sz ∧
          (∀ T2 T3, T2.length = T.length → (∀ a ∈ T2, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ T3, a.live = false ∧ a.kind = .Stack) →
            FoldMem P0 ids0 Lc.length P' (J' ++ (T2 ++ (J2 ++ T3))) ids' ∧ OwnAt Own' P' (J' ++ (T2 ++ (J2 ++ T3))) Lc.length a' ids') ∧
          (∃ M, Own' M a' ids') ∧
          mc = soloMachine prog gp fp vp (P' ++ (Lc ++ (J' ++ (T.set 0 ⟨a'.toArray, raddr, A.al, .Stack, true, ()⟩ ++ J2)))) acc
            ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (E ++ [⟨Array.replicate A.sz .Uninit, x0, A.al, .Stack, true, ()⟩,
              ⟨(ptrBytes (P0.length + q) ae).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨a.toArray, x2, A.al, .Stack, true, ()⟩,
              ⟨x.toArray, x3, X.al, .Stack, true, ()⟩])
          acc (callFrame3 f st k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hp, f, ls, bl, st, hf, hin, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hin, ?_⟩
  intro T E k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hE hk hr hslot hra h0 h1 h2 h3
  subst hE
  have hPl := hm.len
  have hql : q < Lc.length := (List.getElem?_eq_some_iff.mp hLe).1
  have hidsR : ∀ i ∈ ids, pre.length ≤ i ∧ i < P0.length + Lc.length + J.length ∧ (i < P0.length ∨ P0.length + Lc.length ≤ i) := fun i hi => by
    have g := hm.lt i hi
    rcases hm.sub i hi with ⟨g1, g2⟩ | g1
    · exact ⟨hids0 i g1, g, .inl g2⟩
    · exact ⟨by omega, g, .inr g1⟩
  have hEl : (P ++ (Lc ++ (J ++ T))).length = P0.length + Lc.length + J.length + T.length := by simp only [List.length_append]; omega
  have hrT : 0 < T.length := by
    obtain ⟨-, -, hlt, -⟩ := hslot.elim
    omega
  have hPtk : P.take pre.length = pre := by
    conv => rhs; rw [← htk]
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < pre.length
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, hm.keep i fun hc => by have := hids0 i hc; omega]
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
  subst hr
  refine (H (P ++ (Lc ++ (J ++ T))) a ids k _ raddr x0 x1 x2 x3 acc cf callers nb ub c out (P0.length + q) ae ab kd hk
    (by rw [List.take_append_of_le_length (by omega)]; exact hPtk)
    (hO _ (fun i _ hi => List.getElem?_append_left hi) (fun i hi _ => by
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]; congr 1; omega))
    (fun i hi => ⟨(hidsR i hi).1, by have := hidsR i hi; omega⟩) (by omega) (fun hc => by have := hidsR _ hc; omega) hslot hra h0 h1 h2 h3 (by omega) (by omega)
    (fun hc => by have := hidsR _ hc; omega)
    (by rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), ← hLe]; congr 1; omega) hal hae).mono ?_ (fun _ _ h => h)
  rintro mc ⟨M, a', ids', acc', c', hs, hO', hal', hr', hx, rfl⟩
  have hlt : ∀ i ∈ ids', i < M.length := fun i hi => by
    obtain ⟨al, h, -⟩ := hOk.live M a' ids' hO' i hi
    exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨P', J', J2, rfl, hJl, hP'l, hkeep, hnext⟩ := hm.step (r' := 0) hrT hs hx hlt
  exact ⟨P', J', J2, a', ids', acc', c', hP'l, hJl, hkeep, hal', fun T2 T3 g1 g2 g3 => ⟨(hnext T2 T3 g1 g2 g3).1, (hnext T2 T3 g1 g2 g3).2 Own' a' hOk.frame hO'⟩,
    ⟨_, hO'⟩, rfl⟩

/-- The return of the fold: the last accumulator in the return place, its own frame `Lc'` dead. -/
theorem FoldMem.finish {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {P0 P J Lc' : List Allocation} {ids0 ids : List Nat} {m r : Nat} {raddr : Int} {A : VTy} {Own : Owns} {a : Bytes} {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {acc : List Access} {c : Nat} (hm : FoldMem P0 ids0 m P J ids) (hO : OwnAt Own P J m a ids)
    (hal : a.length = A.sz) (hLl : Lc'.length = m) (hLd : ∀ a ∈ Lc', a.live = false ∧ a.kind = .Stack) (hr : r < P0.length) (hr0 : r ∉ ids0) :
    CallExitOwn prog gp fp vp P0 r raddr A ids0 Own cf callers nb out
      (soloMachine prog gp fp vp (P.set r ⟨a.toArray, raddr, A.al, .Stack, true, ()⟩ ++ (Lc' ++ J)) acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c) := by
  have hPl := hm.len
  have hR : DeadOut P0.length ids (Lc' ++ J) := by
    rw [DeadOut.append_iff, hLl]; exact ⟨.of_dead hLd, hm.deadJ⟩
  obtain ⟨hs, hrn⟩ := hm.exit (x := ⟨a.toArray, raddr, A.al, .Stack, true, ()⟩) hr hr0 hR
  refine ⟨_, a, ids, acc, c, hs, hO _ (fun i hi hl => ?_) (fun i hi _ => ?_), hal, hrn, ?_, rfl⟩
  · rw [List.getElem?_append_left (by rw [List.length_set]; exact hl), List.getElem?_set_ne (fun h => hrn (by rw [h]; exact hi))]
  · rw [List.getElem?_append_right (by rw [List.length_set]; omega), List.length_set, List.getElem?_append_right (by omega)]; congr 1; omega
  · rw [List.getElem?_append_left (by rw [List.length_set]; omega), List.getElem?_set_self (by omega)]

/-- `FoldMem.finish` with the fold's dead locals in the pieces that symbolic execution leaves: literal lists around the dead `J0` and `J1`. -/
theorem FoldMem.finish_split {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {P0 P J : List Allocation} {ids0 ids : List Nat} {m r : Nat} {raddr : Int} {A : VTy} {Own : Owns} {a : Bytes} {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {acc : List Access} {c : Nat} (hm : FoldMem P0 ids0 m P J ids) (hO : OwnAt Own P J m a ids)
    (hal : a.length = A.sz) (L1 J0 L2 J1 L3 : List Allocation) (hLl : L1.length + (J0.length + (L2.length + (J1.length + L3.length))) = m)
    (h1 : ∀ a ∈ L1, a.live = false ∧ a.kind = .Stack) (h2 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack) (h3 : ∀ a ∈ L2, a.live = false ∧ a.kind = .Stack)
    (h4 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack) (h5 : ∀ a ∈ L3, a.live = false ∧ a.kind = .Stack) (hr : r < P0.length) (hr0 : r ∉ ids0) :
    CallExitOwn prog gp fp vp P0 r raddr A ids0 Own cf callers nb out
      (soloMachine prog gp fp vp (P.set r ⟨a.toArray, raddr, A.al, .Stack, true, ()⟩ ++ (L1 ++ (J0 ++ (L2 ++ (J1 ++ (L3 ++ J)))))) acc
        ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c) := by
  have h := hm.finish (Lc' := L1 ++ (J0 ++ (L2 ++ (J1 ++ L3)))) (prog := prog) (gp := gp) (fp := fp) (vp := vp) (raddr := raddr) (cf := cf) (callers := callers) (nb := nb)
    (out := out) (acc := acc) (c := c) hO hal (by simp only [List.length_append]; exact hLl)
    (fun a ha => by
      simp only [List.mem_append] at ha
      rcases ha with ha | ha | ha | ha | ha
      exacts [h1 a ha, h2 a ha, h3 a ha, h4 a ha, h5 a ha]) hr hr0
  simpa only [List.append_assoc] using h

/-- `Vec<T>` as an accumulator. -/
abbrev vecV : VTy := ⟨Entry.vecTy, 24, 8⟩

/-- `slice::Iter::fold`'s locals at the head of its loop, as `sliceFoldLocals`, with a `Vec` as accumulator: `a0` its first value, `ab` the present one. -/
def sliceFoldVecLocals (ib a0 ab eb : Bytes) (ea : Nat) (i n : Int) (J0 J1 : List Allocation)
    (x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int) : List Allocation :=
  ⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨ib.toArray, x1, 8, .Stack, true, ()⟩ :: ⟨a0.toArray, x2, 8, .Stack, true, ()⟩ ::
   ⟨eb.toArray, x3, ea, .Stack, true, ()⟩ :: ⟨#[], a14, 1, .Stack, true, ()⟩ :: ⟨#[], a26, 1, .Stack, true, ()⟩ :: ⟨#[], a42, 1, .Stack, true, ()⟩ ::
   ⟨#[.Init 0 none], a43, 1, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a44, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a45, 1, .Stack, true, ()⟩ ::
   (J0 ++ (⟨ab.toArray, a15, 8, .Stack, true, ()⟩ :: ⟨u64Bytes i, a16, 8, .Stack, true, ()⟩ :: ⟨u64Bytes n, a17, 8, .Stack, true, ()⟩ ::
    (J1 ++ [⟨#[], a25, 1, .Stack, true, ()⟩])))

theorem bytes_twentyfour {l : Bytes} (h : l.length = 24) :
    ∃ a b c d e f g i a' b' c' d' e' f' g' i' a1 b1 c1 d1 e1 f1 g1 i1,
      l = [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1] := by
  match l, h with
  | [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1], _ =>
    exact ⟨a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1, rfl⟩

theorem FoldMem.start {P0 : List Allocation} {ids0 : List Nat} {m : Nat} (h : ∀ i ∈ ids0, i < P0.length) : FoldMem P0 ids0 m P0 [] ids0 where
  len := rfl
  keep := fun _ _ => rfl
  sub := fun i hi => .inl ⟨hi, h i hi⟩
  lt := fun i hi => by have := h i hi; omega
  deadP := fun _ _ h1 h2 _ => absurd h1 h2
  deadJ := .nil _ _

theorem OwnAt.start {Own : Owns} {P0 : List Allocation} {ids0 : List Nat} {m : Nat} {a : Bytes} {A : VTy} (hOk : OwnsOk A Own) (hO : Own P0 a ids0)
    (h : ∀ i ∈ ids0, i < P0.length) : OwnAt Own P0 [] m a ids0 := fun E g1 _ => hOk.frame P0 E a ids0 hO fun i hi => g1 i hi (h i hi)

end MiniRust.Library
