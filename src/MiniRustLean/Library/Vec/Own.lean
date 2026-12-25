import MiniRustLean.Proof.ClosureHeap
import MiniRustLean.Proof.EntryVec
import MiniRustLean.Proof.EntryLayout
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Library.Vec.ToVecZero
import MiniRustLean.Proof.TypedTuple

/-!
# A `Vec` that owns its buffer, as an accumulator

`vecOwn` is an instance of `Owns` for elements of any size; `vecOwnB` for `i64`, with a bound on the capacity.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The header of a `Vec` is a value of its type in every memory: it holds a raw pointer. -/
theorem vecHdr_typed {p : ThinPointer BasicProvenance} {pb : Bytes} {cap n : Int} (hp : encode_ptr p = .ok pb) (hpl : pb.length = 8)
    (hc0 : 0 ≤ cap) (hc1 : cap < U64_MOD) (hn0 : 0 ≤ n) (hn1 : n < U64_MOD) :
    TypedBytes Entry.vecTy (Entry.vecVal p cap n) (vecHdr cap pb n) where
  decode := (Entry.roundTrips_vecTy _ _ (Entry.encode_vecVal hp hpl hc0 hc1 hn0 hn1)).2.1
  encode := Entry.encode_vecVal hp hpl hc0 hc1 hn0 hn1
  check := (Entry.roundTrips_vecTy _ _ (Entry.encode_vecVal hp hpl hc0 hc1 hn0 hn1)).2.2
  abi := by simp [Entry.vecTy, check_abi_compatibility]
  retag := by
    intros
    first
      | (simp only [Entry.vecTy, Entry.vecVal, ThinPointer.widen] at ⊢; minirust_exec; done)
      | (simp [Entry.vecTy, Entry.vecVal, Machine.retag_val, Machine.retagPtr]; done)
      | (simp [Entry.vecTy, Entry.vecVal, Machine.retag_val]; rfl)

/-- **A `Vec` of `n` elements of `sz` bytes, `d` their bytes, that owns its buffer** (`Owns`): of any capacity that holds them, without an allocation if that is 0. -/
def vecOwn (sz al n : Nat) (d : Bytes) : Owns := fun M a ids => ∃ (q : Option (Nat × Int)) (cap : Nat) (D : Bytes),
  a = vecHdr cap (vecPtr al q) n ∧ VecBuf sz al M cap q D ∧ n ≤ cap ∧ D.take (sz * n) = d ∧ ids = (q.map Prod.fst).toList

theorem vecOwn.typed {sz al n : Nat} {d : Bytes} (hsz : 0 < sz) (hal : ElemAlign al) {M : List Allocation} {a : Bytes} {ids : List Nat} (h : vecOwn sz al n d M a ids) :
    ∃ v, ∀ L, TypedAt L Entry.vecTy v a := by
  obtain ⟨q, cap, D, rfl, hB, hn, -, -⟩ := h
  have hle := hB.le
  have h1 : cap ≤ sz * cap := Nat.le_mul_of_pos_left _ hsz
  rcases q with _ | ⟨k, a⟩
  · have ep := hal.le
    exact ⟨_, fun L => (vecHdr_typed (Entry.encode_ptr_none (a := al) (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)).at L⟩
  · obtain ⟨-, -, -, ⟨h2, h3, h4⟩, -⟩ := hB
    exact ⟨_, fun L => (vecHdr_typed (Entry.encode_ptr_bytes (k := k) (a := a) (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)).at L⟩

/-- `vecOwn` is an accumulator (`OwnsOk`). -/
theorem vecOwn_ok {sz al n : Nat} {d : Bytes} (hsz : 0 < sz) (hal : ElemAlign al) : OwnsOk ⟨Entry.vecTy, 24, 8⟩ (vecOwn sz al n d) where
  typed := fun M a ids h => let ⟨v, hv⟩ := vecOwn.typed hsz hal h; ⟨v, hv M⟩
  size := by rintro M a ids ⟨q, cap, D, rfl, -⟩; rw [vecHdr_length, vecPtr_length]
  live := by
    rintro M a ids ⟨q, cap, D, -, hB, -, -, rfl⟩ i hi
    rcases q with _ | ⟨k, a⟩
    · simp at hi
    · obtain rfl : i = k := by simpa using hi
      exact ⟨_, hB.2.2.1, rfl, rfl⟩
  frame := by
    rintro M N a ids ⟨q, cap, D, rfl, hB, hn, hd, rfl⟩ hf
    refine ⟨q, cap, D, rfl, hB.frame fun k a hq => hf k ?_, hn, hd, rfl⟩
    subst hq; simp

/-- `Vec::new()` owns nothing. -/
theorem vecOwn_new {sz al : Nat} {M : List Allocation} : vecOwn sz al 0 [] M (vecHdr 0 (vecPtr al none) 0) [] :=
  ⟨none, 0, [], rfl, ⟨rfl, rfl⟩, Nat.le_refl _, by simp, rfl⟩

/-- **A `Vec<i64>` that holds `l` and owns its buffer** (`Owns`), with a capacity that pushing one at a time leaves: at most twice the length and 4. -/
def vecOwnB (l : List Int) : Owns := fun M a ids => ∃ (q : Option (Nat × Int)) (cap : Nat) (D : Bytes),
  a = vecHdr cap (vecPtr 8 q) l.length ∧ VecBuf 8 8 M cap q D ∧ l.length ≤ cap ∧ D.take (8 * l.length) = l.flatMap i64Bytes ∧ cap ≤ 2 * l.length + 4 ∧
    ids = (q.map Prod.fst).toList

theorem vecOwnB.own {l : List Int} {M : List Allocation} {a : Bytes} {ids : List Nat} : vecOwnB l M a ids → vecOwn 8 8 l.length (l.flatMap i64Bytes) M a ids
  | ⟨q, cap, D, h1, h2, h3, h4, _, h6⟩ => ⟨q, cap, D, h1, h2, h3, h4, h6⟩

/-- `vecOwnB` is an accumulator (`OwnsOk`). -/
theorem vecOwnB_ok {l : List Int} : OwnsOk ⟨Entry.vecTy, 24, 8⟩ (vecOwnB l) where
  typed := fun M a ids h => (vecOwn_ok (by omega) (by simp [ElemAlign])).typed M a ids h.own
  size := fun M a ids h => (vecOwn_ok (sz := 8) (al := 8) (by omega) (by simp [ElemAlign])).size M a ids h.own
  live := fun M a ids h => (vecOwn_ok (sz := 8) (al := 8) (by omega) (by simp [ElemAlign])).live M a ids h.own
  frame := by
    rintro M N a ids ⟨q, cap, D, rfl, hB, hn, hd, hc, rfl⟩ hf
    refine ⟨q, cap, D, rfl, hB.frame fun k a hq => hf k ?_, hn, hd, hc, rfl⟩
    subst hq; simp

/-- `Vec::new()` holds nothing. -/
theorem vecOwnB_new {M : List Allocation} : vecOwnB [] M (vecHdr 0 (vecPtr 8 none) 0) [] :=
  ⟨none, 0, [], rfl, ⟨rfl, rfl⟩, Nat.le_refl _, by simp, by simp, rfl⟩

/-- A call that writes its return place, changes allocations it took over, and leaves dead locals. -/
theorem HeapStep.of_dead {E A R : List Allocation} {r : Nat} {ids : List Nat} (hl : A.length = E.length) (hA : ∀ i, i ≠ r → i ∉ ids → A[i]? = E[i]?)
    (hlt : ∀ i ∈ ids, i < E.length) (hR : ∀ a ∈ R, a.live = false ∧ a.kind = .Stack) : HeapStep E (A ++ R) r ids ids where
  le := by simp [hl]
  keep := fun i hi h1 h2 => by rw [List.getElem?_append_left (by omega), hA i h1 h2]
  sub := fun i hi => .inl hi
  dead := fun i a hi hn ha => by
    rcases hi with hi | hi
    · exact absurd hi hn
    · rw [List.getElem?_append_right (by omega)] at ha
      exact (hR a (List.mem_of_getElem? ha)).1

/-- A call that writes its return place, frees all that it took over, and leaves one new allocation `kn` on the heap. -/
theorem HeapStep.of_new {E A R : List Allocation} {r kn : Nat} {ids : List Nat} (hl : A.length = E.length) (hA : ∀ i, i ≠ r → i ∉ ids → A[i]? = E[i]?)
    (hf : ∀ i ∈ ids, ∀ a, A[i]? = some a → a.live = false) (hlt : ∀ i ∈ ids, i < E.length) (hkn : E.length ≤ kn) (hR : CallJunk E.length [kn] R) :
    HeapStep E (A ++ R) r ids [kn] where
  le := by simp [hl]
  keep := fun i hi h1 h2 => by rw [List.getElem?_append_left (by omega), hA i h1 h2]
  sub := fun i hi => .inr (by obtain rfl := List.mem_singleton.mp hi; exact hkn)
  dead := fun i a hi hn ha => by
    by_cases hiE : i < E.length
    · rw [List.getElem?_append_left (by omega)] at ha
      rcases hi with hi | hi
      · exact hf i hi a ha
      · omega
    · rw [List.getElem?_append_right (by omega)] at ha
      rcases hR _ _ ha with h | ⟨-, h⟩
      · exact h.1
      · rw [hl, Nat.add_sub_cancel' (by omega)] at h
        exact absurd h hn

end MiniRust.Library
