import MiniRustEntry.Values.Layout
import MiniRustEntry.Values.Owned
import MiniRustStd.Vec.ScalarFns
import MiniRustTools.Closures.RefClone
import MiniRustTools.Types.TypedAt

/-!
# SB-0023: the binomial tree and its layout

`Tr` is `struct Tree { rank: usize, root: i64, children: Vec<Tree> }`; `trR` lays it out in 40 bytes: the `Vec` at offset 0, the rank
at 24, the root at 32. It is a `Rep` of `MiniRustEntry/Layout/Basic.lean`, so a forest is `Rep.vec 40 8 trR`.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR)
set_option maxRecDepth 100000

/-- A `u64` encodes only in range. -/
theorem encodeInt_u64_inv {x : Int} {bs : Bytes} (h : encodeInt (P := BasicProvenance) ⟨.Unsigned, 8⟩ x = .ok bs) : 0 ≤ x ∧ x < 18446744073709551616 := by
  have key : Int.inBounds x Signedness.Unsigned 8 = true → 0 ≤ x ∧ x < 18446744073709551616 := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    have := of_decide_eq_true h1; have := of_decide_eq_true h2
    omega
  cases hb : Int.inBounds x Signedness.Unsigned 8
  · simp [encodeInt, Endianness.encode, hb, unwrapOr, specPanic] at h
  · exact key hb

/-- `struct Tree { rank: usize, root: i64, children: Vec<Tree> }`. -/
inductive Tr where
  | node (rank : Nat) (root : Int) (kids : List Tr)

/-- `Vec<Tree>`, as `minimize` writes the type. -/
abbrev vecTy : Ty :=
  .Tuple [(0, .Tuple [(0, .Tuple [(8, .Tuple [(0, .Tuple [(0, .Ptr (.Raw .None))] ⟨8, 8, none⟩ none), (8, .Tuple [] ⟨0, 1, none⟩ none)] ⟨8, 8, none⟩ none),
      (0, .Tuple [(0, .Int ⟨.Unsigned, 8⟩)] ⟨8, 8, none⟩ none), (16, .Tuple [] ⟨0, 1, none⟩ none)] ⟨16, 8, none⟩ none),
    (16, .Tuple [] ⟨0, 1, none⟩ none)] ⟨16, 8, none⟩ none), (16, .Int ⟨.Unsigned, 8⟩)] ⟨24, 8, none⟩ none
abbrev u64Ty : Ty := .Int ⟨.Unsigned, 8⟩
abbrev i64Ty : Ty := .Int ⟨.Signed, 8⟩
/-- `Tree`. -/
abbrev treeTy : Ty := .Tuple [(24, u64Ty), (32, i64Ty), (0, vecTy)] ⟨40, 8, none⟩ none

abbrev uR (i : Int) : RepV := fun A => Rep.int ⟨.Unsigned, 8⟩ A i
abbrev iR (i : Int) : RepV := fun A => Rep.int ⟨.Signed, 8⟩ A i

mutual
/-- **The layout of a tree.** -/
def trV : Tr → RepV
  | .node r x ts => StructV 40 [⟨24, u64Ty, uR r⟩, ⟨32, i64Ty, iR x⟩, ⟨0, vecTy, fun A => Rep.vec 40 8 evalR A (trVs ts)⟩]
def trVs : List Tr → List RepV
  | [] => []
  | t :: ts => trV t :: trVs ts
end

/-- The layout of a tree, as a `Rep`. -/
def trR : Rep Tr := fun A t => trV t A

theorem trVs_eq : ∀ ts : List Tr, trVs ts = ts.map fun t A => trR A t
  | [] => rfl
  | t :: ts => by rw [trVs, trVs_eq ts]; rfl

/-- A forest, `Vec<Tree>`. -/
abbrev forestR : Rep (List Tr) := Rep.vec 40 8 trR

theorem trR_eq (r : Nat) (x : Int) (ts : List Tr) : (fun A => trR A (.node r x ts)) =
    StructV 40 [⟨24, u64Ty, uR r⟩, ⟨32, i64Ty, iR x⟩, ⟨0, vecTy, fun A => forestR A ts⟩] := by
  show trV _ = _
  rw [trV, trVs_eq, Entry.evalR_vec]

mutual
theorem trV_good : ∀ t, GoodV (trV t)
  | .node r x ts => by
    rw [trV]
    refine .struct ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.of_good (Rep.pure_good _) _, .of_good (Rep.pure_good _) _, .vec (trVs_good ts)⟩
theorem trVs_good : ∀ ts, ∀ r ∈ trVs ts, GoodV r
  | [] => by simp [trVs]
  | t :: ts => by
    simp only [trVs, List.mem_cons, forall_eq_or_imp]
    exact ⟨trV_good t, trVs_good ts⟩
end

theorem trR_good : trR.Good :=
  ⟨fun A A' t ids bs => (trV_good t).local_ A A' ids bs, fun A t ids bs => (trV_good t).bound A ids bs⟩

theorem forestR_good : forestR.Good := Rep.vec_good trR_good

theorem vecHdr_length (cap n : Int) {p : Bytes} (h : p.length = 8) : (vecHdr cap p n).length = 24 := by
  simp [vecHdr, u64Bytes, h]

theorem forestR_length {A : List Allocation} {ts : List Tr} {ids : List Nat} {bs : Bytes} (h : forestR A ts ids bs) : bs.length = 24 := by
  rcases h with ⟨-, -, rfl⟩ | ⟨cap, kb, ab, d, ids', -, -, -, -, rfl, -⟩
  · exact vecHdr_length _ _ (by simp [u64Bytes])
  · exact vecHdr_length _ _ (by simp [ptrBytes])

/-- **The bytes of a tree**: the `Vec` of its children, its rank, its root. -/
theorem trR_node {A : List Allocation} {r : Nat} {x : Int} {ts : List Tr} {ids : List Nat} {bs : Bytes} :
    trR A (.node r x ts) ids bs ↔ ∃ vb : Bytes, bs = vb ++ ((u64Bytes r).toList ++ i64Bytes x) ∧ vb.length = 24 ∧ forestR A ts ids vb ∧
      (r : Int) < 18446744073709551616 ∧ I64 x := by
  have e1 : (u64Bytes r).toList.length = 8 := by simp [u64Bytes]
  have e2 : (i64Bytes x).length = 8 := i64Bytes_length x
  rw [show trR A (.node r x ts) = StructV 40 _ A from congrFun (trR_eq r x ts) A]
  constructor
  · rintro ⟨hl, i₁, i₂, rfl, ⟨rfl, hu⟩, i₃, i₄, rfl, ⟨rfl, hi⟩, i₅, i₆, rfl, hv, rfl⟩
    replace hu : encodeInt ⟨.Unsigned, 8⟩ (r : Int) = .ok ((bs.drop 24).take 8) := hu
    replace hi : encodeInt ⟨.Signed, 8⟩ x = .ok ((bs.drop 32).take 8) := hi
    replace hv : forestR A ts i₅ ((bs.drop 0).take 24) := hv
    have hr := (encodeInt_u64_inv hu).2
    have hx := encodeInt_i64_inv hi
    rw [Entry.encodeInt_u64 (by omega) hr] at hu
    rw [encodeInt_i64 hx] at hi
    injection hu with hu
    injection hi with hi
    refine ⟨bs.take 24, ?_, by rw [List.length_take]; omega, by simpa using hv, hr, hx⟩
    have e1 : bs.drop 32 = (bs.drop 24).drop 8 := by rw [List.drop_drop]
    have e2 : ((bs.drop 24).drop 8).take 8 = (bs.drop 24).drop 8 := List.take_of_length_le (by simp only [List.length_drop]; omega)
    rw [hu, hi, e1, e2, List.take_append_drop, List.take_append_drop]
  · rintro ⟨vb, rfl, hvl, hv, hr, hx⟩
    refine ⟨by simp only [List.length_append]; omega, [], ids, rfl, ⟨rfl, ?_⟩, [], ids, rfl, ⟨rfl, ?_⟩, ids, [], by simp, ?_, rfl⟩
    · show encodeInt ⟨.Unsigned, 8⟩ (r : Int) = .ok (((vb ++ ((u64Bytes r).toList ++ i64Bytes x)).drop 24).take 8)
      rw [List.drop_left' hvl, List.take_left' e1]; exact Entry.encodeInt_u64 (by omega) hr
    · show encodeInt ⟨.Signed, 8⟩ x = .ok (((vb ++ ((u64Bytes r).toList ++ i64Bytes x)).drop 32).take 8)
      rw [← List.append_assoc, List.drop_left' (by simp only [List.length_append]; omega), List.take_of_length_le (by omega)]; exact encodeInt_i64 hx
    · show forestR A ts ids (((vb ++ ((u64Bytes r).toList ++ i64Bytes x)).drop 0).take 24)
      rw [List.drop_zero, List.take_left' hvl]; exact hv

theorem trR_length {A : List Allocation} {t : Tr} {ids : List Nat} {bs : Bytes} (h : trR A t ids bs) : bs.length = 40 := by
  obtain ⟨r, x, ts⟩ := t
  obtain ⟨vb, rfl, h1, -⟩ := trR_node.mp h
  simp [h1, u64Bytes, i64Bytes_length]

/-! ## The bytes as values of their types -/

/-- A value valid in every memory has no safe pointers. -/
theorem typedBytes_of_at {ty : Ty} {v : Val BasicMemory} {bs : Bytes} (h : TypedAt [] ty v bs) : TypedBytes ty v bs where
  decode := h.decode
  encode := h.encode
  check m := by
    obtain ⟨prog, ⟨⟨al⟩, acc⟩, ipc, ths, a, sy, lk, gp, fp, vp, so, se, c⟩ := m
    have := h.check al.arr.toList prog acc ipc ths a sy lk gp fp vp so se c
    rw [List.nil_append, Array.toArray_toList, ← AllocList.eq_ofArray] at this
    exact this
  abi := h.abi
  retag := h.retag

/-- The value of a `Vec<Tree>`'s header. -/
def vecVal (cap : Int) (q : Option (Nat × Int)) (n : Int) : Val BasicMemory :=
  .Tuple [.Tuple [.Tuple [.Tuple [.Tuple [match q with | none => .Ptr ⟨⟨8, none⟩, none⟩ | some (k, a) => .Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩], .Tuple []],
    .Tuple [.Int cap], .Tuple []], .Tuple []], .Int n]

theorem vecHdr_typed {cap n : Int} {q : Option (Nat × Int)} (c0 : 0 ≤ cap) (c1 : cap < 18446744073709551616) (n0 : 0 ≤ n) (n1 : n < 18446744073709551616)
    (a0 : 0 < vecAddr 8 q) (a1 : vecAddr 8 q < 18446744073709551616) : TypedBytes vecTy (vecVal cap q n) (vecHdr cap (vecPtr 8 q) n) := by
  unfold vecVal vecHdr
  rcases q with _ | ⟨k, a⟩
  all_goals simp only [vecAddr] at a0 a1
  all_goals simp only [vecPtr]
  all_goals minirust_typed_bytes

/-- A forest's header: its capacity, its buffer. -/
theorem forestR_hdr {A : List Allocation} {ts : List Tr} {ids : List Nat} {bs : Bytes} (h : forestR A ts ids bs) :
    ∃ (cap : Nat) (q : Option (Nat × Int)), bs = vecHdr cap (vecPtr 8 q) ts.length ∧ (cap : Int) ≤ 9223372036854775807 ∧ ts.length ≤ cap ∧
      0 < vecAddr 8 q ∧ vecAddr 8 q < 18446744073709551616 := by
  rcases h with ⟨rfl, -, rfl⟩ | ⟨cap, kb, ab, d, ids', h1, h2, h3, -, rfl, -, -, h4, h5, -⟩
  · exact ⟨0, none, rfl, by omega, by simp, by simp [vecAddr], by simp [vecAddr]⟩
  · exact ⟨cap, some (kb, ab), rfl, by omega, h2, h4, by simp only [vecAddr]; omega⟩

theorem forestR_typed {A : List Allocation} {ts : List Tr} {ids : List Nat} {bs : Bytes} (h : forestR A ts ids bs) : ∃ v, TypedBytes vecTy v bs := by
  obtain ⟨cap, q, rfl, h1, h2, h3, h4⟩ := forestR_hdr h
  exact ⟨_, vecHdr_typed (by omega) (by omega) (by omega) (by omega) h3 h4⟩

/-- **A tree's bytes are a value of the type `Tree`.** -/
theorem trR_typed (A : List Allocation) (t : Tr) (ids : List Nat) (bs : Bytes) (h : trR A t ids bs) (_ : bs.length = 40) :
    ∃ v, TypedBytes treeTy v bs := by
  obtain ⟨r, x, ts⟩ := t
  obtain ⟨vb, rfl, hvl, hv, hr, hx⟩ := trR_node.mp h
  obtain ⟨v, tv⟩ := forestR_typed hv
  have e1 : (u64Bytes r).toList.length = 8 := by simp [u64Bytes]
  have e2 : (i64Bytes x).length = 8 := i64Bytes_length x
  have tu := TypedAt.int [] (it := ⟨.Unsigned, 8⟩) (Entry.encodeInt_u64 (x := r) (by omega) hr) (by decide)
  have ti := TypedAt.int [] (it := ⟨.Signed, 8⟩) (encodeInt_i64 hx) (by decide)
  have hl : (vb ++ ((u64Bytes r).toList ++ i64Bytes x)).length = 40 := by simp only [List.length_append]; omega
  refine ⟨_, typedBytes_of_at (TypedAt.tuple (vs := [.Int r, .Int x, v]) hl ?_ ?_)⟩
  · refine FieldsAt.cons tu (n := 8) rfl (by omega) ?_ (FieldsAt.cons ti (n := 8) rfl (by omega) ?_ (FieldsAt.cons (tv.at []) (n := 24) rfl (by omega) ?_ trivial))
    · rw [List.drop_left' hvl, List.take_left' e1]
    · rw [← List.append_assoc, List.drop_left' (by simp only [List.length_append]; omega), List.take_of_length_le (by omega)]
    · rw [List.drop_zero, List.take_left' hvl]
  · intro i hi hf
    rw [hl] at hi
    exfalso
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false,
      show u64Ty.sizeN = 8 from rfl, show i64Ty.sizeN = 8 from rfl, show vecTy.sizeN = 24 from rfl] at hf
    omega

end MiniRust.VGTest.SB0023
