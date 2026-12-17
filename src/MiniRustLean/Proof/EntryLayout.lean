import MiniRustLean.Proof.EntryVec
import MiniRustLean.Proof.Layout

/-!
# Entry summaries over the Library's layouts

The bridge from the Library's layout predicates (`Proof/Layout.lean`, what its summaries state
about bytes) to what the entry lemmas' postconditions state about values: `encodeInt_u64`,
`encode_ptr_bytes`, `encode_ptr_none` (the spec's encodings in the forms symbolic execution
produces), `encode_vecVal` (a `Vec`'s value encodes to `vecHdr`), `seq_int_encode` (`Rep.seq` of
integers is the array's encoding) and `vec_rep_value` (a `Vec` of integers in `Rep.vec` as a
result value: `vecVal` and its buffer's `IntsPrefix`).
-/

namespace MiniRust
namespace Entry
/-- The spec's encoding of a `u64` (`usize`) in range is `u64Bytes`. -/
theorem encodeInt_u64 {x : Int} (h0 : 0 ≤ x) (h1 : x < 18446744073709551616) :
    encodeInt (P := BasicProvenance) ⟨.Unsigned, 8⟩ x = .ok (u64Bytes x).toList := by
  have hb : Int.inBounds x Signedness.Unsigned 8 = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  simp only [encodeInt, Endianness.encode, T, x86_64, hb, Bool.not_true, Bool.false_eq_true,
    ite_false, unwrapOr, Size.bits, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    Nat.shiftRight_eq_div_pow]
  simp only [u64Bytes, List.map_cons, List.map_nil, UInt8.ofNat_mod256]
  simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one, pure_bind]
  have hm : (x % 2 ^ 64).toNat = x.toNat := by rw [Int.emod_eq_of_lt h0 (by omega)]
  simp only [hm]
  rfl

/-- The encoding of a thin pointer to allocation `k` at address `a` in range is `ptrBytes k a`. -/
theorem encode_ptr_bytes {k : Nat} {a : Int} (h0 : 0 ≤ a) (h1 : a < 18446744073709551616) :
    encode_ptr (P := BasicProvenance) ⟨a, some (⟨k⟩, ())⟩ = .ok (ptrBytes k a) := by
  have hb : Int.inBounds a Signedness.Unsigned T.PTR_SIZE = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  simp only [encode_ptr, Endianness.encode, hb, Bool.not_true, Bool.false_eq_true,
    ite_false, unwrapOr, T, x86_64, Size.bits, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    Nat.shiftRight_eq_div_pow]
  simp only [ptrBytes, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, UInt8.ofNat_mod256,
    Option.map_some]
  simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one, pure_bind]
  have hm : (a % 2 ^ 64).toNat = a.toNat := by rw [Int.emod_eq_of_lt h0 (by omega)]
  have hb' : Int.inBounds a Signedness.Unsigned 8 = true := hb
  simp only [hm, hb', Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- A thin pointer without provenance encodes as `u64Bytes` of its address. -/
theorem encode_ptr_none {a : Int} (h0 : 0 ≤ a) (h1 : a < 18446744073709551616) :
    encode_ptr (P := BasicProvenance) ⟨a, none⟩ = .ok (u64Bytes a).toList := by
  have hb : Int.inBounds a Signedness.Unsigned 8 = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  simp only [encode_ptr, Endianness.encode, unwrapOr, T, x86_64, Size.bits, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    Nat.shiftRight_eq_div_pow]
  simp only [u64Bytes, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, UInt8.ofNat_mod256,
    Option.map_none]
  simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one, pure_bind]
  have hm : (a % 2 ^ 64).toNat = a.toNat := by rw [Int.emod_eq_of_lt h0 (by omega)]
  simp only [hm, hb, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- **The encoding of a `Vec` value** is the header `vecHdr` (capacity, pointer bytes `pb`,
length) the Library's layouts (`Rep.vec`) state. -/
theorem encode_vecVal {p : ThinPointer BasicProvenance} {pb : List (AbstractByte BasicProvenance)}
    (hp : encode_ptr p = .ok pb) (hpl : pb.length = 8) {cap n : Int}
    (hc0 : 0 ≤ cap) (hc1 : cap < 18446744073709551616) (hn0 : 0 ≤ n) (hn1 : n < 18446744073709551616) :
    vecTy.encode (vecVal p cap n) = .ok (vecHdr cap pb n) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7, pb = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    match pb, hpl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  have eb : ∀ {α β ε : Type} (a : α) (f : α → Except ε β), (Except.ok a >>= f) = f a := fun _ _ => rfl
  simp [eb, vecTy, vecVal, Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, ThinPointer.widen, hp,
    encodeInt_u64 hc0 hc1, encodeInt_u64 hn0 hn1, writeSubsliceAtIndex, vecHdr, u64Bytes,
    TupleHeadLayout.head_size_and_align, Size.alignTo]
  rfl

/-- The element encoder of `[Int it]`'s chunks, from `Rep.seq` of integers. -/
theorem seq_int_chunks (it : IntType) (a : List Allocation) :
    ∀ (xs : List Int) (ids : List Nat) (bs : List (AbstractByte BasicProvenance)),
    Rep.seq it.size (Rep.int it) a xs ids bs → ids = [] ∧ ∃ chunks,
      (xs.map Value.Int).mapM (fun value => do
        let bytes ← (Ty.Int it).encode value
        if (bytes.length != it.size) = true then do
            specPanic "encode of Type::Array: wrong element size"
            pure bytes
          else pure bytes) = .ok chunks ∧ chunks.flatten = bs
  | [], ids, bs, h => by
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, [], rfl, rfl⟩
  | x :: xs, ids, bs, h => by
    obtain ⟨-, i₁, i₂, rfl, ⟨rfl, hx⟩, hr⟩ := h
    obtain ⟨rfl, cs, hcs, hfl⟩ := seq_int_chunks it a xs i₂ _ hr
    have hl := encodeInt_length hx
    refine ⟨rfl, _ :: cs, ?_, by rw [List.flatten_cons, hfl, List.take_append_drop]⟩
    simp only [List.map_cons, List.mapM_cons, hcs]
    simp only [Ty.encode, hx, hl, bne_self_eq_false, Bool.false_eq_true, ite_false, bind, Except.bind, pure,
      Except.pure]

/-- **`Rep.seq` of integers is the spec's encoding of the array.** -/
theorem seq_int_encode {it : IntType} {a : List Allocation} {xs : List Int} {ids : List Nat}
    {bs : List (AbstractByte BasicProvenance)} (h : Rep.seq it.size (Rep.int it) a xs ids bs) :
    ids = [] ∧ (Ty.Array (.Int it) xs.length).encode (.Tuple (xs.map .Int)) = .ok bs := by
  obtain ⟨rfl, cs, hcs, rfl⟩ := seq_int_chunks it a xs ids bs h
  have hes : (Ty.Int it).expectSize "WF ensures array element is sized" = Except.ok it.size := by
    simp [Ty.expectSize, Ty.layout, LayoutStrategy.size?, unwrapOr]; rfl
  refine ⟨rfl, ?_⟩
  simp only [Ty.encode, List.length_map, bne_self_eq_false, Bool.false_eq_true, ite_false, hes]
  simp only [bind, Except.bind, pure, Except.pure] at hcs ⊢
  rw [hcs]

/-- **A `Vec` of integers in the Library's layout (`Rep.vec`) as a result**: its value
`vecVal p cap len` encodes to the bytes, and it is either empty and never allocated, or its
buffer is allocation `kb` (its whole footprint), which starts with the integers. -/
theorem vec_rep_value {it : IntType} {A : List Allocation} {ys : List Int} {ids : List Nat}
    {bs : List (AbstractByte BasicProvenance)} (hsz : 0 < it.size) (hal : it.align T = 8)
    (h : Rep.vec it.size 8 (Rep.int it) A ys ids bs) :
    ∃ (p : ThinPointer BasicProvenance) (cap : Int), vecTy.encode (vecVal p cap ys.length) = .ok bs ∧
      ((ys = [] ∧ ids = []) ∨ ∃ kb a, ids = [kb] ∧ p = ⟨a.addr, some (⟨kb⟩, ())⟩ ∧ A[kb]? = some a ∧
        IntsPrefix it ys a) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨cap, kb, ab, d, ids', hc0, hlc, hcb, rfl, rfl, hk, hab, hab0, habd, hdl, hr⟩
  · refine ⟨⟨8, none⟩, 0, ?_, .inl ⟨rfl, rfl⟩⟩
    exact encode_vecVal (encode_ptr_none (by decide) (by decide)) rfl (by decide) (by decide) (by decide)
      (by decide)
  · obtain ⟨rfl, he⟩ := seq_int_encode hr
    have hcap : (cap : Int) < 18446744073709551616 := by
      have := Nat.mul_le_mul_right cap (show 1 ≤ it.size from hsz)
      omega
    refine ⟨⟨ab, some (⟨kb⟩, ())⟩, cap, encode_vecVal (encode_ptr_bytes (by omega) (by omega)) rfl
      (by omega) hcap (by omega) (by omega), .inr ⟨kb, _, rfl, rfl, hk, rfl, ?_, _, d.drop (it.size * ys.length), he, ?_⟩⟩
    · simp [Align.isAligned, hal]; omega
    · simp only [List.take_append_drop]

end Entry
end MiniRust
