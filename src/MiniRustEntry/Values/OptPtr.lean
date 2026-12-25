import MiniRustEntry.Values.Layout

/-!
# The encoding of an optional safe pointer

`optPtrTy p` is the MiniRust type of an `Option` of a thin safe pointer (`Box`, `&`, `&mut`), as `minimize` writes it: `None` is the null
pointer; `optBoxTy` is `Option<Box<T>>`'s, `optBoxVal` its value.

* `optPtr_encode_none/_some`, `optPtr_decode_none/_some`: its encodings in the byte forms of `MiniRustCore/Values/Pointer.lean`, both ways.
* `check_optPtr_none/_some`: when it is valid. A `Some` points to a live allocation of at least the pointee's size, aligned, not null.
-/

namespace MiniRust
namespace Entry

/-- `Box<T>` of a sized `T` of `sz` bytes aligned to `al`, without `UnsafeCell`s (as `minimize`
writes it). -/
abbrev boxPtrTy (sz al : Nat) : PtrType :=
  .Box { layout := .Sized sz al, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

/-- `p` is a safe pointer (`Box<T>`, `&T` or `&mut T`) to an inhabited `T` of `sz` bytes aligned to `al`. -/
def SafePtr (p : PtrType) (sz al : Nat) : Prop :=
  ∃ pt : PointeeInfo, (p = .Box pt ∨ ∃ mu, p = .Ref mu pt) ∧ pt.layout = .Sized sz al ∧ pt.inhabited = true

theorem safePtr_box (sz al : Nat) : SafePtr (boxPtrTy sz al) sz al := ⟨_, .inl rfl, rfl, rfl⟩

theorem safePtr_ref {mu : Mutability} {pt : PointeeInfo} {sz al : Nat} (hl : pt.layout = .Sized sz al)
    (hinh : pt.inhabited = true) : SafePtr (.Ref mu pt) sz al := ⟨_, .inr ⟨_, rfl⟩, hl, hinh⟩

/-- **The MiniRust type of `Option<P>`, `P` a thin safe pointer type `p`** (`Option<Box<T>>`,
`Option<&T>`, `Option<&mut T>`), with its variants in the order of `minimize`'s output: the null
pointer is `None` (variant 0, tag `0u64` at offset 0), any other value `Some` (variant 1, the
pointer at offset 0). -/
def optPtrTy (p : PtrType) : Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 8 8) none) [(0, (⟨.Unsigned, 8⟩, 0))]),
         (1, .mk (.Tuple [(0, .Ptr p)] (headL 8 8) none) [])]
    ⟨.Signed, 8⟩ (.Branch 0 ⟨.Unsigned, 8⟩ (.Known 1) [((0, 1), .Known 0)]) 8 8

/-- **`Option<Box<T>>`'s MiniRust type.** -/
abbrev optBoxTy (sz al : Nat) : Ty := optPtrTy (boxPtrTy sz al)

/-- The value of an `Option<Box<T>>` (or `Option<&T>`): `None`, or `Some` of the pointer. -/
def optBoxVal : Option (ThinPointer BasicProvenance) → Val BasicMemory
  | none => .Variant 0 (.Tuple [])
  | some p => .Variant 1 (.Tuple [.Ptr ⟨p, none⟩])

/-- The data of a pointer's bytes are the address's. -/
theorem ptrBytes_data (k : Nat) (a : Int) :
    (ptrBytes k a).mapM AbstractByte.data = ((u64Bytes a).toList).mapM AbstractByte.data := by
  simp [ptrBytes, u64Bytes, AbstractByte.data]

theorem decodeInt_ptrBytes {k : Nat} {a : Int} (h0 : 0 ≤ a) (h1 : a < U64_MOD) :
    decodeInt (P := BasicProvenance) ⟨.Unsigned, 8⟩ (ptrBytes k a) = .ok (some (.Int a)) := by
  have h := (decodeInt_of_encode (encodeInt_u64 h0 h1) (by decide)).1
  simp only [decodeInt] at h ⊢
  rw [ptrBytes_data]
  have hl : (ptrBytes k a).length = 8 := rfl
  simpa [hl, u64Bytes_size] using h

theorem encodeInt_u64_zero :
    encodeInt (P := BasicProvenance) ⟨.Unsigned, 8⟩ 0 = .ok (optPtrBytes none) := by
  rw [encodeInt_u64 (by decide) (by decide)]; rfl

theorem decodeInt_u64_zero :
    decodeInt (P := BasicProvenance) ⟨.Unsigned, 8⟩ (optPtrBytes none) = .ok (some (.Int 0)) :=
  (decodeInt_of_encode encodeInt_u64_zero (by decide)).1

theorem length_optPtrBytes_none : (optPtrBytes none).length = 8 := rfl
theorem length_ptrBytes (k : Nat) (a : Int) : (ptrBytes k a).length = 8 := rfl
theorem SafePtr.meta_kind {p : PtrType} {sz al : Nat} (h : SafePtr p sz al) : p.meta_kind = .None := by
  obtain ⟨pt, rfl | ⟨_, rfl⟩, hl, _⟩ := h <;> simp [PtrType.meta_kind, hl, LayoutStrategy.meta_kind]

theorem expectSize_thin {p : PtrType} (h : p.meta_kind = .None) (msg : String) :
    (Ty.Ptr p).expectSize msg = .ok 8 := by
  simp [Ty.expectSize, Ty.layout, h, LayoutStrategy.size?, unwrapOr]; rfl

theorem headL88 : (headL 8 8).head_size_and_align = (8, 8) := rfl

theorem optPtr_encode_none (p : PtrType) :
    (optPtrTy p).encode (optBoxVal none) = .ok (optPtrBytes none) := by
  simp [optPtrTy, optBoxVal, Ty.encode, findVariant, encode_discriminant, headL88, liftResult,
    writeSubsliceAtIndex]
  rw [encodeInt_u64_zero]; exact ⟨_, _, rfl, rfl⟩

theorem optPtr_decode_none (p : PtrType) :
    (optPtrTy p).decode (optPtrBytes none) = .ok (some (optBoxVal none)) := by
  have hs : subsliceWithLength (optPtrBytes none) 0 8 = optPtrBytes none := rfl
  simp [optPtrTy, optBoxVal, Ty.decode, findVariant, decode_discriminant, findChild, headL88, liftResult,
    hs, decodeInt_u64_zero, length_optPtrBytes_none]
  rfl

theorem optPtr_encode_some {p : PtrType} (hp : p.meta_kind = .None) {k : Nat} {a : Int} (h0 : 0 ≤ a)
    (h1 : a < U64_MOD) :
    (optPtrTy p).encode (optBoxVal (some ⟨a, some (⟨k⟩, ())⟩)) = .ok (ptrBytes k a) := by
  simp [optPtrTy, optBoxVal, Ty.encode, findVariant, encodePtr, PtrType.as_wide_pair, hp,
    encode_ptr_bytes h0 h1, encode_discriminant, Nat.le_of_eq (length_ptrBytes k a).symm, headL88, writeSubsliceAtIndex]

theorem optPtr_decode_some {p : PtrType} (hp : p.meta_kind = .None) {k : Nat} {a : Int} (h0 : 0 < a)
    (h1 : a < U64_MOD) :
    (optPtrTy p).decode (ptrBytes k a) = .ok (some (optBoxVal (some ⟨a, some (⟨k⟩, ())⟩))) := by
  have hd := (decode_ptr_of_encode (encode_ptr_bytes (k := k) (by omega) h1)).1
  have hs : subsliceWithLength (ptrBytes k a) 0 8 = ptrBytes k a := rfl
  have hn : ¬ (0 ≤ a ∧ a < 1) := by omega
  simp [optPtrTy, optBoxVal, Ty.decode, findVariant, decode_discriminant, decodePtr,
    PtrType.as_wide_pair, hp, decodeInt_ptrBytes (k := k) (by omega) h1,
    findChild, hs, headL88, liftResult, hn, length_ptrBytes, expectSize_thin hp, ThinPointer.widen]
  simp only [bind, Except.bind, hs, hd]; rfl

theorem check_optPtr_none (M : Machine BasicMemory) (p : PtrType) :
    M.check_value (optBoxVal none) (optPtrTy p) = .ok () := by
  simp [Machine.check_value, optBoxVal, optPtrTy, findVariant, ensureElseUB]
  rfl

theorem check_optPtr_some (M : Machine BasicMemory) {p : PtrType} {sz al : Nat} (hp : SafePtr p sz al) (k : Nat)
    (a : Int) (alloc : Allocation)
    (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true) (haddr : alloc.addr = a)
    (hsz : sz ≤ alloc.size) (hal : Align.isAligned al a = true) (h0 : 0 < a) (h1 : a < U64_MOD)
    (hsz2 : sz < TWO_POW_63) :
    M.check_value (optBoxVal (some ⟨a, some (⟨k⟩, ())⟩)) (optPtrTy p) = .ok () := by
  obtain ⟨pt, hp, hl, hinh⟩ := hp
  have hb1 : Int.inBounds a Signedness.Unsigned T.PTR_SIZE = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have hb2 : Int.inBounds (sz : Int) Signedness.Signed T.PTR_SIZE = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow]
    simp; exact hsz2
  have ha0 : a ≠ 0 := by omega
  have hlt : ¬ alloc.size < sz := Nat.not_lt.mpr hsz
  rcases hp with rfl | ⟨_, rfl⟩ <;>
  · simp [Machine.check_value, optBoxVal, optPtrTy, findVariant, ensureElseUB, Machine.check_ptr,
      Machine.check_ptr_metadata, PtrType.meta_kind, hl, hinh, LayoutStrategy.meta_kind, Machine.compute_size,
      Machine.compute_align, Machine.compute_size_and_align, basicMemory_dereferenceable, BasicMemory.check_ptr,
      hk, hlive, haddr, hal, ConcurrentMemory.dereferenceable, hb1, hb2, ha0, hlt]
    by_cases h : sz = 0 <;> simp [h] <;> rfl

theorem sizeAlign_optPtrTy (p : PtrType) : sizeAlign (optPtrTy p) = .ok (8, cellAlign (optPtrTy p)) := rfl

end Entry
end MiniRust
