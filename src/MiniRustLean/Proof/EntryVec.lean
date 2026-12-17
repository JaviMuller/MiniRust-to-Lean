import MiniRustLean.Proof.EntrySummary

/-!
# Entry summaries: results holding raw pointers (`Vec<T>`)

Round trip of thin raw pointers (`decode_ptr_of_encode`, `roundTrips_rawPtr`: the encoding of a
thin pointer decodes back to it, provenance included) and of zero-sized structs
(`roundTrips_unitTuple`), the pieces of `RoundTrips` for `Vec<T>`'s type (`RawVec`,
`RawVecInner`, `Unique`, `NonNull`, `PhantomData`, `Global`); `vecTy` (that type, the same for
every `T`), `vecVal`, `roundTrips_vecTy`; reading the integers at the start of an allocation
(`IntsPrefix`, `read_intsPrefix`, from `read_of_decode_prefix`: a `Vec`'s buffer).
-/

namespace MiniRust
namespace Entry
theorem foldl_fixed {α β : Type} (F : α → β → α) (a : α) :
    ∀ xs : List β, (∀ x ∈ xs, F a x = a) → xs.foldl F a = a
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
    exact foldl_fixed F a xs (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **A thin pointer decodes back from its encoding**, provenance included. -/
theorem decode_ptr_of_encode {p : ThinPointer BasicProvenance} {bs : List (AbstractByte BasicProvenance)}
    (h : encode_ptr p = .ok bs) : decode_ptr bs = .ok (some p) ∧ bs.length = 8 ∧
      Int.inBounds p.addr .Unsigned T.PTR_SIZE = true := by
  obtain ⟨data, hd, rfl⟩ : ∃ data, T.ENDIANNESS.encode .Unsigned T.PTR_SIZE p.addr = some data ∧
      bs = data.zipIdx.map fun (b, i) =>
        .Init b (p.provenance.map fun provenance => { provenance, position := (i : Int) }) := by
    simp only [encode_ptr, unwrapOr] at h
    cases hd : T.ENDIANNESS.encode .Unsigned T.PTR_SIZE p.addr with
    | none => simp [hd, specPanic] at h
    | some data => simp only [hd] at h; cases h; exact ⟨data, rfl, rfl⟩
  have hlen : data.length = 8 := Endianness.encode_length hd
  have hib : Int.inBounds p.addr .Unsigned T.PTR_SIZE = true := by
    cases hb : Int.inBounds p.addr .Unsigned T.PTR_SIZE
    · simp [Endianness.encode, hb] at hd
    · rfl
  have hdec : T.ENDIANNESS.decode .Unsigned data = p.addr := decode_encode (by decide) hd
  have hmapM : ∀ (l : List (UInt8 × Nat)), (l.map fun (b, i) =>
      (AbstractByte.Init b (p.provenance.map fun provenance => { provenance, position := (i : Int) }) :
        AbstractByte BasicProvenance)).mapM AbstractByte.data = some (l.map Prod.fst) := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [List.mapM_cons, AbstractByte.data] at ih ⊢; simp [ih]
  refine ⟨?_, by simp [hlen], hib⟩
  have hfst : data.zipIdx.map Prod.fst = data := by simp
  simp only [decode_ptr, List.length_map, List.length_zipIdx, hlen, hmapM, hfst, hdec]
  simp only [show (8 != T.PTR_SIZE) = false from rfl, Bool.false_eq_true, ite_false]
  obtain ⟨a, pv⟩ := p
  dsimp only at hlen hd hdec ⊢
  have hne : data ≠ [] := by rintro rfl; simp at hlen
  cases pv with
  | none =>
    simp only [Option.map_none]
    have hh : ((data.zipIdx.map fun (x : UInt8 × Nat) => (AbstractByte.Init x.1 none :
        AbstractByte BasicProvenance)).head?.bind AbstractByte.provenance_frag).map (·.provenance) = none := by
      cases data with
      | nil => exact absurd rfl hne
      | cons d0 ds => simp [AbstractByte.provenance_frag]
    rw [hh, foldl_fixed _ none _ (fun x _ => by split <;> simp)]
    rfl
  | some pr =>
    simp only [Option.map_some]
    have hh : ((data.zipIdx.map fun (x : UInt8 × Nat) => (AbstractByte.Init x.1
        (some { provenance := pr, position := (x.2 : Int) }) : AbstractByte BasicProvenance)).head?.bind
        AbstractByte.provenance_frag).map (·.provenance) = some pr := by
      cases data with
      | nil => exact absurd rfl hne
      | cons d0 ds => simp [AbstractByte.provenance_frag]
    rw [hh, foldl_fixed _ (some pr) _ ?_]
    · rfl
    intro x hx
    rw [List.mem_zipIdx_iff_getElem?] at hx
    rcases x with ⟨b, i⟩
    simp only [List.getElem?_map, List.getElem?_zipIdx] at hx
    cases hi : data[i]? with
    | none => simp [hi] at hx
    | some c =>
      simp only [hi, Option.map_some, Option.some.injEq] at hx
      subst hx; simp [AbstractByte.provenance_frag]

/-- **A thin raw pointer round-trips**: its encoding (8 bytes) decodes back to it, provenance
included, and it is a well-formed value in every machine. -/
theorem roundTrips_rawPtr : RoundTrips (.Ptr (.Raw .None)) 8 := by
  intro v bs h
  cases v with
  | Ptr ptr =>
    obtain ⟨tp, md⟩ := ptr
    cases md with
    | some md =>
      simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, specPanic] at h
      cases h
    | none =>
      have h' : encode_ptr tp = .ok bs := by
        simpa [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind] using h
      obtain ⟨hdec, hl, hib⟩ := decode_ptr_of_encode h'
      refine ⟨hl, ?_, fun M => ?_⟩
      · simp [Ty.decode, decodePtr, PtrType.as_wide_pair, PtrType.meta_kind, hdec]; rfl
      · simp [Machine.check_value, Machine.check_ptr, Machine.check_ptr_metadata, hib, ensureElseUB,
          PtrType.meta_kind]; rfl
  | _ => simp [Ty.encode, specPanic, throwThe, MonadExceptOf.throw] at h

theorem layout_size_rawPtr : ((Ty.Ptr (.Raw .None)).layout T).size? = some (Ty.Ptr (.Raw .None)).sizeN := rfl
theorem sizeN_rawPtr : (Ty.Ptr (.Raw .None)).sizeN = 8 := rfl

/-- The empty tuple (a unit struct, `PhantomData`, `Global`) round-trips. -/
theorem roundTrips_unitTuple (head : TupleHeadLayout) : RoundTrips (.Tuple [] head none) head.head_size_and_align.1 :=
  roundTrips_tuple [] head (by simp) List.Pairwise.nil

/-! ### `Vec<T>` -/
/-- A sized tuple head of `e` bytes aligned to `a`. -/
abbrev headL (e a : Nat) : TupleHeadLayout := { «end» := e, align := a, packed_align := none }
/-- A zero-sized struct (`PhantomData<T>`, `Global`). -/
abbrev zstTy : Ty := .Tuple [] (headL 0 1) none
/-- `NonNull<u8>` (and `Unique<u8>`'s pointer). -/
abbrev nonNullTy : Ty := .Tuple [(0, .Ptr (.Raw .None))] (headL 8 8) none
/-- `Unique<u8>`. -/
abbrev uniqueTy : Ty := .Tuple [(0, nonNullTy), (8, zstTy)] (headL 8 8) none
/-- `UsizeNoHighBit` (a `Vec`'s capacity). -/
abbrev capTy : Ty := .Tuple [(0, .Int ⟨.Unsigned, 8⟩)] (headL 8 8) none
/-- `RawVecInner`: `ptr` at 8, `cap` at 0, `alloc` at 16. -/
abbrev rawVecInnerTy : Ty := .Tuple [(8, uniqueTy), (0, capTy), (16, zstTy)] (headL 16 8) none
/-- `RawVec<T>`. -/
abbrev rawVecTy : Ty := .Tuple [(0, rawVecInnerTy), (16, zstTy)] (headL 16 8) none
/-- **`Vec<T>`'s MiniRust type** at the pinned nightly, the same for every `T` (`Global`
allocator): `buf` at 0, `len` at 16, 24 bytes aligned to 8. -/
def vecTy : Ty := .Tuple [(0, rawVecTy), (16, .Int ⟨.Unsigned, 8⟩)] (headL 24 8) none

/-- A `Vec<T>` value: buffer pointer `p`, capacity `cap`, length `len`. -/
def vecVal (p : ThinPointer BasicProvenance) (cap len : Int) : Val BasicMemory :=
  .Tuple [.Tuple [.Tuple [.Tuple [.Tuple [.Ptr (p.widen none)], .Tuple []], .Tuple [.Int cap], .Tuple []],
    .Tuple []], .Int len]

theorem roundTrips_vecTy : RoundTrips vecTy 24 := by
  have hu : RoundTrips (.Int ⟨.Unsigned, 8⟩) 8 := roundTrips_int (by decide)
  have hz : RoundTrips zstTy 0 := roundTrips_unitTuple _
  have hn : RoundTrips nonNullTy 8 := by
    apply roundTrips_tuple
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p rfl; exact ⟨rfl, by decide, roundTrips_rawPtr⟩
    · decide
  have hq : RoundTrips uniqueTy 8 := by
    apply roundTrips_tuple
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact ⟨rfl, by decide, hn⟩
      · exact ⟨rfl, by decide, hz⟩
    · decide
  have hc : RoundTrips capTy 8 := by
    apply roundTrips_tuple
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p rfl; exact ⟨rfl, by decide, hu⟩
    · decide
  have hi : RoundTrips rawVecInnerTy 16 := by
    apply roundTrips_tuple
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · exact ⟨rfl, by decide, hq⟩
      · exact ⟨rfl, by decide, hc⟩
      · exact ⟨rfl, by decide, hz⟩
    · decide
  have hr : RoundTrips rawVecTy 16 := by
    apply roundTrips_tuple
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact ⟨rfl, by decide, hi⟩
      · exact ⟨rfl, by decide, hz⟩
    · decide
  apply roundTrips_tuple
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact ⟨rfl, by decide, hr⟩
    · exact ⟨rfl, by decide, hu⟩
  · decide

theorem sizeAlign_vecTy : sizeAlign vecTy = .ok (24, cellAlign vecTy) := rfl
theorem cellAlign_vecTy : cellAlign vecTy = 8 := rfl

/-- `read_of_decode` for a value at the start of a larger allocation (`rest` after it). -/
theorem read_of_decode_prefix (m : Machine BasicMemory) (o : Oracle) (k : Nat) (alloc : Allocation)
    (ty : Ty) (s a : Nat) (v : Val BasicMemory) (bs rest : List (AbstractByte BasicProvenance))
    (hsa : sizeAlign ty = .ok (s, a))
    (hk : m.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (hal : Align.isAligned a alloc.addr = true)
    (hdata : alloc.data = (bs ++ rest).toArray) (hlen : bs.length = s)
    (hdec : ty.decode bs = .ok (some v)) (hcv : m.check_value v ty = .ok ()) :
    read m o ⟨alloc.addr, some (⟨k⟩, ())⟩ ty = .ok v := by
  simp only [read, hsa, bind, Except.bind]
  show ((Machine.typed_load _ _ _ _).run' o m).1 = _
  have hes := expectSize_of_sizeAlign hsa "the callers ensure `ty` is sized"
  have hsize : ((alloc.size : Nat) : Int) = (s : Int) + rest.length := by
    simp [Allocation.size, hdata, hlen]
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = .ok x := fun _ => rfl
  simp only [Machine.typed_load, MachineM.run'_bind, MachineM.run'_liftResult, hes,
    MachineM.bindK_ok, Machine.run'_memLoad, basicMemory_load, BasicMemory.load, hal,
    Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind, BasicMemory.check_ptr]
  have hcv' : ∀ m' : Machine BasicMemory, m'.prog = m.prog → m'.vtable_ptrs = m.vtable_ptrs →
      m'.mem.memory = m.mem.memory → m'.check_value v ty = .ok () := fun m' h1 h2 h3 => by
    rw [check_value_congr m m' h1 h2 (by rw [h3]), hcv]
  by_cases hs0 : s = 0
  · subst hs0
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hbs
    simp only [MemM.run'_get, MachineM.bindK_ok, ite_true, hpure, MemM.run'_pure,
      MemM.run'_ofResult, MachineM.mapK, hdec]
    simp only [MachineM.run'_bind, MachineM.run'_get, MachineM.bindK_ok, MachineM.run'_liftResult]
    rw [hcv'] <;> rfl
  · have hne : ¬ (s = 0) := hs0
    have hlt : ¬ ((alloc.size : Nat) : Int) < (s : Int) := by rw [hsize]; omega
    simp only [MemM.run'_get, MachineM.bindK_ok, hne, ite_false, hk, hlive, Bool.not_true,
      Bool.false_eq_true, sub_self, hlt, decide_false, zero_add, lt_self_iff_false,
      gt_iff_lt, Bool.or_self, MemM.run'_ofResult, Int.toNat_zero, MachineM.mapK]
    simp only [hpure, MachineM.bindK_ok, MemM.run'_get, hk, MemM.run'_ofResult, MemM.run'_modify,
      MemM.run'_pure, MemM.run'_bind, hdata, Nat.zero_add]
    have hext : (bs ++ rest).toArray.extract 0 s = bs.toArray := by
      rw [← hlen]; simp
    simp only [hext, List.toList_toArray, hdec]
    have hself : { alloc with data := (bs ++ rest).toArray } = alloc := by rw [← hdata]
    simp only [hself, AllocList.set_self _ _ _ hk, MachineM.bindK_ok, MachineM.run'_bind,
      MachineM.run'_get, MachineM.run'_liftResult]
    rw [hcv'] <;> rfl

/-- The allocation `al`, live and aligned for `it`, starts with the integers `ys` of type `it`
(a `Vec`'s buffer: its first `len` elements, then the spare capacity). -/
def IntsPrefix (it : IntType) (ys : List Int) (al : Allocation) : Prop :=
  al.live = true ∧ Align.isAligned (it.align T) al.addr = true ∧
    ∃ bs rest, (Ty.Array (.Int it) ys.length).encode (.Tuple (ys.map .Int)) = .ok bs ∧
      al.data = (bs ++ rest).toArray

/-- **Reading the integers at the start of an allocation.** -/
theorem read_intsPrefix (m : Machine BasicMemory) (o : Oracle) {k : Nat} {al : Allocation}
    (hk : m.mem.memory.allocations.arr[k]? = some al) {it : IntType} {ys : List Int}
    (hI : IntsPrefix it ys al) (hsz : 0 < it.size) :
    read m o ⟨al.addr, some (⟨k⟩, ())⟩ (.Array (.Int it) ys.length) = .ok (.Tuple (ys.map .Int)) := by
  obtain ⟨hlive, hal, bs, rest, he, hdata⟩ := hI
  obtain ⟨hdec, hrep, hlen⟩ := decode_intArray he hsz
  exact read_of_decode_prefix m o k al _ _ _ _ bs rest (sizeAlign_intArray it ys.length) hk hlive hal hdata
    hlen hdec (valueOk_intArray m it ys hrep).1

end Entry
end MiniRust
