import MiniRustLean.Proof.EntryOwned
import MiniRustLean.Proof.LayoutRc

/-!
# Entry lemmas for shared nodes: `Rc<RefCell<N>>`

The types around a shared node as `std` and rustc lay them out, and the placement of a chain of
nodes whose cells all exist before they are filled, so that pointers may go forward, back or around:

* `PtrTy`, `OptTy`: a type whose values are pointers to a target of a given size and alignment
  (`Rc<T>`, `Weak<T>`, `Box<T>`), and an `Option` of one; `placedAt_opt`, `placedAt_ptrTo`: one that names a cell;
* `NodeCfg`: a node struct (a payload and links), placed (`NodeCfg.placed`) and read (`NodeCfg.reads`); `rcNode_placed`,
  `rcNode_reads`: one in an `RcInner<RefCell<_>>`, as the `RcNode` of `Proof/LayoutRc.lean`;
* `chain_of_nodes`: consecutive cells holding the nodes of a chain are an `RcChainAt`, with the counts of the handles placed;
* `placedAt_flat`, `PlacedAt.holding`: the struct that holds a chain (a header, a cursor, …).
-/

namespace MiniRust.Entry

abbrev TP := ThinPointer BasicProvenance

/-- What a pointer `⟨a, k⟩` to a target of `sz` bytes aligned to `al` needs in the machine `M` (a `Box` is
checked; a raw pointer, so an `Rc`, is not). -/
def Target (M : Machine BasicMemory) (sz al k : Nat) (a : Int) : Prop :=
  ∃ alloc, M.mem.memory.allocations.arr[k]? = some alloc ∧ alloc.live = true ∧ alloc.addr = a ∧ sz ≤ alloc.size

/-- An address for a target of `sz` bytes aligned to `al`. -/
def AddrAt (sz al : Nat) (a : Int) : Prop := 0 < a ∧ a % al = 0 ∧ a + sz < 18446744073709551616

/-- **A type whose values are pointers** to a target of `sz` bytes aligned to `al`, written as the pointer's bytes. -/
structure PtrTy (sz al : Nat) (τ : Ty) (mk : TP → Val BasicMemory) : Prop where
  szd : Szd τ
  size : τ.sizeN = 8
  enc : ∀ k a, AddrAt sz al a → τ.encode (mk ⟨a, some (⟨k⟩, ())⟩) = .ok (ptrBytes k a)
  reads : ∀ M k a, AddrAt sz al a → Target M sz al k a → Reads M τ (ptrBytes k a) (mk ⟨a, some (⟨k⟩, ())⟩)

/-- **An `Option` of a pointer type**, the null pointer being `None`. -/
structure OptTy (sz al : Nat) (τ : Ty) (mk : Option TP → Val BasicMemory) : Prop where
  szd : Szd τ
  size : τ.sizeN = 8
  enc_none : τ.encode (mk none) = .ok (optPtrBytes none)
  enc_some : ∀ k a, AddrAt sz al a → τ.encode (mk (some ⟨a, some (⟨k⟩, ())⟩)) = .ok (ptrBytes k a)
  reads_none : ∀ M, Reads M τ (optPtrBytes none) (mk none)
  reads_some : ∀ M k a, AddrAt sz al a → Target M sz al k a → Reads M τ (ptrBytes k a) (mk (some ⟨a, some (⟨k⟩, ())⟩))

/-- `*const T`. -/
abbrev rawTy : Ty := .Ptr (.Raw .None)

theorem AddrAt.lt {sz al : Nat} {a : Int} (h : AddrAt sz al a) : a < 18446744073709551616 :=
  Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) h.2.2

theorem ptrTy_raw {sz al : Nat} : PtrTy sz al rawTy fun p => .Ptr ⟨p, none⟩ where
  szd := rfl
  size := rfl
  enc k a h := by
    simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, encode_ptr_bytes (k := k) (Int.le_of_lt h.1) h.lt]
  reads M k a h _ := by
    have hd := (decode_ptr_of_encode (encode_ptr_bytes (k := k) (Int.le_of_lt h.1) h.lt)).1
    refine ⟨by rw [length_ptrBytes]; rfl, ?_, ?_⟩
    · simp only [Ty.decode, decodePtr, PtrType.as_wide_pair, PtrType.meta_kind, hd, bind, Except.bind]; rfl
    · have hb1 : Int.inBounds a Signedness.Unsigned T.PTR_SIZE = true := by
        have h0 := h.1; have h1 := h.lt
        rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
        simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      simp [Machine.check_value, Machine.check_ptr, Machine.check_ptr_metadata, PtrType.meta_kind, ensureElseUB, hb1]
      rfl

/-- A struct of a pointer and `n` zero-sized fields (`NonNull`, `Rc`, `Weak`). -/
abbrev ptrStruct (τ : Ty) (n : Nat) : Ty := .Tuple ((0, τ) :: List.replicate n (8, zstTy)) (headL 8 8) none

abbrev ptrStructV (mk : TP → Val BasicMemory) (n : Nat) (p : TP) : Val BasicMemory := .Tuple (mk p :: List.replicate n (.Tuple []))

theorem PtrTy.struct {sz al : Nat} {τ : Ty} {mk : TP → Val BasicMemory} (h : PtrTy sz al τ mk) (n : Nat) :
    PtrTy sz al (ptrStruct τ n) (ptrStructV mk n) where
  szd := rfl
  size := rfl
  enc k a ha := by
    have hz : ((0, τ) :: List.replicate n ((8 : Nat), zstTy)).zip (mk ⟨a, some (⟨k⟩, ())⟩ :: List.replicate n (.Tuple [])) =
        ((0, τ), mk ⟨a, some (⟨k⟩, ())⟩) :: List.replicate n (((8 : Nat), zstTy), (.Tuple [] : Val BasicMemory)) := by simp
    obtain ⟨bs, he, hl, hall⟩ := encode_tuple_ok ((0, τ) :: List.replicate n (8, zstTy)) (headL 8 8)
      (mk ⟨a, some (⟨k⟩, ())⟩ :: List.replicate n (.Tuple [])) (by simp) (by
        rw [hz]; intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by rw [h.size]; exact Nat.le_refl 8, _, h.enc k a ha, by rw [length_ptrBytes, h.size]⟩
        · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hp
          exact ⟨by decide, [], by simp [Ty.encode]; rfl, rfl⟩) (by
        refine List.pairwise_cons.mpr ⟨fun p hp => ?_, List.pairwise_replicate.mpr (.inr ?_)⟩
        · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hp
          exact .inl (by rw [h.size])
        · exact .inl (by decide))
    obtain ⟨e, he', hs⟩ := hall _ (by rw [hz]; exact List.mem_cons_self)
    rw [h.enc k a ha] at he'; cases he'
    simp only [subsliceWithLength, h.size, List.drop_zero] at hs
    rw [he, ← hs, List.take_of_length_le (by rw [hl]; decide)]
  reads M k a ha ht := by
    refine Reads.tuple (by simp) (by rw [length_ptrBytes]; rfl) fun p hp => ?_
    have hz : ((0, τ) :: List.replicate n ((8 : Nat), zstTy)).zip (mk ⟨a, some (⟨k⟩, ())⟩ :: List.replicate n (.Tuple [])) =
        ((0, τ), mk ⟨a, some (⟨k⟩, ())⟩) :: List.replicate n (((8 : Nat), zstTy), (.Tuple [] : Val BasicMemory)) := by simp
    rw [hz] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨h.szd, ?_⟩
      simp only [h.size, List.drop_zero]
      rw [List.take_of_length_le (by rw [length_ptrBytes])]
      exact h.reads M k a ha ht
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hp
      exact ⟨rfl, Reads.tuple rfl (by rfl) (by simp)⟩

/-- `Option<τ>` for a pointer type `τ`, as `minimize` writes it: the null pointer is `None`. -/
abbrev optOf (τ : Ty) : Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 8 8) none) [(0, (⟨.Unsigned, 8⟩, 0))]), (1, .mk (.Tuple [(0, τ)] (headL 8 8) none) [])]
    ⟨.Signed, 8⟩ (.Branch 0 ⟨.Unsigned, 8⟩ (.Known 1) [((0, 1), .Known 0)]) 8 8

abbrev optOfV (mk : TP → Val BasicMemory) : Option TP → Val BasicMemory
  | none => .Variant 0 (.Tuple [])
  | some p => .Variant 1 (.Tuple [mk p])

theorem PtrTy.opt {sz al : Nat} {τ : Ty} {mk : TP → Val BasicMemory} (h : PtrTy sz al τ mk) : OptTy sz al (optOf τ) (optOfV mk) where
  szd := rfl
  size := rfl
  enc_none := by
    simp [optOf, optOfV, Ty.encode, findVariant, encode_discriminant, headL88, liftResult,
      encodeInt_u64 (by decide : (0 : Int) ≤ 0) (by decide)]
    rfl
  enc_some k a ha := by
    have := (h.struct 0).enc k a ha
    simp only [ptrStruct, List.replicate_zero, ptrStructV] at this
    have hv : findVariant [((0 : Int), Variant.mk (.Tuple [] (headL 8 8) none) [(0, (⟨.Unsigned, 8⟩, (0 : Int)))]),
        (1, .mk (.Tuple [(0, τ)] (headL 8 8) none) [])] 1 = some ⟨.mk (.Tuple [(0, τ)] (headL 8 8) none) [], by simp⟩ := rfl
    show Ty.encode (.Enum _ _ _ _ _) (.Variant 1 _) = _
    rw [Ty.encode]
    split
    · next heq => rw [hv] at heq; cases heq; simp only [this]; simp [encode_discriminant]
    · next heq => rw [hv] at heq; cases heq
  reads_none M := Reads.variant (t := 0) (tagger := [(0, (⟨.Unsigned, 8⟩, 0))]) rfl rfl rfl rfl (Reads.tuple rfl rfl (by simp))
  reads_some M k a ha ht := by
    refine Reads.variant (τd := .Tuple [(0, τ)] (headL 8 8) none) (t := a) (tagger := []) rfl rfl (by
      have : ((ptrBytes k a).drop 0).take 8 = ptrBytes k a := rfl
      show decodeInt _ (((ptrBytes k a).drop 0).take 8) = _
      rw [this]; exact decodeInt_ptrBytes (Int.le_of_lt ha.1) ha.lt) ?_ ((h.struct 0).reads M k a ha ht)
    have h0 : ¬ (0 ≤ a ∧ a < 1) := by have := ha.1; omega
    simp [branchAt, h0]

/-- `Rc<RefCell<N>>` and `Weak<RefCell<N>>`: a `NonNull` pointer and zero-sized fields. -/
abbrev rcTy : Ty := ptrStruct (ptrStruct rawTy 0) 2
abbrev weakTy : Ty := ptrStruct (ptrStruct rawTy 0) 1
abbrev rcVal : TP → Val BasicMemory := ptrStructV (ptrStructV (fun p => .Ptr ⟨p, none⟩) 0) 2
abbrev weakVal : TP → Val BasicMemory := ptrStructV (ptrStructV (fun p => .Ptr ⟨p, none⟩) 0) 1

theorem ptrTy_rc {sz al : Nat} : PtrTy sz al rcTy rcVal := (ptrTy_raw.struct 0).struct 2
theorem ptrTy_weak {sz al : Nat} : PtrTy sz al weakTy weakVal := (ptrTy_raw.struct 0).struct 1
theorem optTy_rc {sz al : Nat} : OptTy sz al (optOf rcTy) (optOfV rcVal) := ptrTy_rc.opt
theorem optTy_weak {sz al : Nat} : OptTy sz al (optOf weakTy) (optOfV weakVal) := ptrTy_weak.opt

/-- A `Box` (or a reference). -/
theorem ptrTy_safe {p : PtrType} {sz al : Nat} (hp : SafePtr p sz al) (hsz : sz < 9223372036854775808) :
    PtrTy sz al (.Ptr p) fun p => .Ptr ⟨p, none⟩ where
  szd := by simp [Szd, Ty.sizeN, Ty.layout, hp.meta_kind, LayoutStrategy.size?]
  size := by simp [Ty.sizeN, Ty.layout, hp.meta_kind, LayoutStrategy.size?]; rfl
  enc k a h := by
    simp [Ty.encode, encodePtr, PtrType.as_wide_pair, hp.meta_kind, encode_ptr_bytes (k := k) (Int.le_of_lt h.1) h.lt]
  reads M k a h := fun ⟨_, h1, h2, h3, h4⟩ => Reads.ptr hp h1 h2 h3 h4 h.2.1 h.1 h.lt hsz

/-! ## The counts and the borrow flag -/

/-- A `u64` (`usize`) encodes only in range. -/
theorem encodeInt_u64_inv {x : Int} {bs : Bytes} (h : encodeInt (P := BasicProvenance) ⟨.Unsigned, 8⟩ x = .ok bs) :
    0 ≤ x ∧ x < 18446744073709551616 := by
  have key : Int.inBounds x Signedness.Unsigned 8 = true → 0 ≤ x ∧ x < 18446744073709551616 := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    have := of_decide_eq_true h1; have := of_decide_eq_true h2
    omega
  cases hb : Int.inBounds x Signedness.Unsigned 8
  · simp [encodeInt, Endianness.encode, hb, unwrapOr, specPanic] at h
  · exact key hb

/-- Any count's bytes read as an integer. -/
theorem reads_u64Bytes (M : Machine BasicMemory) (v : Nat) : ∃ x, Reads M (.Int ⟨.Unsigned, 8⟩) (u64Bytes v).toList (.Int x) := by
  have e : u64Bytes (v : Int) = u64Bytes ((v % 18446744073709551616 : Nat) : Int) := by
    have hb : ∀ a b : Nat, a % 256 = b % 256 → UInt8.ofNat a = UInt8.ofNat b := fun a b h => by
      apply UInt8.toNat_inj.mp; simpa using h
    simp only [u64Bytes, Int.toNat_natCast]
    congr 1
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))))))) <;>
    exact congrArg (fun b => AbstractByte.Init b none) (hb _ _ (by omega))
  exact ⟨_, by rw [e]; exact Reads.int (by decide) (encodeInt_u64 (by omega) (by omega))⟩

/-- Any borrow flag's bytes read as an integer. -/
theorem reads_i64Bytes (M : Machine BasicMemory) (v : Int) : ∃ x, Reads M (.Int ⟨.Signed, 8⟩) (i64Bytes v) (.Int x) := by
  obtain ⟨x, h1, h2⟩ : ∃ x : Int, I64 x ∧ x % 18446744073709551616 = v % 18446744073709551616 := by
    by_cases h : v % 18446744073709551616 < 9223372036854775808
    · exact ⟨v % 18446744073709551616, by unfold I64; omega, by omega⟩
    · exact ⟨v % 18446744073709551616 - 18446744073709551616, by unfold I64; omega, by omega⟩
  have e : i64Bytes v = i64Bytes x := by simp only [i64Bytes, i64LE, h2]
  exact ⟨x, by rw [e]; exact Reads.int (by decide) (encodeInt_i64 h1)⟩

/-! ## Structs of one field -/

/-- A struct of one field at offset 0, of the same size (`Cell<T>`, `UnsafeCell<T>`). -/
abbrev one (τ : Ty) (n : Nat) : Ty := .Tuple [(0, τ)] (headL n 8) none

theorem structV_one {τ : Ty} {n : Nat} {r : RepV} {A : List Allocation} {ids : List Nat} {bs : Bytes} (h : τ.sizeN = n) :
    StructV n [⟨0, τ, r⟩] A ids bs ↔ bs.length = n ∧ r A ids bs := by
  refine and_congr_right fun hl => ?_
  have e : (bs.drop 0).take τ.sizeN = bs := by rw [h, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  constructor
  · rintro ⟨i₁, _, rfl, h1, rfl⟩
    rw [List.append_nil]; rwa [e] at h1
  · exact fun h1 => ⟨ids, [], by simp, by rwa [e], rfl⟩

section
variable {ss : List CellSpec} {n : Nat} {addrs : List Int}

theorem placedAt_one {τ : Ty} {m : Nat} {w : Val BasicMemory} {lo sz : Nat} {r : RepV} (hm : m % 8 = 0) (hs : τ.sizeN = m)
    (h : PlacedAt ss n addrs τ w lo sz r) : PlacedAt ss n addrs (one τ m) (.Tuple [w]) lo sz r := by
  have := placedAt_tuple (fs := [(0, ⟨τ, w, sz, r⟩)]) (head := headL m 8) ⟨h, trivial⟩
    (by rw [headL_sz8 hm]; simp [FieldsOk, hs])
  rw [headL_sz8 hm] at this
  exact this.congr fun A ids bs h => ((structV_one hs).mp h).2

theorem reads_one {M : Machine BasicMemory} {τ : Ty} {m : Nat} {w : Val BasicMemory} {bs : Bytes} (hm : m % 8 = 0) (hs : τ.sizeN = m)
    (hz : Szd τ) (h : Reads M τ bs w) : Reads M (one τ m) bs (.Tuple [w]) := by
  have hl := h.len
  refine Reads.tuple rfl (by rw [headL_sz8 hm]; exact hl.trans hs) ?_
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, forall_eq, List.drop_zero]
  exact ⟨hz, by rwa [List.take_of_length_le (Nat.le_of_eq hl)]⟩

/-! ## Pointers to cells -/

/-- Allocation and address of cell `c`. -/
def cellNode (n : Nat) (addrs : List Int) (c : Nat) : Nat × Int := (n + c, addrs.getD c 0)

/-- Cell `c` holds a value of type `ty`. -/
def HasCell (ss : List CellSpec) (kind : AllocationKind) (ty : Ty) (c : Nat) : Prop := ∃ f, ss[c]? = some (.any kind ty f)

/-- **Cells have distinct addresses, so fewer than `2^64` are placed.** -/
theorem cells_lt {m N : Nat} (ha : AddrsOk ss addrs) (hc : ∀ i < m, ∃ s, ss[N + i]? = some s) : m < 18446744073709551616 := by
  have hlt : ∀ i < m, N + i < addrs.length := fun i hi => by
    obtain ⟨s, h⟩ := hc i hi; rw [ha.len]; exact (List.getElem?_eq_some_iff.mp h).1
  have hb : ∀ i : Fin m, 0 < addrs.getD (N + i) 0 ∧ addrs.getD (N + i) 0 < 18446744073709551616 := fun i => by
    obtain ⟨s, h⟩ := hc i i.2
    have hg := List.getElem?_eq_getElem (hlt i i.2)
    have := addrFit_lt (ha.fit _ _ _ h hg)
    simp only [List.getD, hg, Option.getD_some]; omega
  have hne : ∀ i j : Fin m, (i : Nat) < j → addrs.getD (N + i) 0 ≠ addrs.getD (N + j) 0 := fun i j hij => by
    obtain ⟨s, h⟩ := hc i i.2
    obtain ⟨t, h'⟩ := hc j j.2
    have hg := List.getElem?_eq_getElem (hlt i i.2)
    have hg' := List.getElem?_eq_getElem (hlt j j.2)
    simpa only [List.getD, hg, hg', Option.getD_some] using (ha.apart _ _ _ _ _ _ (by omega) h h' hg hg').2
  let f : Fin m → Fin 18446744073709551615 := fun i => ⟨(addrs.getD (N + i) 0 - 1).toNat, by have := hb i; omega⟩
  have hf : Function.Injective f := fun i j h => by
    have h := congrArg Fin.val h
    simp only [f] at h
    have h1 := hb i; have h2 := hb j
    rcases Nat.lt_trichotomy i j with hl | hl | hl
    · exact absurd (by omega) (hne i j hl)
    · exact Fin.ext hl
    · exact absurd (by omega) (hne j i hl)
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at this
  omega

/-- A cell's pointer. -/
theorem cell_addr {kind : AllocationKind} {ty : Ty} {al c : Nat} (ha : AddrsOk ss addrs) (hc : HasCell ss kind ty c)
    (hsa : sizeAlign ty = .ok (ty.sizeN, al)) :
    (cellPtrs n addrs).getD c default = ⟨addrs.getD c 0, some (⟨n + c⟩, ())⟩ ∧ AddrAt ty.sizeN al (addrs.getD c 0) ∧
      ∀ M : Machine BasicMemory, CellsIn M n ss addrs → Target M ty.sizeN al (n + c) (addrs.getD c 0) := by
  obtain ⟨f, hc⟩ := hc
  obtain ⟨hcs, hca⟩ := cellSize_of hsa
  have hlt : c < addrs.length := by rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1
  have hga := List.getElem?_eq_getElem hlt
  have hfit := ha.2 c _ _ hc hga
  simp only [CellSpec.cell, hcs, hca] at hfit
  have hl := addrFit_lt hfit
  have e : addrs.getD c 0 = addrs[c] := by simp [List.getD, hga]
  rw [e]
  refine ⟨cellPtrs_getD n addrs c _ hga, ⟨hl.1, by simpa [Align.isAligned] using hfit.2.1, by simpa using hl.2⟩, fun M hM => ?_⟩
  obtain ⟨alloc, g1, g2, g3, g4⟩ := hM c _ _ hc hga
  simp only [CellSpec.cell, hcs] at g4
  exact ⟨alloc, g1, g2, g3, g4⟩

/-- The bytes of an optional pointer. -/
def ptrR (q : Option (Nat × Int)) : RepV := fun _ ids bs => ids = [] ∧ bs = optPtrBytes q

/-- **An optional pointer to a cell**, wherever the cell is: it takes no cell. -/
theorem placedAt_opt {kind : AllocationKind} {ty τ : Ty} {al lo : Nat} {mk : Option TP → Val BasicMemory} (h : OptTy ty.sizeN al τ mk)
    (ha : AddrsOk ss addrs) (hsa : sizeAlign ty = .ok (ty.sizeN, al)) (q : Option Nat) (hq : ∀ c, q = some c → HasCell ss kind ty c) :
    PlacedAt ss n addrs τ (mk (q.map fun c => (cellPtrs n addrs).getD c default)) lo 0 (ptrR (q.map (cellNode n addrs))) := by
  cases q with
  | none => exact ⟨_, h.enc_none, by rw [h.size]; rfl, fun M _ => (h.reads_none M).chk, fun A _ => ⟨[], ⟨rfl, rfl⟩, by simp [InR]⟩⟩
  | some c =>
    obtain ⟨h1, h2, h3⟩ := cell_addr (n := n) ha (hq c rfl) hsa
    simp only [Option.map_some, h1]
    exact ⟨_, h.enc_some _ _ h2, by rw [h.size, length_ptrBytes], fun M hM => (h.reads_some M _ _ h2 (h3 M hM)).chk,
      fun A _ => ⟨[], ⟨rfl, rfl⟩, by simp [InR]⟩⟩

/-- **A pointer to a cell.** -/
theorem placedAt_ptrTo {kind : AllocationKind} {ty τ : Ty} {al lo : Nat} {mk : TP → Val BasicMemory} (h : PtrTy ty.sizeN al τ mk)
    (ha : AddrsOk ss addrs) (hsa : sizeAlign ty = .ok (ty.sizeN, al)) (c : Nat) (hq : HasCell ss kind ty c) :
    PlacedAt ss n addrs τ (mk ((cellPtrs n addrs).getD c default)) lo 0 (ptrR (some (cellNode n addrs c))) := by
  obtain ⟨h1, h2, h3⟩ := cell_addr (n := n) ha hq hsa
  rw [h1]
  exact ⟨_, h.enc _ _ h2, by rw [h.size, length_ptrBytes], fun M hM => (h.reads M _ _ h2 (h3 M hM)).chk,
    fun A _ => ⟨[], ⟨rfl, rfl⟩, by simp [InR]⟩⟩

end

/-! ## The node struct: a payload and links -/

/-- **The struct of a node**: its size, the payload's offset and type, and its pointer fields before and after the
payload in declaration order, each an offset and whether it is the `prev` link (else `next`), of type `lty`. -/
structure NodeCfg where
  nsz : Nat
  vo : Nat
  τe : Ty
  pre : List (Nat × Bool)
  post : List (Nat × Bool)
  lty : Bool → Ty

namespace NodeCfg
variable (K : NodeCfg)

/-- The fields' offsets and types. -/
def fts : List (Offset × Ty) :=
  K.pre.map (fun l => (l.1, K.lty l.2)) ++ (K.vo, K.τe) :: K.post.map (fun l => (l.1, K.lty l.2))

/-- The node struct's type. -/
abbrev ty : Ty := .Tuple K.fts (headL K.nsz 8) none

/-- Its value: the payload `w`, and the links `lk`. -/
def val (w : Val BasicMemory) (lk : Bool → Val BasicMemory) : Val BasicMemory :=
  .Tuple (K.pre.map (fun l => lk l.2) ++ w :: K.post.map fun l => lk l.2)

/-- Its size is a multiple of 8, its fields fit, the pointers have 8 bytes (per type: `decide`). -/
structure Ok : Prop where
  sz8 : K.nsz % 8 = 0
  fits : FieldsOk K.nsz K.fts
  szd : Szd K.τe
  lsz : ∀ b, (K.lty b).sizeN = 8

/-- The node's bytes: the payload's and the links'. -/
def R (r : RepV) (q : Bool → Option (Nat × Int)) : RepV := fun A ids bs =>
  bs.length = K.nsz ∧ r A ids ((bs.drop K.vo).take K.τe.sizeN) ∧ ∀ l ∈ K.pre ++ K.post, at8 bs l.1 = optPtrBytes (q l.2)

variable {K}

theorem Ok.vo_le (h : K.Ok) : K.vo + K.τe.sizeN ≤ K.nsz :=
  h.fits.1 (K.vo, K.τe) (List.mem_append_right _ List.mem_cons_self)

theorem Ok.link_le (h : K.Ok) {l : Nat × Bool} (hl : l ∈ K.pre ++ K.post) : l.1 + 8 ≤ K.nsz := by
  have := h.fits.1 (l.1, K.lty l.2) (by
    rcases List.mem_append.mp hl with hl | hl
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := fun l => (l.1, K.lty l.2)) hl)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun l => (l.1, K.lty l.2)) hl)))
  simpa only [h.lsz] using this

end NodeCfg

theorem placedL_append {ss : List CellSpec} {n : Nat} {addrs : List Int} : ∀ {ps qs : List PPart} {lo : Nat},
    PlacedL ss n addrs (ps ++ qs) lo ↔ PlacedL ss n addrs ps lo ∧ PlacedL ss n addrs qs (lo + PPart.total ps)
  | [], qs, lo => by simp [PlacedL, PPart.total]
  | p :: ps, qs, lo => by
    simp only [List.cons_append, PlacedL, placedL_append (ps := ps), and_assoc, PPart.total, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem fieldsV_append {A : List Allocation} {bs : Bytes} : ∀ {fs gs : List FV} {ids : List Nat},
    FieldsV A (fs ++ gs) ids bs ↔ ∃ i₁ i₂, ids = i₁ ++ i₂ ∧ FieldsV A fs i₁ bs ∧ FieldsV A gs i₂ bs
  | [], gs, ids => ⟨fun h => ⟨[], ids, rfl, rfl, h⟩, fun ⟨_, _, h, h1, h2⟩ => by cases h1; simpa [h] using h2⟩
  | f :: fs, gs, ids => by
    constructor
    · rintro ⟨i₁, i₂, rfl, h1, h2⟩
      obtain ⟨j₁, j₂, rfl, h3, h4⟩ := fieldsV_append.mp h2
      exact ⟨i₁ ++ j₁, j₂, by simp, ⟨i₁, j₁, rfl, h1, h3⟩, h4⟩
    · rintro ⟨_, j₂, rfl, ⟨i₁, j₁, rfl, h1, h3⟩, h4⟩
      exact ⟨i₁, j₁ ++ j₂, by simp, h1, fieldsV_append.mpr ⟨j₁, j₂, rfl, h3, h4⟩⟩

/-- Pointer fields take no footprint. -/
theorem fieldsV_links {A : List Allocation} {bs : Bytes} {lty : Bool → Ty} (hs : ∀ b, (lty b).sizeN = 8) {q : Bool → Option (Nat × Int)} :
    ∀ {L : List (Nat × Bool)} {ids : List Nat}, FieldsV A (L.map fun l => ⟨l.1, lty l.2, ptrR (q l.2)⟩) ids bs ↔
      ids = [] ∧ ∀ l ∈ L, at8 bs l.1 = optPtrBytes (q l.2)
  | [], ids => by simp [FieldsV]
  | l :: L, ids => by
    simp only [List.map_cons, FieldsV, fieldsV_links hs (L := L), ptrR, hs, List.mem_cons, forall_eq_or_imp, at8]
    constructor
    · rintro ⟨_, _, rfl, ⟨rfl, h1⟩, rfl, h2⟩; exact ⟨rfl, h1, h2⟩
    · rintro ⟨rfl, h1, h2⟩; exact ⟨[], [], rfl, ⟨rfl, h1⟩, rfl, h2⟩

namespace NodeCfg
variable {K : NodeCfg} {ss : List CellSpec} {n : Nat} {addrs : List Int}

/-- The node struct's fields, with their layout predicates. -/
def fvs (K : NodeCfg) (r : RepV) (q : Bool → Option (Nat × Int)) : List FV :=
  K.pre.map (fun l => ⟨l.1, K.lty l.2, ptrR (q l.2)⟩) ++ ⟨K.vo, K.τe, r⟩ :: K.post.map (fun l => ⟨l.1, K.lty l.2, ptrR (q l.2)⟩)

theorem structV_iff (h : K.Ok) {r : RepV} {q : Bool → Option (Nat × Int)} {A : List Allocation} {ids : List Nat} {bs : Bytes} :
    StructV K.nsz (K.fvs r q) A ids bs ↔ K.R r q A ids bs := by
  refine and_congr_right fun _ => ?_
  rw [fvs, fieldsV_append]
  simp only [FieldsV, fieldsV_links h.lsz, List.mem_append]
  constructor
  · rintro ⟨_, _, rfl, ⟨rfl, h1⟩, i₁, _, rfl, h2, rfl, h3⟩
    exact ⟨by simpa using h2, fun l hl => hl.elim (h1 l) (h3 l)⟩
  · rintro ⟨h2, h1⟩
    exact ⟨[], ids, rfl, ⟨rfl, fun l hl => h1 l (.inl hl)⟩, ids, [], by simp, h2, rfl, fun l hl => h1 l (.inr hl)⟩

/-- **A node placed**: its payload in the cells from `lo` on, its links to cells. -/
theorem placed (h : K.Ok) {w : Val BasicMemory} {lo sz : Nat} {r : RepV} (hw : PlacedAt ss n addrs K.τe w lo sz r)
    {q : Bool → Option (Nat × Int)} {lk : Bool → Val BasicMemory} (hl : ∀ b lo, PlacedAt ss n addrs (K.lty b) (lk b) lo 0 (ptrR (q b))) :
    PlacedAt ss n addrs K.ty (K.val w lk) lo sz (K.R r q) := by
  have hL : ∀ (L : List (Nat × Bool)) (lo : Nat), PlacedL ss n addrs (L.map fun l => ⟨K.lty l.2, lk l.2, 0, ptrR (q l.2)⟩) lo := by
    intro L
    induction L with
    | nil => intro; trivial
    | cons l L ih => exact fun lo => ⟨hl _ _, ih _⟩
  have ht : ∀ L : List (Nat × Bool), PPart.total (L.map fun l => ⟨K.lty l.2, lk l.2, 0, ptrR (q l.2)⟩) = 0 := by
    intro L; induction L with
    | nil => rfl
    | cons l L ih => simp only [PPart.total, List.map_cons, List.sum_cons] at ih ⊢; omega
  have := placedAt_tuple (ss := ss) (n := n) (addrs := addrs) (lo := lo) (head := headL K.nsz 8)
    (fs := K.pre.map (fun l => (l.1, ⟨K.lty l.2, lk l.2, 0, ptrR (q l.2)⟩)) ++ (K.vo, ⟨K.τe, w, sz, r⟩) ::
      K.post.map (fun l => (l.1, ⟨K.lty l.2, lk l.2, 0, ptrR (q l.2)⟩)))
    (by
      simp only [List.map_append, List.map_map, List.map_cons, Function.comp_def]
      exact placedL_append.mpr ⟨hL _ _, by rw [ht]; exact hw, hL _ _⟩)
    (by
      have := h.fits
      rw [headL_sz8 h.sz8]
      simpa only [fts, List.map_append, List.map_map, List.map_cons, Function.comp_def] using this)
  simp only [headL_sz8 h.sz8, List.map_append, List.map_map, List.map_cons, Function.comp_def] at this
  have e : PPart.total (K.pre.map (fun l => (⟨K.lty l.2, lk l.2, 0, ptrR (q l.2)⟩ : PPart)) ++ ⟨K.τe, w, sz, r⟩ ::
      K.post.map (fun l => ⟨K.lty l.2, lk l.2, 0, ptrR (q l.2)⟩)) = sz := by
    have h1 := ht K.pre; have h2 := ht K.post
    simp only [PPart.total, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega
  rw [e] at this
  exact this.congr fun A ids bs hr => (structV_iff h).mp hr

/-- **A node read back.** -/
theorem reads (h : K.Ok) {M : Machine BasicMemory} {bs : Bytes} {w : Val BasicMemory} {lk : Bool → Val BasicMemory}
    (hlen : bs.length = K.nsz) (hw : Reads M K.τe ((bs.drop K.vo).take K.τe.sizeN) w)
    (hl : ∀ l ∈ K.pre ++ K.post, Reads M (K.lty l.2) (at8 bs l.1) (lk l.2)) (hlz : ∀ b, Szd (K.lty b)) : Reads M K.ty bs (K.val w lk) := by
  refine Reads.tuple (by simp [fts]) (by rw [headL_sz8 h.sz8]; exact hlen) fun p hp => ?_
  have hlk : ∀ l ∈ K.pre ++ K.post, Szd (K.lty l.2) ∧ Reads M (K.lty l.2) ((bs.drop l.1).take (K.lty l.2).sizeN) (lk l.2) :=
    fun l hl' => ⟨hlz _, by rw [h.lsz]; exact hl l hl'⟩
  rw [fts, List.zip_append (by simp), List.zip_cons_cons, zip_map_map, zip_map_map] at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hp; exact hlk l (List.mem_append_left _ hl')
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h.szd, hw⟩
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hp; exact hlk l (List.mem_append_right _ hl')

end NodeCfg

/-! ## `RcInner<RefCell<N>>` -/

/-- `Cell<usize>`, `Cell<isize>`: an integer in two structs of one field. -/
abbrev cellTy (it : IntType) : Ty := one (one (.Int it) 8) 8

/-- `RefCell<N>` for a node struct `τ` of `m` bytes. -/
abbrev refCellTy (τ : Ty) (m : Nat) : Ty := .Tuple [(0, cellTy ⟨.Signed, 8⟩), (8, one τ m)] (headL (8 + m) 8) none

/-- `RcInner<RefCell<N>>` for a node struct `τ` of `m` bytes, `8` dividing `m`. -/
abbrev rcInnerTy (τ : Ty) (m : Nat) : Ty :=
  .Tuple [(0, cellTy ⟨.Unsigned, 8⟩), (8, cellTy ⟨.Unsigned, 8⟩), (16, refCellTy τ m)] (headL (24 + m) 8) none

/-- Its value: the counts, the borrow flag, the node. -/
abbrev rcInnerVal (s w f : Int) (v : Val BasicMemory) : Val BasicMemory :=
  .Tuple [.Tuple [.Tuple [.Int s]], .Tuple [.Tuple [.Int w]], .Tuple [.Tuple [.Tuple [.Int f]], .Tuple [v]]]

theorem rcInner_head {m : Nat} (h : m % 8 = 0) : (headL (24 + m) 8).head_size_and_align = (24 + m, 8) := headL_sz8 (by omega)
theorem refCell_head {m : Nat} (h : m % 8 = 0) : (headL (8 + m) 8).head_size_and_align = (8 + m, 8) := headL_sz8 (by omega)

theorem sizeAlign_rcInner {τ : Ty} {m : Nat} (h : m % 8 = 0) (hτ : Szd τ) (hm : τ.sizeN = m) :
    sizeAlign (rcInnerTy τ m) = .ok ((rcInnerTy τ m).sizeN, 8) ∧ (rcInnerTy τ m).sizeN = 24 + m := by
  have h1 : (rcInnerTy τ m).sizeN = 24 + m := by rw [sizeN_tuple, rcInner_head h]
  exact ⟨by rw [h1, sizeAlign_tuple, rcInner_head h], h1⟩

/-- A slice of a slice. -/
theorem slice_slice {bs : Bytes} {a b m k : Nat} (h : b + k ≤ m) : ((((bs.drop a).take m).drop b).take k) = (bs.drop (a + b)).take k := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem sizeN_one {τ : Ty} {m : Nat} (h : m % 8 = 0) : (one τ m).sizeN = m := by rw [sizeN_tuple, headL_sz8 h]

theorem at8_take {d : Bytes} (h : d.length = 24) (o : Nat) : (d.drop o).take 8 = at8 d o := rfl

/-- The configuration `Proof/LayoutRc.lean` reads a node by: offsets in the `RcInner`. -/
def NodeCfg.rc (K : NodeCfg) (no : Nat) (po : Option Nat) : RcCfg := ⟨24 + K.nsz, 24 + K.vo, K.τe.sizeN, 24 + no, po.map (24 + ·)⟩

/-- The links of `K` are `next` at `no` and `prev` (if any) at `po` (per type: `decide`). -/
structure NodeCfg.Links (K : NodeCfg) (no : Nat) (po : Option Nat) : Prop where
  next : (no, false) ∈ K.pre ++ K.post
  prev : ∀ o, po = some o → (o, true) ∈ K.pre ++ K.post
  all : ∀ l ∈ K.pre ++ K.post, l = (no, false) ∨ po = some l.1 ∧ l.2 = true

section
variable {ss : List CellSpec} {n : Nat} {addrs : List Int}

/-- The two link pointers as a function of `prev`. -/
def linkQ (nx pv : Option (Nat × Int)) : Bool → Option (Nat × Int)
  | false => nx
  | true => pv

/-- The contents of a node's cell. -/
theorem placedAt_rcInner {τ : Ty} {m : Nat} (h8 : m % 8 = 0) (hm : τ.sizeN = m) {s w : Nat} (hs : s < 18446744073709551616)
    (hw : w < 18446744073709551616) {v : Val BasicMemory} {lo sz : Nat} {r : RepV} (h : PlacedAt ss n addrs τ v lo sz r) :
    PlacedAt ss n addrs (rcInnerTy τ m) (rcInnerVal s w 0 v) lo sz fun A ids bs =>
      bs.length = 24 + m ∧ at8 bs 0 = (u64Bytes s).toList ∧ at8 bs 8 = (u64Bytes w).toList ∧ at8 bs 16 = i64Bytes 0 ∧
        r A ids ((bs.drop 24).take m) := by
  have hi : ∀ (it : IntType) (x : Int), it.can_represent x = true → it.size = 8 → ∀ lo,
      PlacedAt ss n addrs (cellTy it) (.Tuple [.Tuple [.Int x]]) lo 0 (fun A => Rep.int it A x) := fun it x hx h8 lo =>
    placedAt_one rfl (sizeN_one rfl) (placedAt_one rfl (by rw [sizeN_int, h8]) (placedAt_int hx))
  have hu : ∀ x : Nat, x < 18446744073709551616 → (⟨.Unsigned, 8⟩ : IntType).can_represent x = true := fun x hx => by
    simp [IntType.can_represent, Int.inBounds_eq_fast, Int.inBoundsFast, Size.pow2Bits_eq, Size.bits]; omega
  have hv := placedAt_one h8 hm h
  have hr := placedAt_tuple (fs := [(0, ⟨_, _, 0, _⟩), (8, ⟨_, _, sz, _⟩)]) (head := headL (8 + m) 8)
    ⟨hi ⟨.Signed, 8⟩ 0 (by decide) rfl lo, hv, trivial⟩
    (by rw [refCell_head h8]; simp [FieldsOk, Disj, sizeN_one h8, sizeN_one (m := 8) rfl])
  have hn := placedAt_tuple (fs := [(0, ⟨_, _, 0, _⟩), (8, ⟨_, _, 0, _⟩), (16, ⟨refCellTy τ m, _, _, _⟩)]) (head := headL (24 + m) 8)
    ⟨hi ⟨.Unsigned, 8⟩ s (hu s hs) rfl lo, hi ⟨.Unsigned, 8⟩ w (hu w hw) rfl _, hr, trivial⟩
    (by
      have e1 : ∀ it, (cellTy it).sizeN = 8 := fun _ => sizeN_one rfl
      have e2 : (refCellTy τ m).sizeN = 8 + m := by rw [sizeN_tuple, refCell_head h8]
      rw [rcInner_head h8]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, e1, e2]; show (0 : Nat) + 8 ≤ 24 + m ∧ (8 : Nat) + 8 ≤ 24 + m ∧ (16 : Nat) + (8 + m) ≤ 24 + m; omega
      · simp only [List.map_cons, List.map_nil, List.pairwise_cons, Disj, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, e1,
          List.Pairwise.nil]; simp)
  simp only [rcInner_head h8, refCell_head h8, List.map_cons, List.map_nil] at hn
  have e : PPart.total [⟨cellTy ⟨.Unsigned, 8⟩, .Tuple [.Tuple [.Int s]], 0, fun A => Rep.int ⟨.Unsigned, 8⟩ A (s : Int)⟩,
    ⟨cellTy ⟨.Unsigned, 8⟩, .Tuple [.Tuple [.Int w]], 0, fun A => Rep.int ⟨.Unsigned, 8⟩ A (w : Int)⟩,
    ⟨refCellTy τ m, .Tuple [.Tuple [.Tuple [.Int 0]], .Tuple [v]], PPart.total [⟨cellTy ⟨.Signed, 8⟩, .Tuple [.Tuple [.Int 0]], 0,
      fun A => Rep.int ⟨.Signed, 8⟩ A 0⟩, ⟨one τ m, .Tuple [v], sz, r⟩], r⟩] = sz := by simp [PPart.total]
  simp only [PPart.total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero] at hn e
  refine hn.congr ?_
  rintro A ids bs ⟨hl, _, _, rfl, ⟨rfl, h1⟩, _, _, rfl, ⟨rfl, h2⟩, _, _, rfl, ⟨hl', _, _, rfl, ⟨rfl, h3⟩, _, _, rfl, h4, rfl⟩, rfl⟩
  simp only [sizeN_one (m := 8) rfl, sizeN_one h8, sizeN_tuple, refCell_head h8] at h1 h2 h3 h4
  rw [encodeInt_u64 (by omega) (by omega)] at h1 h2
  rw [encodeInt_i64 (by decide)] at h3
  simp only [Except.ok.injEq] at h1 h2 h3
  rw [slice_slice (by omega)] at h3 h4
  exact ⟨hl, h1.symm, h2.symm, h3.symm, by simpa using h4⟩

end

/-- **What the links say, the other way round**: `RcNode`'s node offsets. -/
theorem NodeCfg.Links.iff {K : NodeCfg} {no : Nat} {po : Option Nat} (h : K.Links no po) {bs : Bytes} {nx pv : Option (Nat × Int)} :
    (∀ l ∈ K.pre ++ K.post, at8 bs l.1 = optPtrBytes (linkQ nx pv l.2)) ↔
      at8 bs no = optPtrBytes nx ∧ ∀ o, po = some o → at8 bs o = optPtrBytes pv := by
  constructor
  · exact fun hl => ⟨hl _ h.next, fun o ho => hl _ (h.prev o ho)⟩
  · rintro ⟨h1, h2⟩ ⟨o, b⟩ hl
    rcases h.all _ hl with e | ⟨e, e'⟩
    · cases e; exact h1
    · simp only at e e'; subst e'; exact h2 o e

section
variable {ss : List CellSpec} {n : Nat} {addrs : List Int}

/-- `RcNode` from the bytes of the parts. -/
theorem rcNode_iff {α : Type} {rep : Rep α} {K : NodeCfg} (hK : K.Ok) {no : Nat} {po : Option Nat} (hl : K.Links no po) {A : List Allocation}
    {k : Nat} {a : Int} {s : RcState} {x : α} {nx pv : Option (Nat × Int)} {ids : List Nat} :
    RcNode (K.rc no po) rep A k a s x nx pv ids ↔ ∃ d : Bytes, A[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ BoxAddr a (24 + K.nsz) ∧
      d.length = 24 + K.nsz ∧ at8 d 0 = (u64Bytes s.strong).toList ∧ at8 d 8 = (u64Bytes s.weak).toList ∧ at8 d 16 = i64Bytes s.flag ∧
        K.R (fun A => rep A x) (linkQ nx pv) A ids ((d.drop 24).take K.nsz) := by
  have hno := hK.link_le hl.next
  have key : ∀ d : Bytes, d.length = 24 + K.nsz → ((rep A x ids ((d.drop (24 + K.vo)).take K.τe.sizeN) ∧ at8 d (24 + no) = optPtrBytes nx ∧
      ∀ o, po.map (24 + ·) = some o → at8 d o = optPtrBytes pv) ↔ K.R (fun A => rep A x) (linkQ nx pv) A ids ((d.drop 24).take K.nsz)) := by
    intro d hd
    have e : ∀ o, o + 8 ≤ K.nsz → at8 ((d.drop 24).take K.nsz) o = at8 d (24 + o) := fun o ho => slice_slice ho
    simp only [NodeCfg.R, slice_slice hK.vo_le, hl.iff, e no hno]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by simp [hd], h1, h2, fun o ho => ?_⟩
      rw [e o (hK.link_le (hl.prev o ho))]; exact h3 _ (by rw [ho]; rfl)
    · rintro ⟨-, h1, h2, h3⟩
      refine ⟨h1, h2, fun o ho => ?_⟩
      obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp ho
      rw [← e o' (hK.link_le (hl.prev o' ho'))]; exact h3 o' ho'
  constructor
  · rintro ⟨d, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨d, h0, h1, h2, h3, h4, h5, (key d h2).mp ⟨h6, h7, h8⟩⟩
  · rintro ⟨d, h0, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨h6, h7, h8⟩ := (key d h2).mpr h6
    exact ⟨d, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **A shared node's cell**, filled: an `RcNode`, its payload in the cells from `lo` on. -/
theorem rcNode_placed {α : Type} {rep : Rep α} {K : NodeCfg} (hK : K.Ok) {no : Nat} {po : Option Nat} (hl : K.Links no po) (ha : AddrsOk ss addrs) {c : Nat}
    {f : List TP → Val BasicMemory} (hc : ss[c]? = some (.any .Heap (rcInnerTy K.ty K.nsz) f)) {s w : Nat} (hs : s < 18446744073709551616)
    (hw : w < 18446744073709551616) {x : α} {nx pv : Option (Nat × Int)} {v : Val BasicMemory} {lo sz : Nat}
    (hf : f (cellPtrs n addrs) = rcInnerVal s w 0 v) (h : PlacedAt ss n addrs K.ty v lo sz (K.R (fun A => rep A x) (linkQ nx pv)))
    {A : List Allocation} (hA : CellsHere ss n addrs A) :
    ∃ ids, RcNode (K.rc no po) rep A (cellNode n addrs c).1 (cellNode n addrs c).2 ⟨s, w, 0⟩ x nx pv ids ∧ InR ids (n + lo) sz := by
  have hty : K.ty.sizeN = K.nsz := by rw [sizeN_tuple, headL_sz8 hK.sz8]
  obtain ⟨hsa, hsz⟩ := sizeAlign_rcInner hK.sz8 (τ := K.ty) rfl hty
  obtain ⟨-, hadr, -⟩ := cell_addr (n := n) ha ⟨f, hc⟩ hsa
  obtain ⟨bs, h1, h2, -, h4⟩ := placedAt_rcInner hK.sz8 hty hs hw h
  obtain ⟨ids, ⟨g1, g2, g3, g4, g5⟩, hi⟩ := h4 A hA
  have hlt : c < addrs.length := by rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1
  have hcell := hA c _ _ hc (List.getElem?_eq_getElem hlt)
  simp only [CellSpec.cell, CellSpec.val, encBytes, hf, h1, (cellSize_of hsa).2] at hcell
  have e : addrs.getD c 0 = addrs[c] := by simp [List.getD, List.getElem?_eq_getElem hlt]
  refine ⟨ids, (rcNode_iff hK hl).mpr ⟨bs, ?_, ?_, g1, g2, g3, g4, g5⟩, hi⟩
  · simp only [cellNode, e]; exact hcell
  · rw [← hsz]; exact ⟨hadr.2.1, hadr.1, hadr.2.2⟩

end

/-! ## Chains: consecutive cells, filled after they all exist -/

/-- The nodes in the `m` cells from `c` on. -/
def cellNodes (n : Nat) (addrs : List Int) (c m : Nat) : List (Nat × Int) := (List.range' c m).map (cellNode n addrs)

/-- The number of payload cells of nodes `xs` (value, number of payload cells). -/
def paySize {α : Type} (xs : List (α × Nat)) : Nat := (xs.map (·.2)).sum

/-- `P` holds of every node: `P c x nx pv lo sz` for the node in cell `c` holding `x`, its `next` and `prev` the cells `nx`
and `pv`, its payload in the `sz` cells from `lo`. The nodes `xs` are in consecutive cells from `c` on, their payloads one
after the other from `lo` on; the last node's `next` is `q`, the first one's `prev` is `pv`. -/
def NodesAt {α : Type} (P : Nat → α → Option Nat → Option Nat → Nat → Nat → Prop) (q : Option Nat) :
    List (α × Nat) → Nat → Nat → Option Nat → Prop
  | [], _, _, _ => True
  | x :: xs, c, lo, pv => P c x.1 (if xs.isEmpty then q else some (c + 1)) pv lo x.2 ∧ NodesAt P q xs (c + 1) (lo + x.2) (some c)

theorem NodesAt.mono {α : Type} {P P' : Nat → α → Option Nat → Option Nat → Nat → Nat → Prop} {q : Option Nat}
    (hP : ∀ c x nx pv lo sz, P c x nx pv lo sz → P' c x nx pv lo sz) :
    ∀ {xs : List (α × Nat)} {c lo : Nat} {pv : Option Nat}, NodesAt P q xs c lo pv → NodesAt P' q xs c lo pv
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, _, ⟨h, hs⟩ => ⟨hP _ _ _ _ _ _ h, NodesAt.mono hP hs⟩

/-- **A segment of shared nodes**, from its nodes. -/
theorem seg_of_nodes {α : Type} {cfg : RcCfg} {rep : Rep α} {A : List Allocation} {n : Nat} {addrs : List Int} {st : Nat → RcState} {q : Option Nat} :
    ∀ {xs : List (α × Nat)} {c lo : Nat} {pv : Option Nat}, c + xs.length ≤ lo →
    NodesAt (fun c x nx pv lo sz => ∃ ids, RcNode cfg rep A (cellNode n addrs c).1 (cellNode n addrs c).2 (st (n + c)) x
      (nx.map (cellNode n addrs)) (pv.map (cellNode n addrs)) ids ∧ InR ids (n + lo) sz) q xs c lo pv →
    ∃ ids, Seg cfg rep A st (pv.map (cellNode n addrs)) (cellNodes n addrs c xs.length) (xs.map (·.1)) (q.map (cellNode n addrs)) ids ∧
      ids.Nodup ∧ ∀ k ∈ ids, n + c ≤ k ∧ k < n + c + xs.length ∨ n + lo ≤ k ∧ k < n + lo + paySize xs
  | [], c, lo, pv, _, _ => ⟨[], rfl, List.nodup_nil, by simp⟩
  | x :: xs, c, lo, pv, hlo, ⟨⟨i₀, h1, h2⟩, hs⟩ => by
    simp only [List.length_cons] at hlo
    obtain ⟨i₁, g1, g2, g3⟩ := seg_of_nodes (by omega) hs
    have e : (if xs.isEmpty then q else some (c + 1)).map (cellNode n addrs) =
        headOr (cellNodes n addrs (c + 1) xs.length) (q.map (cellNode n addrs)) := by
      cases xs with
      | nil => rfl
      | cons y ys => simp [cellNodes, List.range'_succ, headOr]
    refine ⟨(n + c) :: (i₀ ++ i₁), ?_, ?_, ?_⟩
    · simp only [List.length_cons, cellNodes, List.range'_succ, List.map_cons]
      exact ⟨i₀, i₁, rfl, by rw [e] at h1; exact h1, g1⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨h2.1, g2, fun a ha b hb hab => ?_⟩⟩
      · rcases List.mem_append.mp h with h | h
        · have := h2.2 _ h; omega
        · rcases g3 _ h with h | h <;> omega
      · subst hab
        have := h2.2 _ ha
        rcases g3 _ hb with h | h <;> omega
    · intro k hk
      simp only [paySize, List.map_cons, List.sum_cons, List.length_cons] at g3 ⊢
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · rcases List.mem_append.mp hk with hk | hk
        · have := h2.2 _ hk; omega
        · rcases g3 _ hk with h | h <;> omega

theorem cellNodes_map_fst (n : Nat) (addrs : List Int) (c m : Nat) : (cellNodes n addrs c m).map (·.1) = (List.range' c m).map (n + ·) := by
  simp [cellNodes, cellNode, Function.comp_def]

theorem cellNodes_nodup (n : Nat) (addrs : List Int) (c m : Nat) : ((cellNodes n addrs c m).map (·.1)).Nodup := by
  rw [cellNodes_map_fst]
  exact (List.nodup_range' (step := 1)).map fun a b h => Nat.add_left_cancel h

theorem cellNodes_head (n : Nat) (addrs : List Int) (c m : Nat) :
    (cellNodes n addrs c m).head? = (if m = 0 then none else some c).map (cellNode n addrs) := by
  cases m <;> simp [cellNodes, List.range'_succ]

theorem cellNodes_last (n : Nat) (addrs : List Int) (c m : Nat) :
    (cellNodes n addrs c m).getLast? = (if m = 0 then none else some (c + m - 1)).map (cellNode n addrs) := by
  cases m with
  | zero => rfl
  | succ m => simp [cellNodes, List.getLast?_range']

theorem cellNodes_get (n : Nat) (addrs : List Int) (c m i : Nat) (h : i < m) : (cellNodes n addrs c m)[i]? = some (cellNode n addrs (c + i)) := by
  simp [cellNodes, h]

/-- The cells the links of `m` nodes from cell `c` on name, the last one's `next` being `q`. -/
def linkCells (c m : Nat) (q : Option Nat) : List Nat := (List.range' c m).tail ++ q.toList

/-- The cells their `prev`s name, the first one's being `pv`. -/
def prevCells (c m : Nat) (pv : Option Nat) : List Nat := pv.toList ++ (List.range' c m).dropLast

theorem linkTargets_cells (n : Nat) (addrs : List Int) (c m : Nat) (q : Option Nat) :
    linkTargets (cellNodes n addrs c m) (q.map (cellNode n addrs)) = (linkCells c m q).map (n + ·) := by
  cases q <;> cases m <;> simp [linkTargets, linkCells, cellNodes, List.range'_succ, cellNode, Function.comp_def]

theorem prevTargets_cells (cfg : RcCfg) (h : cfg.prevOff.isSome) (n : Nat) (addrs : List Int) (c m : Nat) (pv : Option Nat) :
    prevTargets cfg (cellNodes n addrs c m) (pv.map (cellNode n addrs)) = (prevCells c m pv).map (n + ·) := by
  cases pv <;> simp [prevTargets, h, prevCells, cellNodes, List.map_dropLast, cellNode, Function.comp_def]

/-- A node's counts, from the handles `S` (`Rc`) and `W` (`Weak`) of the cells. -/
def cellState (S W : List Nat) (c : Nat) : RcState := ⟨S.count c, W.count c + 1, 0⟩

/-- **A chain of shared nodes, placed**: the nodes `xs` in the cells from `c`, with the counts of the handles `S` and `W`
(their own links and the handles `ext` held elsewhere). -/
theorem chain_of_nodes {α : Type} {cfg : RcCfg} {rep : Rep α} {A : List Allocation} {n : Nat} {addrs : List Int} {S W ext : List Nat}
    {xs : List (α × Nat)} {c lo : Nat} (circ : Bool) (hlo : c + xs.length ≤ lo) {q pv : Option Nat}
    (hq : q = if circ && !xs.isEmpty then some c else none) (hpv : pv = if circ && !xs.isEmpty then some (c + xs.length - 1) else none)
    (hS : ∀ i, c ≤ i → i < c + xs.length → S.count i = (linkCells c xs.length q ++ ext).count i)
    (hW : ∀ i, c ≤ i → i < c + xs.length → W.count i = if cfg.prevOff.isSome then (prevCells c xs.length pv).count i else 0)
    (h : NodesAt (fun c x nx pv lo sz => ∃ ids, RcNode cfg rep A (cellNode n addrs c).1 (cellNode n addrs c).2 (cellState S W c) x
      (nx.map (cellNode n addrs)) (pv.map (cellNode n addrs)) ids ∧ InR ids (n + lo) sz) q xs c lo pv) :
    ∃ ids, RcChainAt cfg rep A circ (cellNodes n addrs c xs.length) (xs.map (·.1)) (ext.map (n + ·)) ids ∧
      ids.Nodup ∧ ∀ k ∈ ids, n + c ≤ k ∧ k < n + c + xs.length ∨ n + lo ≤ k ∧ k < n + lo + paySize xs := by
  obtain ⟨ids, h1, h2, h3⟩ := seg_of_nodes (st := fun k => cellState S W (k - n)) hlo
    (h.mono fun c x nx pv lo sz ⟨ids, h1, h2⟩ => ⟨ids, by rw [Nat.add_sub_cancel_left]; exact h1, h2⟩)
  have e1 : (if circ then (cellNodes n addrs c xs.length).head? else none) = q.map (cellNode n addrs) := by
    rw [hq, cellNodes_head]; cases circ <;> cases xs <;> simp
  have e2 : (if circ then (cellNodes n addrs c xs.length).getLast? else none) = pv.map (cellNode n addrs) := by
    rw [hpv, cellNodes_last]; cases circ <;> cases xs <;> simp
  have hinj : Function.Injective (n + · : Nat → Nat) := fun a b h => Nat.add_left_cancel h
  refine ⟨ids, ⟨fun k => cellState S W (k - n), cellNodes_nodup .., by rw [e1, e2]; exact h1, ?_⟩, h2, h3⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi
  simp only [cellNode, Nat.add_sub_cancel_left, cellState, Nat.one_mul] at hj ⊢
  rw [e1, e2, linkTargets_cells, ← List.map_append, List.count_map_of_injective _ _ hinj, hS _ (by omega) (by omega), hW _ (by omega) (by omega)]
  cases hp : cfg.prevOff.isSome with
  | true => rw [prevTargets_cells cfg hp, List.count_map_of_injective _ _ hinj]; rfl
  | false => simp [prevTargets, hp]

/-! ## Holders: values whose pointers name a chain's cells -/

/-- **A value whose pointers name nodes placed in the cells from `lo` on**: the value takes no cell of its own (`h`), and
the nodes satisfy `P`. -/
theorem PlacedAt.holding {ss : List CellSpec} {n : Nat} {addrs : List Int} {τ : Ty} {w : Val BasicMemory} {lo sz : Nat} {B : Bytes → Prop}
    {P : List Allocation → List Nat → Prop} {lo' : Nat} (h : PlacedAt ss n addrs τ w lo' 0 fun _ ids bs => ids = [] ∧ B bs)
    (hP : ∀ A, CellsHere ss n addrs A → ∃ ids, P A ids ∧ InR ids (n + lo) sz) :
    PlacedAt ss n addrs τ w lo sz fun A ids bs => B bs ∧ P A ids := by
  obtain ⟨bs, h1, h2, h3, h4⟩ := h
  refine ⟨bs, h1, h2, h3, fun A hA => ?_⟩
  obtain ⟨ids, p1, p2⟩ := hP A hA
  obtain ⟨_, ⟨_, hB⟩, _⟩ := h4 A hA
  exact ⟨ids, ⟨hB, p1⟩, p2⟩

/-- A value's predicate that takes no footprint, at any cell. -/
theorem PlacedAt.at_zero {ss : List CellSpec} {n : Nat} {addrs : List Int} {τ : Ty} {w : Val BasicMemory} {lo lo' : Nat} {r : RepV}
    (h : PlacedAt ss n addrs τ w lo 0 r) : PlacedAt ss n addrs τ w lo' 0 r := by
  obtain ⟨bs, h1, h2, h3, h4⟩ := h
  refine ⟨bs, h1, h2, h3, fun A hA => ?_⟩
  obtain ⟨ids, p1, p2⟩ := h4 A hA
  have : ids = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by have := p2.2 k hk; omega
  subst this
  exact ⟨[], p1, List.nodup_nil, by simp⟩

/-- **A struct whose parts take no cell** (pointers to nodes, integers): its bytes, field by field. -/
theorem placedAt_flat {ss : List CellSpec} {n : Nat} {addrs : List Int} {sz lo : Nat} (h8 : sz % 8 = 0) {fs : List (Nat × Ty × Val BasicMemory × (Bytes → Prop))}
    (hok : FieldsOk sz (fs.map fun f => (f.1, f.2.1)))
    (h : ∀ f ∈ fs, PlacedAt ss n addrs f.2.1 f.2.2.1 0 0 fun _ ids bs => ids = [] ∧ f.2.2.2 bs) :
    PlacedAt ss n addrs (.Tuple (fs.map fun f => (f.1, f.2.1)) (headL sz 8) none) (.Tuple (fs.map (·.2.2.1))) lo 0
      fun _ ids bs => ids = [] ∧ bs.length = sz ∧ ∀ f ∈ fs, f.2.2.2 ((bs.drop f.1).take f.2.1.sizeN) := by
  have hL : ∀ (L : List (Nat × Ty × Val BasicMemory × (Bytes → Prop))) (lo : Nat), (∀ f ∈ L, f ∈ fs) →
      PlacedL ss n addrs (L.map fun f => ⟨f.2.1, f.2.2.1, 0, fun _ ids bs => ids = [] ∧ f.2.2.2 bs⟩) lo := by
    intro L
    induction L with
    | nil => intro _ _; trivial
    | cons f L ih => exact fun lo hm => ⟨(h f (hm f List.mem_cons_self)).at_zero, ih _ fun g hg => hm g (List.mem_cons_of_mem _ hg)⟩
  have ht : ∀ L : List (Nat × Ty × Val BasicMemory × (Bytes → Prop)),
      PPart.total (L.map fun f => ⟨f.2.1, f.2.2.1, 0, fun _ ids bs => ids = [] ∧ f.2.2.2 bs⟩) = 0 := by
    intro L; induction L with
    | nil => rfl
    | cons l L ih => simp only [PPart.total, List.map_cons, List.sum_cons] at ih ⊢; omega
  have := placedAt_tuple (ss := ss) (n := n) (addrs := addrs) (lo := lo) (head := headL sz 8)
    (fs := fs.map fun f => (f.1, ⟨f.2.1, f.2.2.1, 0, fun _ ids bs => ids = [] ∧ f.2.2.2 bs⟩))
    (by rw [List.map_map]; exact hL fs lo fun _ h => h)
    (by rw [headL_sz8 h8]; simpa only [List.map_map, Function.comp_def] using hok)
  simp only [headL_sz8 h8, List.map_map, Function.comp_def] at this
  rw [ht] at this
  refine this.congr ?_
  rintro A ids bs ⟨hl, hf⟩
  obtain ⟨L, hL, rfl, ha⟩ := hf.parts
  have hall : ∀ e ∈ L, e.2 = [] := fun e he => by
    have : e.1 ∈ L.map (·.1) := List.mem_map_of_mem he
    rw [hL] at this
    obtain ⟨f, _, hf⟩ := List.mem_map.mp this
    have h1 := ha e he; rw [← hf] at h1; exact h1.1
  refine ⟨by rw [List.flatten_eq_nil_iff]; intro l hl; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl; exact hall e he, hl, fun f hf => ?_⟩
  have : (⟨f.1, f.2.1, fun _ ids bs => ids = [] ∧ f.2.2.2 bs⟩ : FV) ∈ L.map (·.1) := by
    rw [hL]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨e, he, hfe⟩ := List.mem_map.mp this
  have h1 := ha e he; rw [hfe] at h1; exact h1.2

/-! ## Reading nodes back -/

/-- The pointer to a node. -/
def nodePtr (k : Nat × Int) : TP := ⟨k.2, some (⟨k.1⟩, ())⟩

/-- **An `RcInner` read back.** -/
theorem reads_rcInner {M : Machine BasicMemory} {τ : Ty} {m : Nat} (h8 : m % 8 = 0) (hz : Szd τ) (hm : τ.sizeN = m) {d : Bytes} (hd : d.length = 24 + m)
    {s w : Nat} {f : Int} (h0 : at8 d 0 = (u64Bytes s).toList) (h1 : at8 d 8 = (u64Bytes w).toList) (h2 : at8 d 16 = i64Bytes f)
    {v : Val BasicMemory} (hv : Reads M τ ((d.drop 24).take m) v) :
    ∃ s' w' f', Reads M (rcInnerTy τ m) d (rcInnerVal s' w' f' v) := by
  obtain ⟨s', hs⟩ := reads_u64Bytes M s
  obtain ⟨w', hw⟩ := reads_u64Bytes M w
  obtain ⟨f', hf⟩ := reads_i64Bytes M f
  have hc : ∀ {it : IntType} {bs : Bytes} {x : Int}, it.size = 8 → Reads M (.Int it) bs (.Int x) → Reads M (cellTy it) bs (.Tuple [.Tuple [.Int x]]) :=
    fun {it _ _} h h' => reads_one rfl (sizeN_one rfl) rfl (reads_one rfl (by rw [sizeN_int, h]) rfl h')
  have e1 : ∀ it, (cellTy it).sizeN = 8 := fun _ => sizeN_one rfl
  have e2 : (refCellTy τ m).sizeN = 8 + m := by rw [sizeN_tuple, refCell_head h8]
  refine ⟨s', w', f', Reads.tuple rfl (by rw [rcInner_head h8]; exact hd) ?_⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, e1, e2]
  refine ⟨⟨rfl, hc rfl (by rw [← h0] at hs; exact hs)⟩, ⟨rfl, hc rfl (by rw [← h1] at hw; exact hw)⟩, rfl, Reads.tuple rfl (by rw [refCell_head h8]; simp [hd]; omega) ?_⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, e1, sizeN_one h8]
  refine ⟨⟨rfl, hc rfl ?_⟩, rfl, reads_one h8 hm hz ?_⟩
  · rw [slice_slice (by omega)]; rw [← h2] at hf; exact hf
  · rw [slice_slice (by omega)]; exact hv

/-- **A shared node read back**: the machine's value of its allocation, from its payload `v` and its links. -/
theorem rcNode_reads {α : Type} {rep : Rep α} {K : NodeCfg} (hK : K.Ok) {no : Nat} {po : Option Nat} (hl : K.Links no po) {M : Machine BasicMemory}
    {al : Nat} {mk : Bool → Option TP → Val BasicMemory} (ht : ∀ b, OptTy (24 + K.nsz) al (K.lty b) (mk b)) {k : Nat} {a : Int} {s : RcState} {x : α}
    {nx pv : Option (Nat × Int)} {ids : List Nat} (h : RcNode (K.rc no po) rep M.mem.memory.allocations.arr.toList k a s x nx pv ids)
    (hq : ∀ b p, linkQ nx pv b = some p → (b = true → po.isSome) → AddrAt (24 + K.nsz) al p.2 ∧ Target M (24 + K.nsz) al p.1 p.2) (o : Oracle) :
    ∃ bs, rep M.mem.memory.allocations.arr.toList x ids bs ∧ ∀ v, Reads M K.τe bs v →
      ∃ s' w' f', read M o (nodePtr (k, a)) (rcInnerTy K.ty K.nsz) =
        .ok (rcInnerVal s' w' f' (K.val v fun b => mk b ((linkQ nx pv b).map nodePtr))) := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (rcNode_iff hK hl).mp h
  refine ⟨_, h7, fun v hv => ?_⟩
  have hty : K.ty.sizeN = K.nsz := by rw [sizeN_tuple, headL_sz8 hK.sz8]
  have hlk : ∀ l ∈ K.pre ++ K.post, Reads M (K.lty l.2) (at8 ((d.drop 24).take K.nsz) l.1) (mk l.2 ((linkQ nx pv l.2).map nodePtr)) := by
    intro l hm
    rw [h8 l hm]
    cases hb : linkQ nx pv l.2 with
    | none => exact (ht _).reads_none M
    | some p =>
      obtain ⟨g1, g2⟩ := hq _ p hb fun hb' => by
        rcases hl.all l hm with e | ⟨e, -⟩
        · rw [e] at hb'; cases hb'
        · rw [e]; rfl
      exact (ht _).reads_some M p.1 p.2 g1 g2
  have hn := NodeCfg.reads (w := v) (lk := fun b => mk b ((linkQ nx pv b).map nodePtr)) hK h6 hv hlk fun b => (ht b).szd
  obtain ⟨s', w', f', hr⟩ := reads_rcInner hK.sz8 rfl hty h2 h3 h4 h5 hn
  obtain ⟨hsa, -⟩ := sizeAlign_rcInner hK.sz8 (τ := K.ty) rfl hty
  exact ⟨s', w', f', hr.read hsa o (rest := []) (alloc := ⟨d.toArray, a, 8, .Heap, true, ()⟩) (by simpa using h0) rfl h1.1 (by simp)⟩

end MiniRust.Entry
