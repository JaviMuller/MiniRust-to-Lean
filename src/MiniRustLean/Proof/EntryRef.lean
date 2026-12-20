import MiniRustLean.Proof.EntryOwned

/-!
# Reading through a reference

A reference points anywhere into an allocation (`Rep.ref`): `Reads.ptrAt`, the pointer is well-formed, and `Reads.readAt`, the value
behind it is read; `Reads.ref`, both from `Rep.ref`.
-/

namespace MiniRust
namespace Entry

/-- **A reference to `sz` bytes at offset `off`** of a live allocation. -/
theorem Reads.ptrAt {M : Machine BasicMemory} {p : PtrType} {sz al : Nat} (hp : SafePtr p sz al) {k off : Nat}
    {a : Int} {alloc : Allocation} (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (haddr : alloc.addr = a) (hsz : off + sz ≤ alloc.size) (hal : (a + off) % al = 0) (h0 : 0 < a)
    (h1 : a + off < 18446744073709551616) (hsz2 : sz < 9223372036854775808) :
    Reads M (.Ptr p) (ptrBytes k (a + off)) (.Ptr ⟨⟨a + off, some (⟨k⟩, ())⟩, none⟩) := by
  have hmk := hp.meta_kind
  refine ⟨?_, ?_, ?_⟩
  · simp [Ty.sizeN, Ty.layout, hmk, LayoutStrategy.size?, length_ptrBytes]; rfl
  · have hd := (decode_ptr_of_encode (encode_ptr_bytes (k := k) (by omega) h1)).1
    simp only [Ty.decode, decodePtr, PtrType.as_wide_pair, hmk, hd, bind, Except.bind]; rfl
  · obtain ⟨pt, hp, hl, hinh⟩ := hp
    have hb1 : Int.inBounds (a + off) Signedness.Unsigned T.PTR_SIZE = true := by
      rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
      simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    have hb2 : Int.inBounds (sz : Int) Signedness.Signed T.PTR_SIZE = true := by
      rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
      simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
      simp; exact hsz2
    have ha0 : a + off ≠ 0 := by omega
    have hal' : Align.isAligned al (a + off) = true := by simp [Align.isAligned, hal]
    have hlt : ¬ ((alloc.size : Nat) : Int) < (off : Int) + sz := by omega
    rcases hp with rfl | ⟨_, rfl⟩ <;>
    · simp [Machine.check_value, ensureElseUB, Machine.check_ptr,
        Machine.check_ptr_metadata, PtrType.meta_kind, hl, hinh, LayoutStrategy.meta_kind, Machine.compute_size,
        Machine.compute_align, Machine.compute_size_and_align, basicMemory_dereferenceable, BasicMemory.check_ptr,
        hk, hlive, haddr, hal', ConcurrentMemory.dereferenceable, hb1, hb2, ha0, hlt]
      by_cases h : sz = 0 <;> simp [h] <;> rfl

theorem extract_mid {α : Type} (pre bs rest : List α) : (pre ++ bs ++ rest).toArray.extract pre.length (pre.length + bs.length) = bs.toArray := by
  simp [List.extract_toArray, List.extract_eq_drop_take]

/-- **Reading memory at an offset**: the value `w` of the `τ.sizeN` bytes at `off` in a live allocation. -/
theorem Reads.readAt {M : Machine BasicMemory} {τ : Ty} {pre bs rest : Bytes} {w : Val BasicMemory} (h : Reads M τ bs w)
    {al : Nat} (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (o : Oracle) {k : Nat} {alloc : Allocation}
    (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true) (hal : (alloc.addr + pre.length) % al = 0)
    (hd : alloc.data = (pre ++ bs ++ rest).toArray) : Entry.read M o ⟨alloc.addr + pre.length, some (⟨k⟩, ())⟩ τ = .ok w := by
  obtain ⟨hlen, hdec, hcv⟩ := h
  simp only [Entry.read, hsa, bind, Except.bind]
  show ((Machine.typed_load _ _ _ _).run' o M).1 = _
  have hes := expectSize_of_sizeAlign hsa "the callers ensure `ty` is sized"
  have hsize : ((alloc.size : Nat) : Int) = (pre.length : Int) + τ.sizeN + rest.length := by
    simp [Allocation.size, hd, hlen, Int.add_assoc]
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = .ok x := fun _ => rfl
  have hal' : Align.isAligned al (alloc.addr + pre.length) = true := by simp [Align.isAligned, hal]
  simp only [Machine.typed_load, MachineM.run'_bind, MachineM.run'_liftResult, hes,
    MachineM.bindK_ok, Machine.run'_memLoad, basicMemory_load, BasicMemory.load, hal',
    Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind, BasicMemory.check_ptr]
  have hcv' : ∀ m' : Machine BasicMemory, m'.prog = M.prog → m'.vtable_ptrs = M.vtable_ptrs →
      m'.mem.memory = M.mem.memory → m'.check_value w τ = .ok () := fun m' h1 h2 h3 => by
    rw [check_value_congr M m' h1 h2 (by rw [h3]), hcv]
  by_cases hs0 : τ.sizeN = 0
  · rw [hs0] at hlen
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hbs
    simp only [hs0, MemM.run'_get, MachineM.bindK_ok, ite_true, hpure, MemM.run'_pure,
      MemM.run'_ofResult, MachineM.mapK, hdec]
    simp only [MachineM.run'_bind, MachineM.run'_get, MachineM.bindK_ok, MachineM.run'_liftResult]
    rw [hcv'] <;> rfl
  · have hlt : ¬ ((alloc.size : Nat) : Int) < (pre.length : Int) + (τ.sizeN : Int) := by rw [hsize]; omega
    have h00 : ¬ ((pre.length : Int) < 0) := by omega
    simp only [MemM.run'_get, MachineM.bindK_ok, hs0, ite_false, hk, hlive, Bool.not_true,
      Bool.false_eq_true, add_sub_cancel_left, hlt, h00, decide_false,
      gt_iff_lt, Bool.or_self, MemM.run'_ofResult, Int.toNat_natCast, MachineM.mapK]
    simp only [hpure, MachineM.bindK_ok, MemM.run'_get, hk, MemM.run'_ofResult, MemM.run'_modify,
      MemM.run'_pure, MemM.run'_bind, hd]
    have hext : (pre ++ bs ++ rest).toArray.extract pre.length (pre.length + τ.sizeN) = bs.toArray := by
      rw [← hlen]; exact extract_mid pre bs rest
    simp only [hext, List.toList_toArray, hdec]
    have hself : { alloc with data := (pre ++ bs ++ rest).toArray } = alloc := by rw [← hd]
    simp only [hself, AllocList.set_self _ _ _ hk, MachineM.bindK_ok, MachineM.run'_bind,
      MachineM.run'_get, MachineM.run'_liftResult]
    rw [hcv'] <;> rfl

/-- **A reference, read**: the pointer, and the value `w` behind it (`τ`), whose bytes satisfy `r`. -/
theorem Reads.ref {M : Machine BasicMemory} {p : PtrType} {τ : Ty} {al : Nat} (hp : SafePtr p τ.sizeN al)
    (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (hsz : τ.sizeN < 9223372036854775808) {r : RepV} {ids : List Nat} {bs : Bytes}
    (h : Rep.ref τ.sizeN al evalR M.mem.memory.allocations.arr.toList r ids bs) :
    ∃ (k : Nat) (a : Int) (i : List Nat) (ds : Bytes), ids = k :: i ∧ bs = ptrBytes k a ∧ Reads M (.Ptr p) bs (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩) ∧
      r M.mem.memory.allocations.arr.toList i ds ∧ ds.length = τ.sizeN ∧
      ∀ w, Reads M τ ds w → ∀ o, Entry.read M o ⟨a, some (⟨k⟩, ())⟩ τ = .ok w := by
  obtain ⟨k, base, off, d, al', kind, i, rfl, rfl, hk, h1, h2, h3, h4, hr⟩ := h
  rw [Array.getElem?_toList] at hk
  refine ⟨k, base + off, i, _, rfl, rfl, Reads.ptrAt hp hk rfl rfl (by simpa [Allocation.size] using h4) h1 h2 (by omega) hsz, hr, by simp; omega, fun w hw o => ?_⟩
  have hpre : (d.take off).length = off := by simp; omega
  have := hw.readAt (pre := d.take off) (rest := (d.drop off).drop τ.sizeN) hsa o hk rfl (by rw [hpre]; exact h1) (by simp)
  rwa [hpre] at this

end Entry
end MiniRust
