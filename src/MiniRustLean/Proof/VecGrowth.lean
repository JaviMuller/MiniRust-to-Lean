import MiniRustLean.Proof.DropSlice

/-!
# The capacities that `RawVec` grows to
-/

namespace MiniRust

/-- `std`'s `min_non_zero_cap`: the smallest capacity that `RawVec` allocates for elements of `sz` bytes. -/
def minCap (sz : Nat) : Int := if sz = 1 then 8 else if sz ≤ 1024 then 4 else 1

theorem minCap_pos (sz : Nat) : 1 ≤ minCap sz := by unfold minCap; split <;> [skip; split] <;> omega
theorem minCap_le (sz : Nat) : minCap sz ≤ 8 := by unfold minCap; split <;> [skip; split] <;> omega

/-- The capacity that `grow_amortized` takes for `need` elements: at least twice the old one. -/
def growCap (sz : Nat) (cap need : Int) : Int := max (minCap sz) (max (cap * 2) need)

theorem le_growCap (sz : Nat) (cap need : Int) : need ≤ growCap sz cap need := by unfold growCap; omega

/-- Freeing the buffer changes no other allocation. -/
theorem vecFree_get {A : List Allocation} {al : Nat} {p : Option (Nat × Int)} {d : Bytes} {i : Nat}
    (h : ∀ k a, p = some (k, a) → i ≠ k) : (vecFree A al p d)[i]? = A[i]? := by
  rcases p with _ | ⟨k, a⟩
  · rfl
  · exact List.getElem?_set_ne (h k a rfl).symm

/-- The caller's return slot, on the stack, is not the buffer, on the heap. -/
theorem VecBuf.ne_slot {sz al : Nat} {A : List Allocation} {cap : Nat} {p : Option (Nat × Int)} {d : Bytes}
    {r : Nat} {raddr : Int} {n a : Nat} (hB : VecBuf sz al A cap p d) (hs : RetSlot A r raddr n a) :
    ∀ k a, p = some (k, a) → r ≠ k := by
  rintro k b rfl rfl
  simp [RetSlot, hB.2.2.1] at hs

/-- `minirust_call`'s discharger for "the buffer is not the allocation `kx`" of a buffer that is known. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (intro _ _ h; cases h; first | assumption | omega))

end MiniRust
