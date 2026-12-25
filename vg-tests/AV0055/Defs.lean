import MiniRustLean.Library.Iter.CollectRange
import MiniRustLean.Library.Vec.Resize
import MiniRustLean.Library.Vec.ScalarFns
import MiniRustLean.Library.Int.Cmp
import MiniRustLean.Library.Vec.Index
import MiniRustLean.Library.Vec.DropAny
import MiniRustLean.Library.Drop.SliceNop
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Frontend.Elab

/-! AV-0055: the ring's bytes, facts on sums and on the memory of `i64`s used by every part. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

abbrev i64T : Ty := .Int ⟨.Signed, 8⟩

/-- The bytes of a `Ring<i64>`: its `Vec`, `head`, `size`. -/
abbrev ringBytes (cap : Int) (pb : Bytes) (n hd sz : Int) : Bytes := vecHdr cap pb n ++ ((u64Bytes hd).toList ++ (u64Bytes sz).toList)

/-- The closure's environment: `&r.buf`, `&r.head`, `&capacity`. -/
abbrev cloEnv (kr kc : Nat) (ar ac : Int) : Bytes := ptrBytes kr ar ++ (ptrBytes kr (ar + 24) ++ ptrBytes kc ac)

/-- The bytes of the element `m` in a buffer of `i64`s. -/
theorem buf_load {xs : List Int} {sp : Bytes} {m : Nat} (h : m < xs.length) :
    List.take 8 (List.drop (8 * m) (i64Data xs ++ sp)) = i64Bytes xs[m] := by
  have hl := i64Data_length xs
  have := i64Data_load xs m h
  rw [show ((m : Int) * 8).toNat = 8 * m by omega] at this
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), this]
  rfl

/-- What a step that computes `x % y` on `usize`s asks. -/
theorem rem_facts (x y : Int) (h0 : 0 ≤ x) (h1 : x < U64_MOD) (hy : 0 < y) :
    x.tmod y = x % y ∧ 0 ≤ x.tdiv y ∧ x.tdiv y < U64_MOD ∧ 0 ≤ x % y ∧ x % y < y := by
  refine ⟨Int.tmod_eq_emod_of_nonneg h0, Int.tdiv_nonneg h0 (by omega), ?_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hy⟩
  rw [Int.tdiv_eq_ediv_of_nonneg h0]
  exact Int.lt_of_le_of_lt (Int.ediv_le_self _ h0) h1

/-- A name has one function. -/
theorem FnIn.inj {prog : Program} {n : FnName} {f g : Function} (h1 : FnIn prog n f) (h2 : FnIn prog n g) : f = g := by
  unfold FnIn at h1 h2; rw [h1] at h2; exact Option.some.inj h2

/-- `clone` of the element `m` of a buffer `d`. -/
theorem clone_elem (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Clone.Names) (hb : I64Clone.Body prog ns) (hp : I64Clone.Ptrs fp ns)
    (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int) (d : Bytes) (m : Int) (v : Int)
    (hk : pre.length = k) (hslot : RetSlot pre r raddr 8 8) (hr : LocalAddr raddr 8 8) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 8)
    (hK : pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩) (hab : LocalAddr ab 8 d.length) (hkr : kb ≠ r)
    (hm : 0 ≤ m) (hd : 8 * m + 8 ≤ d.length) (hl : List.take 8 (List.drop (8 * m).toNat d) = i64Bytes v)
    (v0 : I64_MIN ≤ v) (v1 : v < TWO_POW_63) :
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes v).toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kb (ab + 8 * m)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (I64Clone.impls_clone ns) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, m = j := ⟨m.toNat, by omega⟩
  rw [show (8 * (j : Int)).toNat = 8 * j by omega] at hl
  have e : d = d.take (8 * j) ++ i64Bytes v ++ d.drop (8 * j + 8) := by
    rw [← hl, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hlt : (d.take (8 * j)).length = 8 * j := by rw [List.length_take]; omega
  have hld : (d.drop (8 * j + 8)).length = d.length - (8 * j + 8) := List.length_drop
  obtain ⟨a1, a2, a3⟩ := hab
  have := i64Clone_summary o prog gp fp vp ns hb hp pre k r raddr x0 x1 acc cf callers nb ub c out kb ab 8 .Heap (d.take (8 * j)) (d.drop (8 * j + 8)) v
    hk hslot hr h0 h1 (by rw [← e]; exact hK) (by omega) ⟨a1, a2, by omega⟩ hkr v0 v1
  rw [hlt] at this
  exact_mod_cast this

/-- An array of 32 elements, written out: a whole return place before the last writes into it. -/
theorem arr32 {α : Type} {d : Array α} (h : d.size = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      d = #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  obtain ⟨l⟩ := d
  match l, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: [], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

/-- An array of 40 elements, written out: a whole return place before the last writes into it. -/
theorem arr40 {α : Type} {d : Array α} (h : d.size = 40) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39,
      d = #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39] := by
  obtain ⟨l⟩ := d
  match l, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: [], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, rfl⟩

/-- An array of 48 elements, written out: a whole return place before the last writes into it. -/
theorem arr48 {α : Type} {d : Array α} (h : d.size = 48) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47,
      d = #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47] := by
  obtain ⟨l⟩ := d
  match l, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: b40 :: b41 :: b42 :: b43 :: b44 :: b45 :: b46 :: b47 :: [], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, rfl⟩

end MiniRust.VGTest.AV0055
