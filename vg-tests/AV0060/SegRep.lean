import AV0060.SegModel
import AV0060.SegBasic

/-! The segment tree `t` in memory: the 40 bytes of a node and the allocations of its boxes. -/

namespace MiniRust.VGTest.AV0060
open MiniRust

namespace ST

/-- Every integer is an `i64`. -/
def Fits : ST → Prop
  | leaf v lo hi => I64 v ∧ I64 lo ∧ I64 hi
  | node v lo hi l r => I64 v ∧ I64 lo ∧ I64 hi ∧ l.Fits ∧ r.Fits

theorem Fits.parts : ∀ {t : ST}, t.Fits → I64 t.v ∧ I64 t.lo ∧ I64 t.hi
  | leaf _ _ _, h => h
  | node _ _ _ _ _, ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

theorem i64_max {a b : Int} (ha : I64 a) (hb : I64 b) : I64 (max a b) := by
  rcases Int.le_total a b with h | h
  · rwa [Int.max_eq_right h]
  · rwa [Int.max_eq_left h]

theorem mod_fits {i x : Int} (hx : I64 x) : ∀ {t : ST}, t.Fits → (t.mod i x).Fits
  | leaf _ _ _, ⟨_, h2, h3⟩ => ⟨hx, h2, h3⟩
  | node _ _ _ l r, ⟨_, h2, h3, h4, h5⟩ => by
    have hl := mod_fits hx (i := i) h4
    have hr := mod_fits hx (i := i) h5
    unfold mod
    split
    · exact ⟨i64_max hl.parts.1 h5.parts.1, h2, h3, hl, h5⟩
    · exact ⟨i64_max h4.parts.1 hr.parts.1, h2, h3, h4, hr⟩

/-- `bs` are the bytes of the node `t` in the memory `A`, `ids` the allocations of the boxes below it. -/
def repN : ST → List Allocation → List Nat → Bytes → Prop
  | leaf v lo hi => fun _ ids bs => ids = [] ∧ bs = nB v lo hi none none
  | node v lo hi l r => fun A ids bs => ∃ (kl : Nat) (al : Int) (dl : Bytes) (il : List Nat) (kr : Nat) (ar : Int) (dr : Bytes) (ir : List Nat),
      ids = (kl :: il) ++ (kr :: ir) ∧ bs = nB v lo hi (some (kl, al)) (some (kr, ar)) ∧
      A[kl]? = some ⟨dl.toArray, al, 8, .Heap, true, ()⟩ ∧ BoxAddr al 40 ∧ l.repN A il dl ∧
      A[kr]? = some ⟨dr.toArray, ar, 8, .Heap, true, ()⟩ ∧ BoxAddr ar 40 ∧ r.repN A ir dr

theorem repN_len : ∀ {t : ST} {A ids bs}, t.repN A ids bs → bs.length = 40
  | leaf _ _ _, _, _, _, ⟨_, h⟩ => by rw [h, nB_length]
  | node _ _ _ _ _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, h, _⟩ => by rw [h, nB_length]

theorem repN_congr : ∀ {t : ST} {A A' : List Allocation} {ids bs}, (∀ k ∈ ids, A'[k]? = A[k]?) → t.repN A ids bs → t.repN A' ids bs
  | leaf _ _ _, _, _, _, _, _, h => h
  | node _ _ _ _ _, A, A', _, _, hc, ⟨kl, al, dl, il, kr, ar, dr, ir, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
    subst h1
    refine ⟨kl, al, dl, il, kr, ar, dr, ir, rfl, h2, ?_, h4, ?_, ?_, h7, ?_⟩
    · rw [hc kl (by simp), h3]
    · exact repN_congr (fun k hk => hc k (by simp [hk])) h5
    · rw [hc kr (by simp), h6]
    · exact repN_congr (fun k hk => hc k (by simp [hk])) h8

theorem repN_bound : ∀ {t : ST} {A : List Allocation} {ids bs}, t.repN A ids bs → ∀ k ∈ ids, k < A.length
  | leaf _ _ _, _, _, _, ⟨h, _⟩, k, hk => by rw [h] at hk; cases hk
  | node _ _ _ _ _, A, _, _, ⟨kl, al, dl, il, kr, ar, dr, ir, h1, h2, h3, h4, h5, h6, h7, h8⟩, k, hk => by
    subst h1
    simp only [List.mem_append, List.mem_cons] at hk
    rcases hk with (rfl | hk) | (rfl | hk)
    · exact (List.getElem?_eq_some_iff.mp h3).1
    · exact repN_bound h5 k hk
    · exact (List.getElem?_eq_some_iff.mp h6).1
    · exact repN_bound h8 k hk

/-- The node's bytes are a valid value wherever its boxes are as in `A`. -/
theorem repN_typed : ∀ {t : ST} {A : List Allocation} {ids bs}, t.Fits → t.repN A ids bs →
    ∃ ol or, bs = nB t.v t.lo t.hi ol or ∧ ∀ A' : List Allocation, (∀ k ∈ ids, A'[k]? = A[k]?) → TypedAt A' nTy (nVal t.v t.lo t.hi ol or) bs
  | leaf _ _ _, _, _, _, ⟨f1, f2, f3⟩, ⟨_, h2⟩ => ⟨none, none, h2, fun A' _ => h2 ▸ typed_nB f1 f2 f3 trivial trivial⟩
  | node _ _ _ _ _, A, _, _, ⟨f1, f2, f3, _⟩, ⟨kl, al, dl, il, kr, ar, dr, ir, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
    subst h1
    refine ⟨some (kl, al), some (kr, ar), h2, fun A' hc => h2 ▸ typed_nB f1 f2 f3 ⟨h4, dl, .Heap, repN_len h5, ?_⟩ ⟨h7, dr, .Heap, repN_len h8, ?_⟩⟩
    · rw [hc kl (by simp), h3]
    · rw [hc kr (by simp), h6]

end ST

/-- What a run left of `pre`, unchanged from allocation `n` on, still ends with the same allocations. -/
theorem split_agree {P L Q : List Allocation} (hl : Q.length = (P ++ L).length) (h : ∀ i, P.length ≤ i → Q[i]? = (P ++ L)[i]?) :
    ∃ Q0, Q0.length = P.length ∧ Q = Q0 ++ L ∧ ∀ i, i < P.length → Q0[i]? = Q[i]? := by
  rw [List.length_append] at hl
  refine ⟨Q.take P.length, by simp; omega, ?_, fun i hi => by rw [List.getElem?_take_of_lt hi]⟩
  conv_lhs => rw [← List.take_append_drop P.length Q]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, h _ (by omega), List.getElem?_append_right (by omega)]
  congr 1; omega

end MiniRust.VGTest.AV0060
