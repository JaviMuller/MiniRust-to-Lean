import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import SB0002.Base
import SB0002.SubExit
import SB0002.SubGrow
import SB0002.Values

/-! SB-0002: `vec_subrange`. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
-- the linter visits a proof term without its sharing: it does not end on a proof of this size
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

/-- The buffer of `result` with the elements `vs`: the header `H`, and the buffer in the loop's tail `Tl`. -/
def BufAt (P J1 J2 : List Allocation) (vs : List Int) (H : Bytes) (Tl : List Allocation) : Prop :=
  (vs = [] ∧ H = vecHdr 0 (vecPtr 1 none) 0 ∧ AllDead Tl) ∨
  ∃ (cap : Nat) (ad : Int) (d : Bytes) (I I' : List Allocation), H = vecHdr cap (ptrBytes (bufIx P J1 J2 I) ad) vs.length ∧
    Tl = I ++ ⟨d.toArray, ad, 1, .Heap, true, ()⟩ :: I' ∧ AllDead I ∧ AllDead I' ∧ vs.length ≤ cap ∧ 0 < cap ∧ 1 * cap ≤ I64_MAX ∧
    LocalAddr ad 1 d.length ∧ d.length = 1 * cap ∧ d.take vs.length = vs.flatMap u8B

theorem BufAt.length {P J1 J2 : List Allocation} {vs : List Int} {H : Bytes} {Tl : List Allocation} (h : BufAt P J1 J2 vs H Tl) : H.length = 24 := by
  rcases h with ⟨-, rfl, -⟩ | ⟨cap, ad, d, I, I', rfl, -⟩ <;> rfl

/-- The header is a valid `Vec`. -/
theorem BufAt.typed {P J1 J2 : List Allocation} {vs : List Int} {H : Bytes} {Tl : List Allocation} (h : BufAt P J1 J2 vs H Tl) (hl : vs.length < TWO_POW_31) :
    ∃ w, TypedH P vecT w H := by
  rcases h with ⟨-, rfl, -⟩ | ⟨cap, ad, d, I, I', rfl, -, -, -, h1, h2, h3, ⟨-, h4, h5⟩, -⟩
  · exact TypedH.of_at fun Z _ => ⟨_, (vec_typed (cap := 0) (pv := none) (n := 0)
      ⟨by omega, by omega, by simp [vecAddr], by simp [vecAddr], by omega, by omega⟩).at Z⟩
  · exact TypedH.of_at fun Z _ => ⟨_, (vec_typed (cap := cap) (pv := some (bufIx P J1 J2 I, ad)) (n := vs.length)
      ⟨by omega, by omega, by simpa [vecAddr] using h4, by simp only [vecAddr]; omega, by omega, by omega⟩).at Z⟩

theorem growCap_byte (m : Nat) (hm : m < TWO_POW_31) : (m : Int) + 1 ≤ growCap 1 m (m + 1) ∧ 0 < growCap 1 m (m + 1) ∧ growCap 1 m (m + 1) ≤ I64_MAX := by
  simp only [growCap, minCap]; split <;> omega

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Sub.Names} {nV nI nR nX nP} (lib : SubLib prog fp ns nV nI nR nX nP)
    (hb : Sub.Body prog ns) (hp : Sub.Ptrs fp ns) (P : List Allocation) (a : SubAddrs) (ha : a.Ok) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes)
    (cS n kb : Nat) (ab : Int) (D : Bytes) (hX : P[kx]? = some ⟨(vecHdr cS (vecPtr 1 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hax : BoxAddr ax (24 + dr.length)) (hB : VecBuf 1 1 P cS (some (kb, ab)) D) (hnc : n ≤ cS)
    (s e i x : Int) (h0i : 0 ≤ i) (hie : i < e) (hen : e ≤ n) (hs0 : 0 ≤ s) (hs1 : s ≤ e) (hx0 : 0 ≤ x) (hx1 : x < 256) (hL : (D.drop i.toNat).take 1 = u8B x)
    (J1 J2 : List Allocation) (d1 : AllDead J1) (d2 : AllDead J2) (B16 : Bytes) (l16 : B16.length = 8) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (c : Nat)

include lib hb hp ha hX hax hB hnc h0i hie hen hs0 hs1 hx0 hx1 hL d1 d2 l16

/-- **One round**: the element is appended. -/
theorem sub_round (vs : List Int) (hvs : vs.length < TWO_POW_31) (H : Bytes) (Tl : List Allocation) (hT : BufAt P J1 J2 vs H Tl) :
    Reaches o (fun M => ∃ (B16 H : Bytes) (Tl : List Allocation) (acc : List Access) (c : Nat), B16.length = 8 ∧ BufAt P J1 J2 (vs ++ [x]) H Tl ∧
        M = subHead prog gp fp vp ns P a kx ax s e (i + 1) B16 H J1 J2 Tl acc cf callers nb ub r raddr out c)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (subHead prog gp fp vp ns P a kx ax s e i B16 H J1 J2 Tl acc cf callers nb ub r raddr out c) := by
  rcases hT with ⟨rfl, rfl, d3⟩ | ⟨cap, ad, d, I, I', rfl, rfl, d3, d4, hle, c0, c1, c3, c4, htk⟩
  · refine Reaches.mono (sub_grow0 lib hb hp P a ha kx ax kd dr cS n kb ab D hX hax hB hnc s e i x h0i hie hen hs0 hs1 hx0 hx1 hL J1 J2 d1 d2 B16 l16 acc
      cf callers nb ub r raddr out c Tl d3) ?_ (fun _ _ h => h)
    rintro M ⟨ad, I, I', B, ac, ch, lB, ⟨a1, a2⟩, e1, e2, rfl⟩
    obtain ⟨g1, g2, g3⟩ := growCap_byte 0 (by omega)
    generalize hG : growCap 1 ((0 : Nat) : Int) (((0 : Nat) : Int) + 1) = G at *
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt g2)
    refine ⟨B, _, _, ac, ch, lB, .inr ⟨K, ad, _, I, I', ?_, rfl, e1, e2, ?_, by omega, by omega, ⟨by omega, a1, ?_⟩, ?_, ?_⟩, rfl⟩
    · simp
    · simp; omega
    · simp; omega
    · simp; omega
    · simp
  · by_cases hf : vs.length < cap
    · refine Reaches.mono (sub_push lib hb hp P a ha kx ax kd dr cS n kb ab D hX hax hB hnc s e i x h0i hie hen hs0 hs1 hx0 hx1 hL J1 J2 d1 d2 B16 l16 acc
        cf callers nb ub r raddr out c cap vs.length d ad I I' d3 d4 hf c1 c3 c4) ?_ (fun _ _ h => h)
      rintro M ⟨B, ad', I₁, I₂, ac, ch, lB, a1, e1, e2, rfl⟩
      refine ⟨B, _, _, ac, ch, lB, .inr ⟨cap, ad', _, I₁, I₂, ?_, rfl, e1, e2, ?_, c0, c1, a1, ?_, ?_⟩, rfl⟩
      · simp
      · simp; omega
      · simp; omega
      · have h1 : (d.take vs.length).length = vs.length := by simp; omega
        rw [show (vs ++ [x]).length = (d.take vs.length).length + 1 by rw [h1]; simp, List.take_length_add_append, htk]
        simp
    · obtain rfl : cap = vs.length := by omega
      refine Reaches.mono (sub_grow lib hb hp P a ha kx ax kd dr cS n kb ab D hX hax hB hnc s e i x h0i hie hen hs0 hs1 hx0 hx1 hL J1 J2 d1 d2 B16 l16 acc
        cf callers nb ub r raddr out c vs.length hvs c0 d ad I I' d3 d4 c1 c3 c4) ?_ (fun _ _ h => h)
      rintro M ⟨ad', I₁, I₂, B, ac, ch, lB, ⟨a1, a2⟩, e1, e2, rfl⟩
      obtain ⟨g1, g2, g3⟩ := growCap_byte vs.length hvs
      generalize hG : growCap 1 ((vs.length : Nat) : Int) (((vs.length : Nat) : Int) + 1) = G at *
      obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt g2)
      have hd : d.length = vs.length := by omega
      refine ⟨B, _, _, ac, ch, lB, .inr ⟨K, ad', _, I₁, I₂, ?_, rfl, e1, e2, ?_, by omega, by omega, ⟨by omega, a1, ?_⟩, ?_, ?_⟩, rfl⟩
      · simp
      · simp; omega
      · simp; omega
      · simp; omega
      · rw [show (vs ++ [x]).length = d.length + 1 by rw [hd]; simp, List.take_length_add_append]
        rw [List.take_of_length_le (by omega)] at htk
        rw [htk]; simp

end



/-! ## The result, for the caller -/

theorem buf_byte {v : List Int} {D : Bytes} (h : D.take v.length = v.flatMap u8B) {i : Nat} (hi : i < v.length) : (D.drop i).take 1 = u8B v[i] := by
  have h1 : ((D.take v.length).drop i).take 1 = (D.drop i).take 1 := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  rw [← h1, h, bytes_drop, bytes_take, List.drop_eq_getElem_cons hi]
  simp only [List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem live_one {A B : List Allocation} {b a : Allocation} (hA : AllDead A) (hB : AllDead B) {j : Nat} (h : (A ++ b :: B)[j]? = some a) (hl : a.live = true) :
    j = A.length := by
  rcases Nat.lt_trichotomy j A.length with hj | hj | hj
  · rw [List.getElem?_append_left hj] at h
    rw [hA a (List.mem_of_getElem? h)] at hl; cases hl
  · exact hj
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨n, hn⟩ : ∃ n, j - A.length = n + 1 := ⟨j - A.length - 1, by omega⟩
    rw [hn, List.getElem?_cons_succ] at h
    rw [hB a (List.mem_of_getElem? h)] at hl; cases hl

theorem AllDead.append {A B : List Allocation} (hA : AllDead A) (hB : AllDead B) : AllDead (A ++ B) := fun a h =>
  (List.mem_append.mp h).elim (hA a) (hB a)

/-- What the function leaves: the new `Vec`. -/
theorem BufAt.leftOwn {P J1 J2 : List Allocation} {vs : List Int} {H : Bytes} {Tl D1 D2 : List Allocation} (h : BufAt P J1 J2 vs H Tl)
    (hv : ∀ x ∈ vs, 0 ≤ x ∧ x < 256) (h1 : AllDead D1) (h2 : AllDead D2) (hl : D1.length = J1.length + (J2.length + 11)) {X : List Allocation} (hX : X.length = P.length) :
    LeftOwn [] X (X ++ (D1 ++ (Tl ++ D2))) [(vecR vs, H)] := by
  rcases h with ⟨rfl, rfl, d3⟩ | ⟨cap, ad, d, I, I', rfl, rfl, d3, d4, hle, c0, c1, c3, c4, htk⟩
  · refine ⟨[], ⟨by simp, fun i hi _ => List.getElem?_append_left hi, fun i a h3 h4 h5 => ?_, .nil, by simp, by simp, by simp, by simp⟩, holds_vecNew rfl⟩
    rcases h4 with h4 | h4
    · cases h4
    · rw [List.getElem?_append_right h4] at h3
      rw [(h1.append (d3.append h2)) a (List.mem_of_getElem? h3)] at h5; cases h5
  · have hk : bufIx P J1 J2 I = X.length + (D1.length + I.length) := by simp only [bufIx]; omega
    have hJ : D1 ++ ((I ++ (⟨d.toArray, ad, 1, .Heap, true, ()⟩ : Allocation) :: I') ++ D2) = (D1 ++ I) ++ ⟨d.toArray, ad, 1, .Heap, true, ()⟩ :: (I' ++ D2) := by simp
    have hb : (X ++ (D1 ++ ((I ++ (⟨d.toArray, ad, 1, .Heap, true, ()⟩ : Allocation) :: I') ++ D2)))[bufIx P J1 J2 I]? = some ⟨d.toArray, ad, 1, .Heap, true, ()⟩ := by
      rw [hJ, hk, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp)]
      simp
    refine ⟨[bufIx P J1 J2 I], ⟨by simp, fun i hi _ => List.getElem?_append_left hi, fun i a h3 h4 h5 => ?_, by simp, ?_, ?_, by simp, ?_⟩, ?_⟩
    · rcases h4 with h4 | h4
      · cases h4
      · rw [List.getElem?_append_right h4, hJ] at h3
        have := live_one (h1.append d3) (d4.append h2) h3 h5
        simp only [List.length_append] at this
        simp only [List.mem_singleton]; omega
    · simp only [List.mem_singleton, forall_eq]; exact .inr (by omega)
    · simp only [List.mem_singleton, forall_eq]; exact (List.getElem?_eq_some_iff.mp hb).1
    · simp only [List.mem_singleton, forall_eq]; intro a ha; rw [hb] at ha; cases ha; rfl
    · refine ⟨[_], [], rfl, vecR_good vs, ?_, rfl⟩
      exact Rep.vec_iff.mpr ⟨cap, some (_, ad), d, [], hle, ⟨c0, c1, hb, c3, c4⟩, rfl, rfl, seq_byte.mpr ⟨rfl, by simpa using htk, hv⟩⟩

/-- **From the loop's head to the return**: `result` holds `v[s..i]`, and `m` rounds are left. -/
theorem sub_loop {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Sub.Names} {nV nI nR nX nP} (lib : SubLib prog fp ns nV nI nR nX nP)
    (hb : Sub.Body prog ns) (hp : Sub.Ptrs fp ns) (P : List Allocation) (a : SubAddrs) (ha : a.Ok) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes)
    (v : List Int) (hv : ∀ x ∈ v, 0 ≤ x ∧ x < 256) (hvl : v.length < TWO_POW_31)
    (cS : Nat) (pv : Option (Nat × Int)) (D : Bytes) (hX : P[kx]? = some ⟨(vecHdr cS (vecPtr 1 pv) v.length ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hax : BoxAddr ax (24 + dr.length)) (hB : VecBuf 1 1 P cS pv D) (hnc : v.length ≤ cS) (hD : D.take v.length = v.flatMap u8B)
    (s e : Nat) (hse : s ≤ e) (hen : e ≤ v.length) (J1 J2 : List Allocation) (d1 : AllDead J1) (d2 : AllDead J2)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot P r raddr 24 8) (hr : LocalAddr raddr 8 24) :
    ∀ (m i : Nat) (B16 H : Bytes) (Tl : List Allocation) (acc : List Access) (c : Nat), i + m = e → s ≤ i → B16.length = 8 →
      BufAt P J1 J2 ((v.drop s).take (i - s)) H Tl →
      Reaches o (CallExitO prog gp fp vp [] P r raddr (fun bs es => es = [(vecR ((v.drop s).take (e - s)), bs)]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (subHead prog gp fp vp ns P a kx ax s e i B16 H J1 J2 Tl acc cf callers nb ub r raddr out c) := by
  intro m
  induction m with
  | zero =>
    intro i B16 H Tl acc c hi hsi l16 hT
    obtain rfl : i = e := by omega
    obtain ⟨wH, hwH⟩ := hT.typed (by simp; omega)
    refine Reaches.mono (sub_exit lib hb hp P a ha kx ax s i (by omega) (by omega) (by omega) J1 J2 Tl d1 d2 B16 H l16 hT.length hwH acc cf callers nb ub r raddr out c
      hslot hr) ?_ (fun _ _ h => h)
    rintro M ⟨D1, D2, ac, ch, e1, e2, hl, rfl⟩
    exact ⟨H, _, _, ac, ch, rfl, hT.leftOwn (fun x hx => hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) e1 e2 hl (by simp), rfl⟩
  | succ m ih =>
    intro i B16 H Tl acc c hi hsi l16 hT
    have hiv : i < v.length := by omega
    obtain ⟨kb, ab, rfl⟩ : ∃ kb ab, pv = some (kb, ab) := by
      rcases pv with _ | ⟨kb, ab⟩
      · have := hB.1; omega
      · exact ⟨kb, ab, rfl⟩
    have hx := hv _ (List.getElem_mem hiv)
    refine Reaches.bind (sub_round lib hb hp P a ha kx ax kd dr cS v.length kb ab D hX hax hB hnc s e i v[i] (by omega) (by omega) (by omega) (by omega) (by omega)
      hx.1 hx.2 (by rw [Int.toNat_natCast]; exact buf_byte hD hiv) J1 J2 d1 d2 B16 l16 acc cf callers nb ub r raddr out c _ (by simp; omega) H Tl hT) ?_
    rintro M ⟨B, H', Tl', ac, ch, lB, hT', rfl⟩
    have ev : (v.drop s).take (i - s) ++ [v[i]] = (v.drop s).take (i + 1 - s) := by
      rw [show i + 1 - s = (i - s) + 1 by omega, List.take_add_one, List.getElem?_drop, show s + (i - s) = i by omega, List.getElem?_eq_getElem hiv]
      rfl
    rw [ev] at hT'
    have := ih (i + 1) B H' Tl' ac ch (by omega) (by omega) lB hT'
    rwa [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega] at this



section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Sub.Names} {nV nI nR nX nP} (lib : SubLib prog fp ns nV nI nR nX nP)
    (hb : Sub.Body prog ns) (hp : Sub.Ptrs fp ns) (P : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes)
    (v : List Int) (hv : ∀ x ∈ v, 0 ≤ x ∧ x < 256) (hvl : v.length < TWO_POW_31)
    (cS : Nat) (pv : Option (Nat × Int)) (D : Bytes) (hX : P[kx]? = some ⟨(vecHdr cS (vecPtr 1 pv) v.length ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hax : BoxAddr ax (24 + dr.length)) (hB : VecBuf 1 1 P cS pv D) (hnc : v.length ≤ cS) (hD : D.take v.length = v.flatMap u8B)
    (s e : Nat) (hse : s ≤ e) (hen : e ≤ v.length)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot P r raddr 24 8) (hr : LocalAddr raddr 8 24)
include lib hb hp hv hvl hX hax hB hnc hD hse hen hslot hr

/-- `sub_loop` at round 0, for the executor's state: `T` is what comes after the first eight locals. -/
theorem sub_enter {x0 x1 x2 x3 a11 a16 a17 a4 a5 a6 a10 : Int} (ha : (SubAddrs.mk x0 x1 x2 x3 a11 a16 a17 a4 a5 a6 a10).Ok)
    {T R1 J1 J2 J3 : List Allocation} {i5 i6 i10 : Nat}
    (e1 : T = J1 ++ ⟨#[], a5, 1, .Stack, true, ()⟩ :: ⟨u64Bytes s ++ u64Bytes e, a6, 8, .Stack, true, ()⟩ :: R1)
    (e2 : R1 = J2 ++ ⟨u64Bytes s ++ u64Bytes e, a10, 8, .Stack, true, ()⟩ :: J3)
    (d1 : AllDead J1) (d2 : AllDead J2) (d3 : AllDead J3)
    (f5 : i5 = P.length + (J1.length + 8)) (f6 : i6 = P.length + (J1.length + 9)) (f10 : i10 = P.length + (J1.length + (J2.length + 2) + 8))
    (B16 : Bytes) (l16 : B16.length = 8) (acc : List Access) (c : Nat) :
    Reaches o (CallExitO prog gp fp vp [] P r raddr (fun bs es => es = [(vecR ((v.drop s).take (e - s)), bs)]) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ ⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩ ::
          ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩ :: ⟨u64Bytes e, x3, 8, .Stack, true, ()⟩ :: ⟨#[], a11, 1, .Stack, true, ()⟩ ::
          ⟨B16.toArray, a16, 8, .Stack, true, ()⟩ :: ⟨#[], a17, 1, .Stack, true, ()⟩ :: ⟨(vecHdr 0 (vecPtr 1 none) 0).toArray, a4, 8, .Stack, true, ()⟩ :: T) acc
        ({ func := Sub.translation_vec_subrange ns
           locals := [(⟨0⟩, ⟨x0, some (⟨P.length⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨P.length + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨P.length + 2⟩, ())⟩),
             (⟨3⟩, ⟨x3, some (⟨P.length + 3⟩, ())⟩), (⟨11⟩, ⟨a11, some (⟨P.length + 4⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨P.length + 5⟩, ())⟩),
             (⟨17⟩, ⟨a17, some (⟨P.length + 6⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨P.length + 7⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨i5⟩, ())⟩),
             (⟨6⟩, ⟨a6, some (⟨i6⟩, ())⟩), (⟨10⟩, ⟨a10, some (⟨i10⟩, ())⟩)]
           stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
           next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  subst e2 e1 f5 f6 f10
  exact sub_loop lib hb hp P _ ha kx ax kd dr v hv hvl cS pv D hX hax hB hnc hD s e hse hen J1 J2 d1 d2 cf callers nb ub r raddr out hslot hr (e - s) s B16 _ J3 acc c
    (by omega) (Nat.le_refl _) l16 (.inl ⟨by simp, rfl, d3⟩)

/-- **`vec_subrange(&v, s, e)`**: a new `Vec` with the elements `s..e`. -/
theorem sub_summary (x0 x1 x2 x3 : Int) (acc : List Access) (c : Nat) (k : Nat) (hk : P.length = k)
    (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 8) (h3 : LocalAddr x3 8 8) :
    Reaches o (CallExitO prog gp fp vp [] P r raddr (fun bs es => es = [(vecR ((v.drop s).take (e - s)), bs)]) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
          ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes e, x3, 8, .Stack, true, ()⟩])
        acc ({ func := Sub.translation_vec_subrange ns
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  subst hk
  have L := fun a0 a1 a2 a3 a11 a16 a17 a4 a5 a6 a10 ha => @sub_enter o prog gp fp vp ns nV nI nR nX nP lib hb hp P kx ax kd dr v hv hvl cS pv D hX hax hB hnc hD s e hse hen
    cf callers nb ub r raddr out hslot hr a0 a1 a2 a3 a11 a16 a17 a4 a5 a6 a10 ha
  obtain ⟨bV, pV, eV, bI, pI, eI, bR, pR, eR, bX, pX, eX, bP, pP, eP⟩ := lib
  have fV := bV.Vec_new; have qV := pV.Vec_new; rw [eV] at fV qV
  have fI := bI.Range_into_iter; have qI := pI.Range_into_iter; rw [eI] at fI qI
  have hxl := List.lt_length_of_getElem?_some hX
  clear hv
  minirust_open hb hp
  have sV := vecNew_summary o prog gp fp vp nV 1 bV pV (by simp [ElemAlign])
  have sI := fun pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' => rangeIntoIter_summary o prog gp fp vp nI bI pI pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' s e
  have hs' : (s : Int) < TWO_POW_63 := by omega
  have he' : (e : Int) < TWO_POW_63 := by omega
  have h0s : (0 : Int) ≤ s := by omega
  have h0e : (0 : Int) ≤ e := by omega
  generalize (s : Int) = S at *
  generalize (e : Int) = E at *
  simp only [vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at sV sI
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
  simp only [vecHdr, hpv, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
  quiet =>
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_at [VecNew.Vec_new] sV entering 1
  check_ok
  try simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_at [IterIntoIter.Range_into_iter] sI entering 2
  check_ok
  try simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to_block 3 0
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Int.toNat_natCast] at L ⊢
  apply L
  case ha => constructor <;> first | assumption | (dsimp only; unfold LocalAddr; refine ⟨?_, ?_, ?_⟩ <;> omega)
  case e1 => repeat first | exact split_here _ _ | apply split_cons | apply split_app
  case e2 => repeat first | exact split_here _ _ | apply split_cons | apply split_app
  case l16 => rfl
  case d1 => dead_parts
  case d2 => dead_parts
  case d3 => dead_parts
  case f5 => simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  case f6 => simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  case f10 => simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
end

end MiniRust.VGTest.SB0002
