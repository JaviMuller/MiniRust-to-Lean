import MiniRustLean.Library.MapAdaptor
import MiniRustLean.Library.MapFoldCall

/-!
# `Map::for_each` fills a new `Vec`

The row of calls of `map_fold`'s closure over the writer, from the calls of the mapped closure (`mapRow`), and what `for_each` does with it, for any
iterator whose `fold` runs a row of calls (`mapFills`, in the form `ForEachFills` that `collect` takes).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The buffer of `cnt` elements of `rs` bytes after `m` of them, `res 0`, `res 1`, …, were written. -/
def fillBuf (rs cnt : Nat) (res : Nat → Bytes) (m : Nat) : Bytes :=
  (List.range m).flatMap res ++ List.replicate (rs * (cnt - m)) .Uninit

theorem flatMap_range_length {rs : Nat} {res : Nat → Bytes} : ∀ {m : Nat}, (∀ i, i < m → (res i).length = rs) →
    ((List.range m).flatMap res).length = rs * m
  | 0, _ => by simp
  | m + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_range_length fun i hi => h i (by omega), Nat.mul_succ]
    simp [h m (by omega)]

theorem fillBuf_length {rs cnt m : Nat} {res : Nat → Bytes} (h : ∀ i, i < cnt → (res i).length = rs) (hm : m ≤ cnt) :
    (fillBuf rs cnt res m).length = rs * cnt := by
  rw [fillBuf, List.length_append, flatMap_range_length fun i hi => h i (by omega), List.length_replicate, ← Nat.mul_add,
    Nat.add_sub_cancel' hm]

theorem fillBuf_succ {rs cnt m : Nat} {res : Nat → Bytes} (h : ∀ i, i < cnt → (res i).length = rs) (hm : m < cnt) :
    (fillBuf rs cnt res m).take (rs * m) ++ (res m ++ (fillBuf rs cnt res m).drop (rs * m + rs)) = fillBuf rs cnt res (m + 1) := by
  have e : ((List.range m).flatMap res).length = rs * m := flatMap_range_length fun i hi => h i (by omega)
  unfold fillBuf
  have e3 : ((List.range m).flatMap res ++ List.replicate (rs * (cnt - m)) (AbstractByte.Uninit (Provenance := BasicProvenance))).drop (rs * m + rs) =
      List.replicate (rs * (cnt - m) - rs) .Uninit := by
    rw [← e, List.drop_length_add_append, List.drop_replicate]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), e3, List.range_succ, List.flatMap_append, List.append_assoc]
  have e2 : rs * (cnt - m) - rs = rs * (cnt - (m + 1)) := by
    rw [show cnt - m = cnt - (m + 1) + 1 by omega, Nat.mul_succ]; omega
  rw [e2]; simp

theorem ClosureTo.of_take {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {es ea : Nat} {X R : VTy} {eb x : Bytes} {pre : List Allocation} {res eb' : Bytes}
    (h : ClosureTo o prog gp fp vp n es ea X R eb x pre res eb' pre) {A : List Allocation} (hA : A.take pre.length = pre) :
    ClosureTo o prog gp fp vp n es ea X R eb x A res eb' A := by
  have := h.append (A.drop pre.length)
  rwa [show pre ++ A.drop pre.length = A by
    conv => lhs; arg 1; rw [← hA]
    exact List.take_append_drop _ _] at this

/-- **The row of `map_fold`'s closure over the writer**: `cnt` calls of the mapped closure on the items `g s`, `g (s + 1)`, …, whose results
`res 0`, `res 1`, … go into the buffer `(kb, ab)`. -/
theorem mapRow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapFoldCallUnit.Names) (fl : List (Nat × Ty)) (fs fa tot : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : MapFoldCallUnit.Body prog ns fl fs fa tot xt rt rs ral rs) (hp : MapFoldCallUnit.Ptrs fp ns)
    (hxt : xt.layout T = .Sized 8 8) (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Bytes) (htot : 24 + fs + pad.length = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (pre A : List Allocation) (hA : A.take pre.length = pre) (cnt s : Nat) (g res env : Nat → Bytes) (henv : ∀ i, i ≤ cnt → (env i).length = fs)
    (hg : ∀ i, i < cnt → (g (s + i)).length = 8 ∧ ∃ v, TypedAt pre xt v (g (s + i)))
    (hres : ∀ i, i < cnt → (res i).length = rs) (hresT : ∀ i, i < cnt → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < cnt → ClosureTo o prog gp fp vp ns.range_three__closure_0_ fs fa ⟨xt, 8, 8⟩ ⟨rt, rs, ral⟩ (env i) (g (s + i)) pre (res i) (env (i + 1)) pre)
    (kx : Nat) (hx : Int) (hhx : LocalAddr hx 8 8) (kb : Nat) (ab : Int) (hkb : pre.length ≤ kb) (hkbl : kb < A.length)
    (hab : LocalAddr ab ral (rs * cnt)) (hsz : rs * cnt ≤ 9223372036854775807)
    (I : List Allocation → Prop) (hI : ∀ B, B.take pre.length = pre → I B) :
    ∀ j m, m + j = cnt → FoldRow o prog gp fp vp I ns.map_fold__closure_0_ tot 8 unitV ⟨xt, 8, 8⟩ g []
      (extendEnv kx hx cnt (ptrBytes kb ab) ++ (env cnt ++ pad)) (A.set kb ⟨(fillBuf rs cnt res cnt).toArray, ab, ral, .Heap, true, ()⟩)
      j (s + m) [] (extendEnv kx hx m (ptrBytes kb ab) ++ (env m ++ pad)) (A.set kb ⟨(fillBuf rs cnt res m).toArray, ab, ral, .Heap, true, ()⟩) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    obtain rfl : m = cnt := by omega
    exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    intro m hm
    have hmc : m < cnt := by omega
    have hAt : ∀ x : Allocation, (A.set kb x).take pre.length = pre := fun x => by
      rw [List.take_set_of_le hkb]; exact hA
    obtain ⟨hgl, vx, hgT⟩ := hg m hmc
    obtain ⟨vr, hrT⟩ := hresT m hmc
    have hgT' := hgT.of_take (hAt ⟨(fillBuf rs cnt res m).toArray, ab, ral, .Heap, true, ()⟩)
    have hrT' := hrT.of_take (hAt ⟨(fillBuf rs cnt res m).toArray, ab, ral, .Heap, true, ()⟩)
    have hmul : rs * m + rs ≤ rs * cnt := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hmc
    have hlen := fillBuf_length (m := m) hres (by omega)
    have hbc := hb.ExtendCall
    have hpc := hp.ExtendCall
    refine ⟨hI _ (hAt _), ⟨vx, hgT'⟩, [], extendEnv kx hx (m + 1) (ptrBytes kb ab) ++ (env (m + 1) ++ pad),
      A.set kb ⟨(fillBuf rs cnt res (m + 1)).toArray, ab, ral, .Heap, true, ()⟩, ?_, ⟨_, TypedAt.unit _⟩, rfl, ih (m + 1) (by omega)⟩
    refine mapFoldCallUnit o prog gp fp vp ns fl fs fa tot xt rt rs ral hb hp hxt hrt hrs hrs2 hral hrsa hfa hfs hfs2 _ _ (env m) (env (m + 1)) pad _ (res m) vx vr _ _ _
      (by simp [extendEnv, ptrBytes, u64Bytes]) (henv m (by omega)) htot htot8 htot2 hgl hgT' (hres m hmc) hrT' (ClosureTo.of_take (hc m hmc) (hAt _)) ?_
    have := extendCall o prog gp fp vp ns.ExtendCall rt rs ral hbc hpc hrt hrs hrs2 hral hrsa
      (A.set kb ⟨(fillBuf rs cnt res m).toArray, ab, ral, .Heap, true, ()⟩) vr (res m) (hres m hmc) hrT' kx hx hhx m kb ab .Heap (fillBuf rs cnt res m)
      (List.getElem?_set_self hkbl) (by rw [hlen]; exact hab) (by omega) (by omega)
    rwa [List.set_set, fillBuf_succ hres hmc] at this


/-- The buffer `p` of a new `Vec` with room for `cnt` elements, not yet written: behind `pre`, not the allocation `kx` of the header. -/
def NewBuf (rs ral cnt : Nat) (pre A : List Allocation) (kx : Nat) : Option (Nat × Int) → Prop
  | none => cnt = 0
  | some (kb, ab) => pre.length ≤ kb ∧ kb ≠ kx ∧ A[kb]? = some ⟨(List.replicate (rs * cnt) .Uninit).toArray, ab, ral, .Heap, true, ()⟩ ∧
      LocalAddr ab ral (rs * cnt)

/-- The memory `A` after the buffer `p` got the bytes `d`. -/
def setBuf (A : List Allocation) (ral : Nat) (d : Bytes) : Option (Nat × Int) → List Allocation
  | none => A
  | some (kb, ab) => A.set kb ⟨d.toArray, ab, ral, .Heap, true, ()⟩

/-- **`for_each(iter, writer)` fills a new `Vec`**: the function `n`, called on the iterator `mb` and the writer of a new `Vec` with room for `cnt`
elements of `rs` bytes, in any memory that starts with `pre`, writes the bytes `d` into the buffer and `cnt` into the header. -/
def ForEachFills (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (M : VTy) (mb : Bytes) (rs ral cnt : Nat) (d : Bytes) (pre : List Allocation) : Prop :=
  ∀ (A : List Allocation) (kx : Nat) (ax : Int) (p : Option (Nat × Int)), A.take pre.length = pre → pre.length ≤ kx →
    A[kx]? = some ⟨(vecHdr cnt (vecPtr ral p) 0).toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 24 → NewBuf rs ral cnt pre A kx p →
    Fn2To o prog gp fp vp n M writerV unitV mb (extendEnv kx (ax + 16) 0 (vecPtr ral p)) A []
      ((setBuf A ral d p).set kx ⟨(vecHdr cnt (vecPtr ral p) cnt).toArray, ax, 8, .Stack, true, ()⟩)

theorem ForEachFills.append {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {M : VTy} {mb : Bytes} {rs ral cnt : Nat} {d : Bytes} {pre : List Allocation}
    (h : ForEachFills o prog gp fp vp n M mb rs ral cnt d pre) (L : List Allocation) :
    ForEachFills o prog gp fp vp n M mb rs ral cnt d (pre ++ L) := by
  intro A kx ax p hA hkx hX hax hB
  simp only [List.length_append] at hA hkx
  refine h A kx ax p ?_ (by omega) hX hax ?_
  · have := congrArg (List.take pre.length) hA
    rwa [List.take_take, Nat.min_eq_left (by omega), List.take_left] at this
  · rcases p with _ | ⟨kb, ab⟩
    · exact hB
    · obtain ⟨h1, h2⟩ := hB
      exact ⟨by simp only [List.length_append] at h1; omega, h2⟩

theorem setBuf_length (A : List Allocation) (ral : Nat) (d : Bytes) : ∀ p, (setBuf A ral d p).length = A.length
  | none => rfl
  | some _ => by simp [setBuf]

theorem fillBuf_zero (rs cnt : Nat) (res : Nat → Bytes) : fillBuf rs cnt res 0 = List.replicate (rs * cnt) .Uninit := by simp [fillBuf]
theorem fillBuf_all (rs cnt : Nat) (res : Nat → Bytes) : fillBuf rs cnt res cnt = (List.range cnt).flatMap res := by simp [fillBuf]

/-- **`Map::for_each` over an iterator of `cnt` items `g s`, `g (s + 1)`, …** fills a new `Vec` with the results of the mapped closure, from what the
iterator's `fold` does with a row of calls (`hfold`). -/
theorem mapFills (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsW : MapFoldCallUnit.Names) (nsD : MapFoldDrop.Names) (nsF : ForEach.Names)
    (mf itf fl : List (Nat × Ty)) (sz fs fa tot : Nat) (xt rt : Ty) (rs ral : Nat)
    (hbW : MapFoldCallUnit.Body prog nsW fl fs fa tot xt rt rs ral rs) (hpW : MapFoldCallUnit.Ptrs fp nsW)
    (hbD : MapFoldDrop.Body prog nsD fl fs fa tot) (hpD : MapFoldDrop.Ptrs fp nsD)
    (hbF : ForEach.Body prog nsF mf sz itf fl fs fa tot) (hpF : ForEach.Ptrs fp nsF)
    (hxt : xt.layout T = .Sized 8 8) (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (pre : List Allocation) (cnt s : Nat) (g res env : Nat → Bytes) (henv : ∀ i, i ≤ cnt → (env i).length = fs)
    (hg : ∀ i, i < cnt → (g (s + i)).length = 8 ∧ ∃ v, TypedAt pre xt v (g (s + i)))
    (hres : ∀ i, i < cnt → (res i).length = rs) (hresT : ∀ i, i < cnt → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < cnt → ClosureTo o prog gp fp vp nsW.range_three__closure_0_ fs fa ⟨xt, 8, 8⟩ ⟨rt, rs, ral⟩ (env i) (g (s + i)) pre (res i) (env (i + 1)) pre)
    (hsz : rs * cnt ≤ 9223372036854775807) (ib mb : Bytes) (hm : MapLayout itf fl fs fa mf sz ib (env 0) mb) (hi : ib.length = 16)
    (vi vf : Val BasicMemory) (hI : TypedAt pre (iterV itf).ty vi ib) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0))
    (I : List Allocation → Prop) (hIv : ∀ B, B.take pre.length = pre → I B)
    (hfold : ∀ (A mid post : List Allocation) (E E' : Bytes), A.take pre.length = pre → E.length = tot →
      (∃ v, TypedAt A (mapFoldV tot fl fs fa).ty v E) →
      FoldRow o prog gp fp vp I nsW.map_fold__closure_0_ tot 8 unitV ⟨xt, 8, 8⟩ g [] E' mid cnt s [] E A →
      EnvDropsTo o prog gp fp vp nsD.ptr_drop_in_place 8 E' mid post →
      Fn3To o prog gp fp vp nsF.MapFoldUnit.Range_fold (iterV itf) unitV (mapFoldV tot fl fs fa) unitV ib [] E A [] post) :
    ForEachFills o prog gp fp vp nsF.Map_for_each (mapV mf sz) mb rs ral cnt ((List.range cnt).flatMap res) pre := by
  intro A kx ax p hA hkx hX hax hB
  have hcnt : cnt < 18446744073709551616 := by
    have := Nat.le_mul_of_pos_left cnt hrs; omega
  obtain ⟨hax1, hax2, hax3⟩ := id hax
  have hpl := vecPtr_length ral p
  have hhl : ((u64Bytes cnt).toList ++ vecPtr ral p).length = 16 := by simp [u64Bytes, hpl]
  have hp : 0 < vecAddr ral p ∧ vecAddr ral p < 18446744073709551616 := by
    rcases p with _ | ⟨kb, ab⟩
    · have := hral.pos; have := hral.le; simp only [vecAddr]; omega
    · obtain ⟨-, -, -, h1, h2, h3⟩ := hB; simp only [vecAddr]; constructor <;> omega
  -- the header, in the memory before and after the calls
  have hhdr : ∀ (B : List Allocation), B[kx]? = A[kx]? →
      B[kx]? = some ⟨(((u64Bytes cnt).toList ++ vecPtr ral p) ++ ((u64Bytes (0 : Nat)).toList ++ [])).toArray, ax, 8, .Stack, true, ()⟩ := fun B h => by
    rw [h, hX]; simp [vecHdr]
  have hP : (setBuf A ral (fillBuf rs cnt res cnt) p)[kx]? = A[kx]? := by
    rcases p with _ | ⟨kb, ab⟩
    · rfl
    · exact List.getElem?_set_ne hB.2.1
  have hcast : ax + (((u64Bytes cnt).toList ++ vecPtr ral p).length : Nat) = ax + 16 := by rw [hhl]; rfl
  -- the row of calls
  have hrow : FoldRow o prog gp fp vp I nsW.map_fold__closure_0_ tot 8 unitV ⟨xt, 8, 8⟩ g []
      (extendEnv kx (ax + 16) cnt (vecPtr ral p) ++ (env cnt ++ List.replicate pad .Uninit)) (setBuf A ral (fillBuf rs cnt res cnt) p)
      cnt s [] (extendEnv kx (ax + 16) 0 (vecPtr ral p) ++ (env 0 ++ List.replicate pad .Uninit)) A := by
    rcases p with _ | ⟨kb, ab⟩
    · obtain rfl : cnt = 0 := hB
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hB
      have := mapRow o prog gp fp vp nsW fl fs fa tot xt rt rs ral hbW hpW hxt hrt hrs hrs2 hral hrsa hfa hfs hfs2 (List.replicate pad .Uninit) (by simpa using htot) htot8 htot2
        pre A hA cnt s g res env henv hg hres hresT hc kx (ax + 16) ⟨by omega, by omega, by omega⟩ kb ab h1 (List.getElem?_eq_some_iff.mp h3).1 h4 hsz I hIv
        cnt 0 (by omega)
      rw [fillBuf_zero, List.set_of_getElem?_eq h3] at this
      exact this
  -- the drop writes the length
  have hdrop := mapFoldDrop o prog gp fp vp nsD fl fs fa tot hbD hpD htot8 htot2 (setBuf A ral (fillBuf rs cnt res cnt) p) kx ax .Stack
    ((u64Bytes cnt).toList ++ vecPtr ral p) [] 0 cnt hcnt (vecPtr ral p) (env cnt ++ List.replicate pad .Uninit) (hhdr _ hP)
    ⟨hax1, hax2, by rw [hhl]; simpa using hax3⟩ (by rw [hhl]) hpl (by simp [henv cnt (Nat.le_refl _)]; omega)
  have hh2 : List.toArray (((u64Bytes cnt).toList ++ vecPtr ral p) ++ ((u64Bytes cnt).toList ++ [])) = List.toArray (vecHdr cnt (vecPtr ral p) cnt) := by
    simp [vecHdr]
  rw [hcast, hh2, fillBuf_all] at hdrop
  rw [fillBuf_all] at hrow
  obtain ⟨vw, hW⟩ := extendEnv_typed (al := ral) (n := 0) (hhdr A rfl) (by rw [hhl]; push_cast; omega) ⟨by simp, hax2, by rw [hhl]; simpa using hax3⟩
    (by omega) hp.1 hp.2
  rw [hcast] at hW
  have hwl : (extendEnv kx (ax + 16) 0 (vecPtr ral p)).length = 24 := by simp [extendEnv, ptrBytes, u64Bytes, hpl]
  have hW1 : TypedAt A forEachV.ty (.Tuple [vw]) _ := hW.tuple1 rfl (by omega) (by omega) hwl
  have hE := mapFold_typed hfa.pos hfs hwl (henv 0 (by omega)) htot htot8 hW1 (hF.of_take hA)
  have h1 := hfold A _ _ _ _ hA (by simp [hwl, henv 0 (Nat.zero_le _)]; omega) ⟨_, hE⟩ hrow hdrop
  have hbF' := hbF
  have hpF' := hpF
  have h2 := mapFoldUnit o prog gp fp vp nsF.MapFoldUnit mf sz itf fl fs fa tot hbF.MapFoldUnit hpF.MapFoldUnit hfa hfs ib (env 0) _ mb hm hi (henv 0 (by omega)) hwl pad htot htot8 htot2
    A _ vi vf _ (hI.of_take hA) (hF.of_take hA) hW1 h1
  have hml := hm.length hi (henv 0 (by omega))
  exact forEachUnit o prog gp fp vp nsF mf sz itf fl fs fa tot hbF hpF hm.1 hm.2.1 (hm.pos) mb _ hml hwl A _ _ vw
    (hm.typed hfa.pos hfs hi (henv 0 (by omega)) (hI.of_take hA) (hF.of_take hA)) hW h2

end MiniRust.Library
