import MiniRustStd.Iter.SliceFoldVecMem
import MiniRustStd.Bundles.FoldVec
import MiniRustStd.Iter.SliceFoldLoop
import MiniRustTools.Types.Literals

/-!
# A round of `slice::Iter::fold`'s loop with a `Vec` as accumulator: up to the closure's return

The same for the last round and the others.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- A round of `slice::Iter::fold`'s loop with a `Vec` as accumulator, from the head of the loop to the closure's return. -/
theorem sliceFoldVec_front (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (n : Nat) (ks : Nat) (a : Int) (a0 eb : Bytes) (ha0 : a0.length = 24) (heb : eb.length = es) (pre P0 : List Allocation) (ids0 : List Nat) (Own : Nat → Owns)
    (hOk : ∀ i, OwnsOk vecV (Own i)) (hTy : ∀ i M a ids, Own i M a ids → ∃ v, ∀ L, TypedAt L vecV.ty v a)
    (htk : P0.take pre.length = pre) (hpl : pre.length ≤ P0.length) (hids0 : ∀ i ∈ ids0, pre.length ≤ i) (hS : SliceRef sz al pre n (some (ks, a)))
    (J0 J1 : List Allocation) (hJ0 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack) (hJ1 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 8 24) (hx0 : LocalAddr x0 8 24) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 24) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 24) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot P0 r raddr 24 8) (hr0 : r ∉ ids0) (hprl : pre.length ≤ r)
    (i : Nat) (P junk : List Allocation) (ids : List Nat) (ab : Bytes) (acc : List Access) (c : Nat) (hij : i < n) (hk : P0.length = k)
    (hm : FoldMem P0 ids0 (J0.length + J1.length + 14) P junk ids) (hO : OwnAt (Own i) P junk (J0.length + J1.length + 14) ab ids) (hab : ab.length = 24)
    (hrow : (∃ vx, TypedAt pre (sharedRefTy sz al) vx (ptrBytes ks (a + sz * (i : Nat)))) ∧
      FoldClosureH o prog gp fp vp ns.one__closure_0_ es ea vecV ⟨sharedRefTy sz al, 8, 8⟩ eb (ptrBytes ks (a + sz * (i : Nat))) pre (Own i) (Own (i + 1))) 
    (Q : Machine BasicMemory → Prop)
    (hK : ∀ (P' J' J2 D18 : List Allocation) (a' d28 d29 d30 d31 : Bytes) (ids' : List Nat) (a27 a28 a29 a30 a31 : Int) (acc : List Access) (c : Nat)
      (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 : Nat), P'.length = P0.length → (∀ i, i ∉ ids0 → P'[i]? = P0[i]?) → a'.length = 24 → (∃ v, ∀ L, TypedAt L vecV.ty v a') →
      d28.length = 8 → d29.length = 32 → d30.length = 24 → d31.length = 8 → LocalAddr a27 8 24 → LocalAddr a28 8 8 → LocalAddr a29 8 32 → LocalAddr a30 8 24 → LocalAddr a31 8 8 →
      D18.length = 18 → (∀ a ∈ D18, a.live = false ∧ a.kind = .Stack) →
      (∀ T2 T3, T2.length = 23 → (∀ a ∈ T2, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ T3, a.live = false ∧ a.kind = .Stack) →
        FoldMem P0 ids0 (J0.length + J1.length + 14) P' (J' ++ (T2 ++ (J2 ++ T3))) ids' ∧ OwnAt (Own (i + 1)) P' (J' ++ (T2 ++ (J2 ++ T3))) (J0.length + J1.length + 14) a' ids') →
      l0 = P'.length → l1 = P'.length + 1 → l2 = P'.length + 2 → l3 = P'.length + 3 → l4 = P'.length + 4 → l5 = P'.length + 5 → l6 = P'.length + 6 → l7 = P'.length + 7 → l8 = P'.length + 8 → l9 = P'.length + 9 → l10 = P'.length + (J0.length + 10) → l11 = P'.length + (J0.length + 11) → l12 = P'.length + (J0.length + 12) → l13 = P'.length + (J0.length + (J1.length + 3) + 10) → l14 = P'.length + (J0.length + (J1.length + (J'.length + 1) + 3) + 10) → l15 = P'.length + (J0.length + (J1.length + (J'.length + 2) + 3) + 10) → l16 = P'.length + (J0.length + (J1.length + (J'.length + 3) + 3) + 10) → l17 = P'.length + (J0.length + (J1.length + (J'.length + 4) + 3) + 10) → l18 = P'.length + (J0.length + (J1.length + (J'.length + 5) + 3) + 10) →
      ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P' ++ (⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes ks a ++ ptrBytes ks (a + sz * n)).toArray, x1, 8, .Stack, true, ()⟩ :: ⟨a0.toArray, x2, 8, .Stack, true, ()⟩ :: ⟨eb.toArray, x3, ea, .Stack, true, ()⟩ ::
          ⟨#[], a14, 1, .Stack, true, ()⟩ :: ⟨#[], a26, 1, .Stack, true, ()⟩ :: ⟨#[], a42, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a43, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a44, 1, .Stack, true, ()⟩ ::
          ⟨#[.Init 0 none], a45, 1, .Stack, true, ()⟩ :: (J0 ++ (⟨ab.toArray, a15, 8, .Stack, true, ()⟩ :: ⟨u64Bytes i, a16, 8, .Stack, true, ()⟩ :: ⟨u64Bytes n, a17, 8, .Stack, true, ()⟩ ::
          (J1 ++ (⟨#[], a25, 1, .Stack, true, ()⟩ :: (J' ++ (⟨a'.toArray, a27, 8, .Stack, true, ()⟩ :: ⟨d28.toArray, a28, 8, .Stack, true, ()⟩ :: ⟨d29.toArray, a29, 8, .Stack, true, ()⟩ ::
          ⟨d30.toArray, a30, 8, .Stack, true, ()⟩ :: ⟨d31.toArray, a31, 8, .Stack, true, ()⟩ :: (D18 ++ J2))))))))) acc
          ({ func := (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI), locals := [(⟨0⟩, ⟨x0, some (⟨l0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨l1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨l2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨l3⟩, ())⟩), (⟨14⟩, ⟨a14, some (⟨l4⟩, ())⟩), (⟨26⟩, ⟨a26, some (⟨l5⟩, ())⟩), (⟨42⟩, ⟨a42, some (⟨l6⟩, ())⟩), (⟨43⟩, ⟨a43, some (⟨l7⟩, ())⟩), (⟨44⟩, ⟨a44, some (⟨l8⟩, ())⟩), (⟨45⟩, ⟨a45, some (⟨l9⟩, ())⟩), (⟨15⟩, ⟨a15, some (⟨l10⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨l11⟩, ())⟩), (⟨17⟩, ⟨a17, some (⟨l12⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨l13⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨l14⟩, ())⟩), (⟨28⟩, ⟨a28, some (⟨l15⟩, ())⟩), (⟨29⟩, ⟨a29, some (⟨l16⟩, ())⟩), (⟨30⟩, ⟨a30, some (⟨l17⟩, ())⟩), (⟨31⟩, ⟨a31, some (⟨l18⟩, ())⟩)],
             stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨16⟩, next_stmt := 0, extra := () } :: cf :: callers) out c)):
    ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ (sliceFoldVecLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab eb ea i n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 ++ junk)) acc
        (sliceFoldFrame (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) k J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨⟨vx, hvx⟩, hcl⟩ := hrow
  -- the locals during the call: the accumulator is moved out, so its drop flag is off
  obtain ⟨Lc, hLc⟩ : ∃ Lc, Lc = (sliceFoldVecLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab eb ea i n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25).set 8 ⟨#[.Init 0 none], a44, 1, .Stack, true, ()⟩ := ⟨_, rfl⟩
  have hLl : Lc.length = J0.length + J1.length + 14 := by rw [hLc, List.length_set]; simp only [sliceFoldVecLocals, List.length_cons, List.length_append, List.length_nil]; omega
  have hC0 := FoldClosureH.inFold hcl (hOk (i + 1)) (Lc := Lc) (P := P) (J := junk) (by rw [hLl]; exact hm) (by rw [hLl]; exact hO) htk hpl hids0 3 (ae := x3) (ab := ea) (kd := .Stack)
    (by rw [hLc]; rfl) hx3.1 ⟨by omega, hx3.2.1, by rw [heb]; exact hx3.2.2⟩
  rw [hLl] at hC0
  obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hC0
  have hPl := hm.len
  obtain ⟨va, hva⟩ : ∃ v, ∀ L, TypedAt L vecV.ty v ab :=
    hTy i (P ++ (List.replicate (J0.length + J1.length + 14) ⟨#[], 0, 1, .Stack, false, ()⟩ ++ junk)) ab ids (hO _ (fun i _ hi => List.getElem?_append_left hi) fun i hi _ => by
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]; congr 1; omega)
  have hPtk : P.take pre.length = pre := by
    conv => rhs; rw [← htk]
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < pre.length
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, hm.keep i fun hc => by have := hids0 i hc; omega]
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
  have hPe : pre ++ P.drop pre.length = P := by conv => rhs; rw [← List.take_append_drop pre.length P, hPtk]
  have hSP : SliceRef sz al P n (some (ks, a)) := by rw [← hPe]; exact hS.append _
  have hxP : TypedAt P (sharedRefTy sz al) vx (ptrBytes ks (a + sz * (i : Nat))) := by rw [← hPe]; exact hvx.append _
  have hOks : Unit → _ := fun _ => hTy (i + 1)
  clear hTy hOk hvx hcl hS hm hO hPtk hPe htk
  replace hK : Unit → _ := fun _ => hK
  minirust_open hb hp
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  subst hk
  subst heb
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := Bytes.twentyfour ha0
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩ := Bytes.twentyfour hab
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hva P
  obtain ⟨hdecx, hencx, hchkx, habix, hretx⟩ := hxP
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hSP
  have hSl : (S.length : Int) = sz * n := by exact_mod_cast hSl0
  have m0 : (0 : Int) ≤ sz * i := Int.mul_nonneg (by omega) (by omega)
  have m1 : (sz : Int) * i + sz ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (i : Int) + 1 ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    rwa [Int.mul_add, Int.mul_one] at this
  have hszn' : (sz : Int) * n < TWO_POW_63 := by exact_mod_cast Nat.lt_succ_of_le hszn
  have hnn : ((n : Nat) : Int) ≤ sz * (n : Nat) := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ ((n : Nat) : Int) by omega)
    omega
  have hszb : (sz : Int) < TWO_POW_63 := by omega
  have hin : (i : Int) ≤ sz * i := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (i : Int) by omega)
    omega
  have hal2 : (sa + sl.length + sz * (i : Int)) % al = 0 := by
    rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
  have hcomm : (i : Int) * sz = sz * i := Int.mul_comm _ _
  rw [← hcomm] at hal2 hC hdecx hencx
  obtain ⟨has0, has1, has2⟩ := has
  have hksl : ks < P.length := (List.getElem?_eq_some_iff.mp hS).1
  dsimp only [vecV, Entry.vecTy] at *
  try simp only [FnIn, FnAt, Map.get?] at *
  subst hLc
  simp only [sliceFoldVecLocals, List.set_cons_succ, List.set_cons_zero, Array.replicate, List.replicate_succ, List.replicate_zero, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc, ← hPl] at hC
  clear hLl
  minirust_facts
  simp only [sliceFoldVecLocals, Array.replicate, List.replicate_succ, List.replicate_zero, sliceFoldFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc, ← hPl] at ⊢
  minirust_steps_to_top [MiniRust.fn3]
  minirust_call_h hC entering 4
  obtain ⟨P', J', J2, a', ids', acc', c', hP'l, hJ'l, hkeep, ha'l, hnext, ⟨M', hOM⟩, rfl⟩ := hexit
  have hva' := hOks () M' a' ids' hOM
  clear hC hOM hOks
  replace hnext : Unit → _ := fun _ => hnext
  simp only [soloMachine, List.set_cons_zero, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  refine hK () P' J' J2 [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] a' _ _ _ _ ids' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hP'l.trans hPl) hkeep ha'l hva' ?g1 ?g2 ?g3 ?g4 ?h1 ?h2 ?h3 ?h4 ?h5 ?dl ?dd ?nx ?e0 ?e1 ?e2 ?e3 ?e4 ?e5 ?e6 ?e7 ?e8 ?e9 ?e10 ?e11 ?e12 ?e13 ?e14 ?e15 ?e16 ?e17 ?e18
  case g1 | g2 | g3 | g4 | dl => first | rfl | (simp only [List.length_cons, List.length_nil, List.length_replicate, List.length_append]; omega)
  case h1 | h2 | h3 | h4 | h5 => exact ⟨by omega, by omega, by omega⟩
  case dd => minirust_junk_parts
  case nx => exact fun T2 T3 g1 g2 g3 => hnext () T2 T3 (by simp only [List.length_cons, List.length_nil]; exact g1) g2 g3
  all_goals omega

end MiniRust.Library
