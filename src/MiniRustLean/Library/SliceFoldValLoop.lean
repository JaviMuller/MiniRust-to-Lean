import MiniRustLean.Library.SliceFoldLoop
import MiniRustLean.Library.BundlesFold
import MiniRustLean.Proof.SliceRef
import MiniRustLean.Proof.RefCallIn
/-!
# The loop of `slice::Iter::fold` with an accumulator of 8 bytes

For any closure given by a row of its calls (`FoldRow`).
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `slice::Iter::fold`'s locals at the head of its loop, as `sliceFoldLocals`, with an accumulator of 8 bytes: `a0` its first value, `ab` the present one. -/
def sliceFoldValLocals (ib a0 ab eb : Bytes) (ea : Nat) (i n : Int) (J0 J1 : List Allocation)
    (x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int) (junk : List Allocation) : List Allocation :=
  ⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨ib.toArray, x1, 8, .Stack, true, ()⟩ :: ⟨a0.toArray, x2, 8, .Stack, true, ()⟩ ::
   ⟨eb.toArray, x3, ea, .Stack, true, ()⟩ :: ⟨#[], a14, 1, .Stack, true, ()⟩ :: ⟨#[], a26, 1, .Stack, true, ()⟩ :: ⟨#[], a42, 1, .Stack, true, ()⟩ ::
   ⟨#[.Init 0 none], a43, 1, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a44, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a45, 1, .Stack, true, ()⟩ ::
   (J0 ++ (⟨ab.toArray, a15, 8, .Stack, true, ()⟩ :: ⟨u64Bytes i, a16, 8, .Stack, true, ()⟩ :: ⟨u64Bytes n, a17, 8, .Stack, true, ()⟩ ::
    (J1 ++ (⟨#[], a25, 1, .Stack, true, ()⟩ :: junk))))

/-- **The loop of `slice::Iter::fold`** with an accumulator of 8 bytes, by induction on the elements left. -/
theorem sliceFoldVal_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFold.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (at_ : Ty) (fl : List (Nat × Ty))
    (hb : SliceFold.Body prog ns es ea pt sz al at_ fl sz) (hp : SliceFold.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hat : at_.layout T = .Sized 8 8) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ 9223372036854775807)
    (n : Nat) (ks : Nat) (a : Int) (res eb' a0 : Bytes) (ha0 : a0.length = 8) (post : List Allocation)
    (J0 J1 : List Allocation) (hJ0 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack) (hJ1 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 8 8) (hx0 : LocalAddr x0 8 8) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 8) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 8) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot post r raddr 8 8) :
    ∀ (j i : Nat) (ab eb : Bytes) (pre junk : List Allocation) (acc : List Access) (c : Nat),
      i + (j + 1) = n → pre.length = k → ab.length = 8 → (∃ v, TypedAt pre at_ v ab) → eb.length = es → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      FoldRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.fold_none__closure_0_ es ea ⟨at_, 8, 8⟩ ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) res eb' post (j + 1) i ab eb pre →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp post r raddr 8 res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ sliceFoldValLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab eb ea i n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 junk) acc
          (sliceFoldFrame (SliceFold.Iter_fold ns es ea pt sz al at_ fl sz) k J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25
            nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
  have hpt0 := hpt
  simp only [T, x86_64] at hpt hat
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := Bytes.eight ha0
  intro j
  induction j with
  | zero =>
    intro i ab eb pre junk acc c hij hk hab hva heb hj hrow
    subst hk
    obtain ⟨hI, -, a1, e1, m, hc, hva1, ha1, hrow⟩ := hrow
    have hl1 := hc.1
    have he1 := hc.2.1
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    obtain rfl : n = i + 1 := by omega
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl, hR, hR'⟩ := hslot.elim8
    obtain ⟨va1, hva1⟩ := hva1
    obtain ⟨va, hva⟩ := hva
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := Bytes.eight hab
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := Bytes.eight ha1
    obtain ⟨hdec, henc, hchk, habi, hret⟩ := hva
    obtain ⟨hdec1, henc1, hchk1, habi1, hret1⟩ := hva1
    obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hc.call
    subst heb
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hI
    have hSl : (S.length : Int) = sz * (i + 1 : Nat) := by exact_mod_cast hSl0
    have m0 : (0 : Int) ≤ sz * i := Int.mul_nonneg (by omega) (by omega)
    have m1 : (sz : Int) * i + sz ≤ sz * (i + 1 : Nat) := by
      have := Int.mul_le_mul_of_nonneg_left (show (i : Int) + 1 ≤ (i + 1 : Nat) by omega) (show (0 : Int) ≤ sz by omega)
      rwa [Int.mul_add, Int.mul_one] at this
    have hszn' : (sz : Int) * (i + 1 : Nat) < 9223372036854775808 := by exact_mod_cast Nat.lt_succ_of_le hszn
    have hnn : (((i + 1 : Nat) : Nat) : Int) ≤ sz * ((i + 1 : Nat) : Nat) := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (((i + 1 : Nat) : Nat) : Int) by omega)
      omega
    have hszb : (sz : Int) < 9223372036854775808 := by omega
    have hin : (i : Int) ≤ sz * i := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (i : Int) by omega)
      omega
    have hal2 : (sa + sl.length + sz * (i : Int)) % al = 0 := by
      rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
    have hcomm : (i : Int) * sz = sz * i := Int.mul_comm _ _
    rw [← hcomm] at hal2
    dsimp only at hC
    rw [← hcomm] at hC
    obtain ⟨has0, has1, has2⟩ := has
    have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
    dsimp only at *
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [sliceFoldValLocals, Array.replicate, List.replicate_succ, List.replicate_zero, sliceFoldFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 hC entering 4
    simp only [soloMachine, ptrBytes, ← hl1] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts
  | succ j ih =>
    intro i ab eb pre junk acc c hij hk hab hva heb hj hrow
    subst hk
    obtain ⟨hI, -, a1, e1, m, hc, hva1, ha1, hrow⟩ := hrow
    have hl1 := hc.1
    have he1 := hc.2.1
    replace ih := ih (i + 1) a1 e1 m
    replace ih := fun junk acc c h => ih junk acc c (by omega) hl1 ha1 hva1 (he1.trans heb) h hrow
    have hne : ¬ ((i : Int) + 1 = n) := by omega
    obtain ⟨va1, hva1⟩ := hva1
    obtain ⟨va, hva⟩ := hva
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := Bytes.eight hab
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := Bytes.eight ha1
    obtain ⟨hdec, henc, hchk, habi, hret⟩ := hva
    obtain ⟨hdec1, henc1, hchk1, habi1, hret1⟩ := hva1
    obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hc.call
    subst heb
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hI
    have hSl : (S.length : Int) = sz * n := by exact_mod_cast hSl0
    have m0 : (0 : Int) ≤ sz * i := Int.mul_nonneg (by omega) (by omega)
    have m1 : (sz : Int) * i + sz ≤ sz * n := by
      have := Int.mul_le_mul_of_nonneg_left (show (i : Int) + 1 ≤ n by omega) (show (0 : Int) ≤ sz by omega)
      rwa [Int.mul_add, Int.mul_one] at this
    have hszn' : (sz : Int) * n < 9223372036854775808 := by exact_mod_cast Nat.lt_succ_of_le hszn
    have hnn : ((n : Nat) : Int) ≤ sz * (n : Nat) := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ ((n : Nat) : Int) by omega)
      omega
    have hszb : (sz : Int) < 9223372036854775808 := by omega
    have hin : (i : Int) ≤ sz * i := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (i : Int) by omega)
      omega
    have hal2 : (sa + sl.length + sz * (i : Int)) % al = 0 := by
      rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
    have hcomm : (i : Int) * sz = sz * i := Int.mul_comm _ _
    rw [← hcomm] at hal2
    dsimp only at hC
    rw [← hcomm] at hC
    obtain ⟨has0, has1, has2⟩ := has
    have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
    dsimp only at *
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [sliceFoldValLocals, Array.replicate, List.replicate_succ, List.replicate_zero, sliceFoldFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 hC entering 4
    simp only [soloMachine, ptrBytes, ← hl1] at ⊢
    minirust_steps_to_block 13 0
    simp only [sliceFoldValLocals, sliceFoldFrame, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
      Int.natCast_add, Int.cast_ofNat_Int] at ih
    simp only [hl1] at ⊢
    refine ih (junk ++ _) _ _ ?hj
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hj b h
    · clear hb
      revert b h
      minirust_junk_parts

/-- `sliceFoldVal_loop` from its start, with the locals as one list `M`: `n0` and `n1` dead temporaries before and behind the accumulator, the index and
the length. -/
theorem sliceFoldVal_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFold.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (at_ : Ty) (fl : List (Nat × Ty))
    (hb : SliceFold.Body prog ns es ea pt sz al at_ fl sz) (hp : SliceFold.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hat : at_.layout T = .Sized 8 8) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ 9223372036854775807)
    (n : Nat) (ks : Nat) (a : Int) (res eb' a0 : Bytes) (ha0 : a0.length = 8) (post : List Allocation)
    (n0 n1 : Nat)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 8 8) (hx0 : LocalAddr x0 8 8) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 8) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 8) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot post r raddr 8 8) :
    ∀ (j : Nat) (ab eb : Bytes) (pre M : List Allocation) (acc : List Access) (c : Nat),
      j + 1 = n → pre.length = k → ab.length = 8 → (∃ v, TypedAt pre at_ v ab) → eb.length = es →
      M = sliceFoldValLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 ab eb ea (0 : Nat) n ((M.drop 10).take n0) ((M.drop (n0 + 13)).take n1) x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 [] →
      ((M.drop 10).take n0).length = n0 → ((M.drop (n0 + 13)).take n1).length = n1 → (∀ a ∈ ((M.drop 10).take n0), a.live = false ∧ a.kind = .Stack) → (∀ a ∈ ((M.drop (n0 + 13)).take n1), a.live = false ∧ a.kind = .Stack) →
      FoldRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.fold_none__closure_0_ es ea ⟨at_, 8, 8⟩ ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) res eb' post (j + 1) 0 ab eb pre →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp post r raddr 8 res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp (pre ++ M) acc
          (sliceFoldFrame (SliceFold.Iter_fold ns es ea pt sz al at_ fl sz) k n0 n1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25
            nb ub r raddr :: cf :: callers) out c) := by
  intro j ab eb pre M acc c hj hk hab hA heb hM l0 l1 d0 d1 hrow
  have := sliceFoldVal_loop o prog gp fp vp ns es ea pt sz al at_ fl hb hp hpt hsz hsa hal hat hea hesa hes n ks a res eb' a0 ha0 post
    ((M.drop 10).take n0) ((M.drop (n0 + 13)).take n1) d0 d1 k r raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 hr hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45
    h15 h16 h17 h25 cf callers nb ub out hslot j 0 ab eb pre [] acc c (by omega) hk hab hA heb (by simp) hrow
  rw [← hM, l0, l1] at this
  exact this

end MiniRust.Library
