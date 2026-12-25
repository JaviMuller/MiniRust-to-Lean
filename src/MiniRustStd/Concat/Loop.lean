import MiniRustStd.Slice.SplitFirst
import MiniRustTools.Calls.Walk
import MiniRustStd.Concat.Defs

/-!
# `concat`: the loop

Each round takes the next sequence, borrows it as a slice and appends it with `extend_from_slice`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The loop of `concat`**: from its head with `i` sequences copied to its end (block 10, the loop's temporaries dead) with all `n`. -/
theorem sliceConcat_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceConcat.Names) (pt ptT : Ty) (es sz al : Nat)
    (hb : SliceConcat.Body prog ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) (hp : SliceConcat.Ptrs fp ns)
    (hpt : pt.layout T = .Sized es 8) (hes : 0 < es) (hesa : es % 8 = 0) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (P L0 : List Allocation) (k7 k12 k18 : Nat) (a7 a12 a18 : Int) (h7 : LocalAddr a7 8 24) (h12 : LocalAddr a12 8 16) (h18 : LocalAddr a18 8 8)
    (g7 : P.length ≤ k7 ∧ k7 < P.length + L0.length) (g12 : P.length ≤ k12 ∧ k12 < P.length + L0.length) (g18 : P.length ≤ k18 ∧ k18 < P.length + L0.length)
    (n1 : k7 ≠ k12) (n2 : k7 ≠ k18) (n3 : k12 ≠ k18)
    (p : Option (Nat × Int)) (gb : ∀ kb ab, p = some (kb, ab) → P.length ≤ kb ∧ kb < P.length + L0.length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18)
    (N n ks0 : Nat) (a0 : Int) (hq : SliceRef es 8 P n (some (ks0, a0))) (m : Nat → Nat) (s : Nat → Bytes) (q : Nat → Option (Nat × Int)) (d : Bytes)
    (hs : ∀ i, i < n → SliceRef sz al P (m i) (q i))
    (hbor : ∀ i, i < n → Fn1To o prog gp fp vp ns.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes ks0 (a0 + es * i)) P (vecPtr al (q i) ++ (u64Bytes (m i)).toList) P)
    (hext : ∀ i, i < n → ∀ A : List Allocation, (∃ L, A = P ++ L) → (k7 < A.length) → (∀ kb ab, p = some (kb, ab) → kb < A.length) →
      Fn2To o prog gp fp vp ns.Vec_extend_from_slice ⟨mutRefTy 24 8, 8, 8⟩ (sliceRefV sz al) unitV (ptrBytes k7 a7) (vecPtr al (q i) ++ (u64Bytes (m i)).toList)
        (vecMem al N k7 a7 p A (concatLen m i) (concatFill sz m s d i)) [] (vecMem al N k7 a7 p A (concatLen m (i + 1)) (concatFill sz m s d (i + 1))))
    (v0 v1 v13 v19 v2 v9 v10 : ThinPointer BasicProvenance) (spa : StackPopAction BasicMemory) (callers : List (StackFrame BasicMemory)) (out : String)
    (R : Machine BasicMemory → Prop) (hR : ∀ (J : List Allocation) (d18 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat), (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → d18.size = 8 →
      R (soloMachine prog gp fp vp (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) n (concatLen m n) (concatFill sz m s d n) d18 ++ J) acc
        (concatFrame (SliceConcat.___i64___concat ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) v0 v1 v13 v19 v2 v9 v10 k7 k12 k18 a7 a12 a18 spa 10 4 :: callers) out c)) :
    ∀ (j i : Nat) (J : List Allocation) (d18 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      i + j = n → d18.size = 8 → (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 1)
        R
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) i (concatLen m i) (concatFill sz m s d i) d18 ++ J) acc
          (concatFrame (SliceConcat.___i64___concat ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) v0 v1 v13 v19 v2 v9 v10 k7 k12 k18 a7 a12 a18 spa 6 0 :: callers) out c) := by
  minirust_open hb hp
  have hesA : ElemAlign 8 := .inr (.inr (.inr rfl))
  obtain ⟨sa0, als0, kks0, sl0, S0, sr0, hS0, hSl0, hae0, hsal0, has0, hszn0⟩ := id hq
  have hks0 : ks0 < P.length := (List.getElem?_eq_some_iff.mp hS0).1
  have hq1 : 0 < a0 + (es : Int) * n ∧ a0 + (es : Int) * n < 18446744073709551616 ∧ 0 < a0 := by
    obtain ⟨has1, has2, has3⟩ := has0
    have : (0 : Int) ≤ es * n := Int.mul_nonneg (by omega) (by omega)
    have : S0.length = (es : Int) * n := by exact_mod_cast hSl0
    omega
  have gb' : ∀ kb ab, p = some (kb, ab) → kb < (P ++ L0).length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18 := fun kb ab h => by
    obtain ⟨-, h1, h2⟩ := gb kb ab h; exact ⟨by simpa using h1, h2⟩
  intro j
  induction j with
  | zero =>
    intro i J d18 acc c hij hd18 hJ
    obtain rfl : i = n := by omega
    obtain ⟨M, hM⟩ : ∃ M, M = concatMem es ks0 a0 i al N k7 k12 k18 a7 a12 a18 p (P ++ L0) i (concatLen m i) (concatFill sz m s d i) d18 := ⟨_, rfl⟩
    have e12 : M[k12]? = some ⟨(ptrBytes ks0 (a0 + es * i) ++ ptrBytes ks0 (a0 + es * i)).toArray, a12, 8, .Stack, true, ()⟩ := by rw [hM]; exact concatMem_get12 (by simp; omega) n1 n3 gb'
    have e18 : M[k18]? = some ⟨d18, a18, 8, .Stack, true, ()⟩ := by rw [hM]; exact concatMem_get18 (by simp; omega) n2 gb'
    have hMl : M.length = P.length + L0.length := by rw [hM, concatMem_length]; simp
    rw [← hM]
    replace e12 : (M ++ J)[k12]? = _ := (List.getElem?_append_left (by omega)).trans e12
    replace e18 : (M ++ J)[k18]? = _ := (List.getElem?_append_left (by omega)).trans e18
    obtain ⟨B, hB⟩ : ∃ B, B = M ++ J := ⟨_, rfl⟩
    have hBl : P.length + L0.length ≤ B.length := by rw [hB, List.length_append]; omega
    rw [← hB] at e12 e18 ⊢
    have l12 : k12 < B.length := by omega
    have l18 : k18 < B.length := by omega
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd18
    have hNn := fun pre k r raddr x0 x1 acc cf callers nb ub c out => sliceIterNext_none_summary o prog gp fp vp ns.SliceIterNext pt es 8 h_SliceIterNext p_SliceIterNext hpt hes hesa hesA
      pre k r raddr x0 x1 acc cf callers nb ub c out k12 a12 .Stack [] [] (some (ks0, a0 + es * i))
    simp only [List.length_nil, List.nil_append, List.append_nil, vecPtr, vecAddr, Nat.cast_zero, Int.add_zero] at hNn
    obtain ⟨a1, ha1⟩ : ∃ a1, a1 = a0 + (es : Int) * i := ⟨_, rfl⟩
    rw [← ha1] at hq1 e12 hNn
    obtain ⟨hq10, hq11, hq12⟩ := hq1
    have hU : Unit → _ := fun _ => And.intro hM (And.intro hB (And.intro ha1 (And.intro hJ hR)))
    clear hM hB hMl ha1 hJ hR hs hbor hext hq hpt hsz hsz2 hal hes hesa gb hS0 hSl0 hae0 hsal0 has0 hszn0
    try simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [concatFrame, soloMachine, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at e12 ⊢
    try simp only [ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at hNn
    minirust_walk_to [SliceIterNext.Iter_next]
    minirust_call' hNn entering 2
    simp only [optPtrBytes_none] at ⊢
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_tidy
    minirust_walk_to_block 10 4
    obtain ⟨hM, hB, -, hJ, hR⟩ := hU ()
    subst hB
    rw [List.set_append_left _ _ (by rw [hM, concatMem_length]; simp; omega), hM, concatMem_set18 n2 gb', List.append_assoc] at ⊢
    refine Reaches.here (M := BasicMemory) (hR _ _ _ _ ?_ ?hsz)
    case hsz => rfl
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hJ b h
    · clear hb
      revert b h
      minirust_junk_parts
  | succ j ih =>
    intro i J d18 acc c hij hd18 hJ
    have hi : i < n := by omega
    have hMl : (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) i (concatLen m i) (concatFill sz m s d i) d18).length = P.length + L0.length := by rw [concatMem_length]; simp
    have e12 := concatMem_get12 (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (i := i) (len := concatLen m i) (d := concatFill sz m s d i) (d18 := d18) (A := P ++ L0)
      (by simp; omega) n1 n3 gb'
    have e18 := concatMem_get18 (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (i := i) (len := concatLen m i) (d := concatFill sz m s d i) (d18 := d18) (A := P ++ L0)
      (by simp; omega) n2 gb'
    have e18n := concatMem_get18 (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (i := i + 1) (len := concatLen m i) (d := concatFill sz m s d i)
      (d18 := #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]) (A := P ++ L0)
      (by simp; omega) n2 gb'
    have hM1 := concatMem_set (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (i := i) (len := concatLen m i) (d := concatFill sz m s d i) (d18 := d18) (A := P ++ L0)
      n1 n2 n3 gb' (i + 1) #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]
    obtain ⟨L1, hL1⟩ := concatMem_prefix (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (i := i + 1) (len := concatLen m i) (d := concatFill sz m s d i)
      (d18 := #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]) (L0 := L0) (p := p) g7.1 g12.1 g18.1 (fun kb ab h => (gb kb ab h).1)
    obtain ⟨L2, hL2⟩ := concatMem_prefix (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (i := i) (len := concatLen m i) (d := concatFill sz m s d i)
      (d18 := d18) (L0 := L0) (p := p) g7.1 g12.1 g18.1 (fun kb ab h => (gb kb ab h).1)
    have e7 := concatMem_get7 (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (k12 := k12) (k18 := k18) (p := p) (i := i + 1) (len := concatLen m i) (d := concatFill sz m s d i)
      (d18 := #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]) (A := P ++ L0) (k7 := k7) (by simp; omega)
    have e7' := concatMem_get7 (es := es) (ks0 := ks0) (a0 := a0) (n := n) (al := al) (N := N) (a7 := a7) (a12 := a12) (a18 := a18) (k12 := k12) (k18 := k18) (p := p) (i := i) (len := concatLen m i) (d := concatFill sz m s d i)
      (d18 := d18) (A := P ++ L0) (k7 := k7) (by simp; omega)
    have hE := hext i hi (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) (i + 1) (concatLen m i) (concatFill sz m s d i) #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]) ⟨L1, hL1⟩ (by rw [concatMem_length]; simp; omega)
      (fun kb ab h => by rw [concatMem_length]; exact (gb' kb ab h).1)
    rw [vecMem_concatMem gb', vecMem_concatMem gb'] at hE
    have hBo := (hbor i hi).append L1
    rw [← hL1] at hBo
    have hSq := ((hq.part hesa i (j + 1) (by omega)).append L2)
    rw [← hL2] at hSq
    have hSq1 := ((hq.part hesa i (j + 1) (by omega)).append L1)
    rw [← hL1] at hSq1
    have hSs := (hs i hi).append L1
    rw [← hL1] at hSs
    have hsame : (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) (i + 1) (concatLen m i) (concatFill sz m s d i) #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] ++ J)[ks0]? =
        (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) i (concatLen m i) (concatFill sz m s d i) d18 ++ J)[ks0]? := by
      rw [hL1, hL2, List.append_assoc, List.append_assoc, List.getElem?_append_left hks0, List.getElem?_append_left hks0]
    have hM2l : (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) (i + 1) (concatLen m (i + 1)) (concatFill sz m s d (i + 1)) #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]).length = P.length + L0.length := by rw [concatMem_length]; simp
    have hM1l : (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) (i + 1) (concatLen m i) (concatFill sz m s d i) #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]).length = P.length + L0.length := by rw [concatMem_length]; simp
    replace ih := fun J acc c h => ih (i + 1) J #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] acc c (by omega) rfl h
    generalize concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) i (concatLen m i) (concatFill sz m s d i) d18 = M at *
    generalize concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) (i + 1) (concatLen m i) (concatFill sz m s d i) #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] = M1 at *
    generalize concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) (i + 1) (concatLen m (i + 1)) (concatFill sz m s d (i + 1)) #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] = M2 at *
    replace e12 : (M ++ J)[k12]? = _ := (List.getElem?_append_left (by omega)).trans e12
    replace e18 : (M ++ J)[k18]? = _ := (List.getElem?_append_left (by omega)).trans e18
    replace e7' : (M ++ J)[k7]? = _ := (List.getElem?_append_left (by omega)).trans e7'
    replace e7 : (M1 ++ J)[k7]? = _ := (List.getElem?_append_left (by omega)).trans e7
    replace e18n : (M1 ++ J)[k18]? = _ := (List.getElem?_append_left (by omega)).trans e18n
    replace hM1 := congrArg (· ++ J) hM1
    try dsimp only at hM1
    rw [← List.set_append_left _ _ (by simp; omega), ← List.set_append_left _ _ (by omega)] at hM1
    replace hSq := hSq.append J
    replace hSq1 := hSq1.append J
    replace hSs := hSs.append J
    replace hBo := hBo.append J
    replace hE := hE.append J
    have hJl : (M ++ J).length = P.length + L0.length + J.length := by rw [List.length_append]; omega
    have hJl1 : (M1 ++ J).length = P.length + L0.length + J.length := by rw [List.length_append]; omega
    have hJl2 : (M2 ++ J).length = P.length + L0.length + J.length := by rw [List.length_append]; omega
    clear hMl hM1l hM2l
    generalize M ++ J = B at *
    generalize M1 ++ J = B1 at *
    obtain ⟨B2, hB2⟩ : ∃ B2, B2 = M2 ++ J := ⟨_, rfl⟩
    rw [← hB2] at hE hJl2
    have hBl : Unit → B1.length = B2.length := fun _ => by omega
    have hN := fun pre k r raddr x0 x1 acc cf callers nb ub c out => sliceIterNext_some_summary o prog gp fp vp ns.SliceIterNext pt es 8 h_SliceIterNext p_SliceIterNext hpt hes hesa hesA
      pre k r raddr x0 x1 acc cf callers nb ub c out k12 a12 .Stack [] [] ks0 (a0 + es * i) j
    have q1 : a0 + (es : Int) * i + es = a0 + es * ((i + 1 : Nat) : Int) := by push_cast; rw [Int.mul_add, Int.mul_one]; omega
    have q2 : a0 + (es : Int) * i + es * ((j : Int) + 1) = a0 + es * (n : Int) := by rw [show (n : Int) = i + ((j : Int) + 1) by omega, Int.mul_add (es : Int) i ((j : Int) + 1)]; omega
    simp only [q1, q2, List.length_nil, List.nil_append, List.append_nil, Nat.cast_zero, Int.add_zero] at hN
    -- the pointers by name
    obtain ⟨as1, als1, kks1, sl1, S1, sr1, hS1, hSl1, hae1, hsal1, ⟨hb1, hb2, hb3⟩, hszn1⟩ := id hSq
    have hS1' := hsame.trans hS1
    have hesS : (es : Int) ≤ S1.length := by
      have h := Nat.mul_le_mul_left es (show 1 ≤ j + 1 by omega)
      rw [Nat.mul_one, ← hSl1] at h; exact_mod_cast h
    have hes3 : (es : Int) < 9223372036854775808 := by
      have h := Nat.mul_le_mul_left es (show 1 ≤ j + 1 by omega)
      omega
    have l7 : k7 < B.length := by omega
    have l12 : k12 < B.length := by omega
    have l18 : k18 < B.length := by omega
    have l0 : ks0 < B.length := by omega
    have l7' : k7 < B1.length := by omega
    have l18' : k18 < B1.length := by omega
    have l0' : ks0 < B1.length := by omega
    have x1 : ks0 ≠ k12 := by omega
    have x2 : ks0 ≠ k18 := by omega
    have x3 : ks0 ≠ k7 := by omega
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd18
    obtain ⟨ai, hai⟩ : ∃ ai, ai = a0 + (es : Int) * i := ⟨_, rfl⟩
    obtain ⟨ai1, hai1⟩ : ∃ ai1, ai1 = a0 + (es : Int) * ((i + 1 : Nat) : Int) := ⟨_, rfl⟩
    obtain ⟨an, han⟩ : ∃ an, an = a0 + (es : Int) * (n : Int) := ⟨_, rfl⟩
    simp only [← hai, ← hai1, ← han] at *
    obtain ⟨-, ⟨pb, hpb⟩, _, lsb, blb, stb, rfl, hnb, hBo⟩ := hBo
    obtain ⟨-, ⟨pe, hpe⟩, _, lse, ble, ste, rfl, hne, hE⟩ := hE
    dsimp only [sliceRefV, unitV, Run1, Run2, Behind] at *
    have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
    have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
    have ep := hal.pow2
    have ez : (al : Int) % al = 0 := Int.emod_self
    subst hae1
    have hU : Unit → _ := fun _ => And.intro hij (And.intro hJ (And.intro hB2 ih))
    have hmk := Ty.meta_kind_of_sized hpt
    simp only [T, x86_64] at hpt
    clear hsame hSq1 hs hbor hext hq hS0 hSl0 hae0 hsal0 has0 hszn0 hq1 hai hai1 han q1 q2 hL1 hL2 hSl1 hszn1 gb gb' hij hJ hB2 hR ih hsz2 hes hesA
    simp only [FnIn, FnAt, Map.get?] at *
    simp only [concatFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at e12 hN hM1 ⊢
    minirust_facts
    minirust_walk_to [SliceIterNext.Iter_next]
    minirust_call' hN entering 2
    rw [List.set_append_left _ _ l12] at ⊢
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to_block 9 0
    try rw [hM1] at ⊢
    rw [show B.length = B1.length by omega] at ⊢
    clear hN hM1 e12 e18 e18n hSq
    have fin : ∀ L : List Allocation, (∀ a ∈ L, a.live = false ∧ a.kind = .Stack) → ∀ acc c, _ := fun L hL acc c => by
      obtain ⟨-, hJ, hB2, ih⟩ := hU ()
      have h := ih (J ++ L) acc c (by
        intro b hb
        rcases List.mem_append.mp hb with h | h
        · exact hJ b h
        · exact hL b h)
      rw [← List.append_assoc, ← hB2] at h
      exact h
    clear hU
    simp only [concatFrame, soloMachine, u64Bytes, List.cons_append, List.nil_append] at fin
    rcases hqi : q i with _ | ⟨kq, pq⟩
    · rw [hqi] at hSs hBo hE
      have hm0 : m i = 0 := hSs
      simp only [hm0] at hBo hE
      minirust_facts
      simp only [vecPtr, Nat.cast_zero, u64Bytes_align hal, u64Bytes_zero] at hBo hE
      simp only [alignBytes, List.replicate_succ, List.replicate_zero, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at hBo hE
      minirust_walk_to [MiniRust.refFn]
      minirust_call2 hBo entering 2
      simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [MiniRust.fn2]
      minirust_call2 hE entering 3
      rw [hBl ()] at ⊢
      simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to_block 6 0
      refine fin _ ?_ _ _
      minirust_junk_parts
    · rw [hqi] at hSs hBo hE
      obtain ⟨as2, als2, kks2, sl2, S2, sr2, hS2, hSl2, rfl, hsal2, ⟨hc1, hc2, hc3⟩, hszn2⟩ := hSs
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := sizeFacts hsz hszn2
      have hS2l : ((S2.length : Nat) : Int) = sz * (m i : Int) := by exact_mod_cast hSl2
      have hS2m : (S2.length : Int) ≤ (m i : Int) * sz ∧ (m i : Int) * sz ≤ S2.length := by rw [hS2l, Int.mul_comm]; exact ⟨Int.le_refl _, Int.le_refl _⟩
      obtain ⟨hS2m1, hS2m2⟩ := hS2m
      minirust_facts
      simp only [vecPtr, u64Bytes, ptrBytes, Int.toNat_natCast, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at hBo hE
      minirust_walk_to [MiniRust.refFn]
      minirust_call2 hBo entering 2
      simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [MiniRust.fn2]
      minirust_call2 hE entering 3
      rw [hBl ()] at ⊢
      simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to_block 6 0
      refine fin _ ?_ _ _
      minirust_junk_parts

end MiniRust.Library
