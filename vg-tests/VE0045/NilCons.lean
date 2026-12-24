import VE0045.Digits

/-! VE-0045, `add_aux` with digits in the second slice only. -/

namespace MiniRust.VGTest.VE0045
open MiniRust MiniRust.Entry MiniRust.Library
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
set_option maxHeartbeats 0
set_option maxRecDepth 100000

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- One slice empty. -/
theorem add_nil_cons (ns : AddAux.Names) (hb : AddAux.Body prog ns) (hp : AddAux.Ptrs fp ns) (hg0 : GlobOk gp ns.g1) (a : Nat) (l : List Nat)
    (ih : AddSpec o prog gp fp vp ns [] l) : AddSpec o prog gp fp vp ns [] (a :: l) := by
  intro cy pre k r raddr x0 x1 x2 x3 acc cf callers nb ub ch out j1 q1 j2 q2 s hk hslot hr h0 h1 h2 h3 hc hd1 hd2 hs1 hs2 hr1 hr2 hroom
  subst hk
  minirust_open hb hp
  delta AddAux.c0 AddAux.c1 AddAux.c2 AddAux.c3 AddAux.c4 AddAux.c5 AddAux.c6 AddAux.c7 AddAux.c8 AddAux.c9 AddAux.c10 AddAux.c11 AddAux.c12 AddAux.c13 AddAux.c14 AddAux.c15 at *
  minirust_only [AddAux.translation_add_aux]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  obtain ⟨ag, kg, hg, hag, hag'⟩ := hg0
  have ha : a < 10 := hd2 a List.mem_cons_self
  have hd' : ∀ a ∈ l, a < 10 := fun x hx => hd2 x (List.mem_cons_of_mem _ hx)
  have ht := hs2.tail
  obtain ⟨sa, als, kd, dl, D, dr, rfl, hD, hl, e13, e11⟩ := hs2.cons
  obtain ⟨e3, e4, -, -⟩ := hs1
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at e3 e4
  have hj := hr2 (by simp)
  have sA := fun L k' r' ra' x0' x1' x2' acc' cf' cs' nb' ub' c' out' i1 i2 i3 i4 i5 i6 (i7 : j2 ≠ r') =>
    u8RefAdd_summary o prog gp fp vp ns.U8RefAdd h_U8RefAdd p_U8RefAdd (pre ++ L) k' r' ra' x0' x1' x2' acc' cf' cs' nb' ub' c' out'
      j2 sa als kd dl (D ++ dr) (a : Int) (cy : Int) i1 i2 i3 i4 i5 i6
      (getElem?_append_of_some e11) e13 i7 (by omega) (by omega) (by omega)
  clear hr1 hr2 hd1 hd2 hs2 hslot
  simp only [List.length_append] at e13
  simp only [byteOf, List.append_assoc, List.cons_append, List.nil_append] at e11
  minirust_facts
  simp only [soloMachine, List.length_cons, List.length_nil, ptrBytes, u64Bytes, dig, byteOf, List.toList_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_to_block 0 0
  minirust_steps_to_block 0 3
  have hfr4 := Fresh.of_noOverlap (pre := pre) (sz := 32) (n := 32) (by assumption) rfl
  minirust_walk_to [U8RefAdd._u8_add]
  minirust_call' sA entering 3
  simp only [soloMachine, byteOf] at ⊢
  minirust_tidy
  minirust_walk_to [AddAux.translation_add_aux]
  as_aux_lemma =>
    have hx : ((a + cy) % 10) < 10 := by omega
    obtain ⟨R, hR0⟩ : ∃ R, R = addAux [] l ((a + cy) / 10) := ⟨_, rfl⟩
    have hI := fun (L : List Allocation) (k' r' : Nat) (ra' x0' x1' x2' x3' : Int) (acc' : List Access) (cf' : StackFrame BasicMemory)
        (cs' : List (StackFrame BasicMemory)) (nb' : BbName) (ub' : Option BbName) (c' : Nat) (out' : String) (dd : Array (AbstractByte BasicProvenance)) (a4 : Int)
        i1 i2 i3 i4 i5 i6 i7 (i8 : j2 ≠ r') (i10 : L[60]? = some ⟨dd, a4, 8, .Stack, true, ()⟩) (i11 : dd.size = 32) (i12 : Fresh pre a4 32)
        (i13 : 0 ≤ a4) (i14 : a4 + 32 ≤ 18446744073709551616) =>
      ih ((a + cy) / 10) (pre ++ L) k' r' ra' x0' x1' x2' x3' acc' cf' cs' nb' ub' c' out' kg ag j2 _ (32 + s) i1 i2 i3 i4 i5 i6 i7 (by omega)
        (fun _ h => nomatch h) hd' ⟨hag, by simpa using hag', by decide, fun h => absurd rfl h⟩ (ht.append L) (fun h => absurd rfl h) (fun _ => i8)
        (by have h := hroom.push i10 (by rw [i11]; exact i12) i13 (by rw [i11]; exact i14); rwa [i11] at h)
    simp only [← hR0, List.length_nil, dig, byteOf] at hI
    minirust_split_allocs 4
    minirust_call_h hI entering 4
    obtain ⟨hsz, p, cap, d, J, accs, chs, hcap, hd, hbuf, rfl⟩ := hexit
    have hcl := hbuf.cap_le
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hbuf
    clear hI hroom
    simp only [addAux_nil_cons, ← hR0] at ⊢
    generalize hn : R.length = n at hsz hcap hd ⊢
    clear hR0
    rcases p with _ | ⟨kb, ab⟩
    · as_aux_lemma =>
        obtain ⟨rfl, rfl, hJ⟩ := id hbuf
        obtain rfl : n = 0 := by omega
        clear hd
        obtain rfl : R = [] := List.length_eq_zero_iff.mp hn
        simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        minirust_store
        minirust_walk_to [VecInsert1.Vec_insert]
        as_aux_lemma =>
          have sI := fun pre' k' r' ra' x0' x1' x2' x3' acc' cf' cs' nb' ub' c' out' (kx : Nat) (ax : Int) (kd : AllocationKind) i1 i2 i3 i4 i5 i6 i7 i8 i9 i10
               =>
            insert0_summary o prog gp fp vp ns.VecInsert1 _ _ (by assumption) (by assumption) (by decide) (by decide) ((a + cy) % 10) hx pre' k' r' ra' x0' x1' x2' x3' acc' cf' cs' nb' ub' c' out'
              kx ax kd none 0 0 [] i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 (fun _ _ e => nomatch e) ⟨rfl, rfl⟩ hcap (by omega)
          simp only [dig, byteOf] at sI
          minirust_call_h sI entering 4
          obtain ⟨X, J2, kb', ab', cap', d', accs', chs', hc1, hc2, hdl', hab', htk, hcase, rfl⟩ := hexit
          obtain ⟨-, hB⟩ : X.live = false ∧ _ := hcase.resolve_left fun h => nomatch h.1
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hB
          clear hcase hbuf
          obtain ⟨-, hb1, hb2⟩ := id hab'
          simp only [setB, soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
          minirust_store
          minirust_tidy
          minirust_walk_to []
          refine Reaches.here (M := BasicMemory) (AddExit.of_bytes (R := ((a + cy) % 10) :: []) (s := s) (cap := cap') (p := some (kb', ab')) (d := d') prog gp fp vp (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
            (addExit_cons (by simp) (by rw [hn]; exact htk)) ?_ rfl ?_)
          · buf_strip
            exact hB.cast (by first | omega | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]; omega))
          · simp only [hn, List.length_cons, vecHdr, vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc]
            try rfl
    · as_aux_lemma =>
        obtain ⟨hc0, -, hdl, hab, j, hkb, hj, hoth⟩ := id hbuf
        obtain ⟨-, ha1, ha2⟩ := id hab
        clear hbuf
        -- behind a binder, so that the walk does not rewrite `kb` with it
        have hkbU := fun _ : Unit => hkb
        clear hkb
        simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        minirust_store
        minirust_walk_to [VecInsert1.Vec_insert]
        as_aux_lemma =>
          have hkb := hkbU ()
          clear hkbU
          have sI := fun pre' k' r' ra' x0' x1' x2' x3' acc' cf' cs' nb' ub' c' out' (kx : Nat) (ax : Int) (kd : AllocationKind) i1 i2 i3 i4 i5 i6 i7 i8 i9 i10
              (i11 : kx ≠ kb) i12 =>
            insert0_summary o prog gp fp vp ns.VecInsert1 _ _ (by assumption) (by assumption) (by decide) (by decide) ((a + cy) % 10) hx pre' k' r' ra' x0' x1' x2' x3' acc' cf' cs' nb' ub' c' out'
              kx ax kd (some (kb, ab)) cap n d i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 (fun _ _ e => by cases e; exact i11) i12 hcap (by omega)
          simp only [dig, byteOf] at sI
          minirust_call_h sI entering 4
          obtain ⟨X, J2, kb', ab', cap', d', accs', chs', hc1, hc2, hdl', hab', htk, hcase, rfl⟩ := hexit
          have hK := ins_some hj hoth hkb (by omega) hc2 hdl' hab' hcase
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hK
          have hkbl : j < J.length := (List.getElem?_eq_some_iff.mp hj).1
          clear hcase
          obtain ⟨-, hb1, hb2⟩ := id hab'
          simp only [setB, soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
          minirust_store
          have hset : ∀ i, i = j → J.set i X = J.set j X := by rintro _ rfl; rfl
          obtain ⟨K, hK0⟩ : ∃ K, K = J.set j X := ⟨_, rfl⟩
          have hKl : K.length = J.length := by rw [hK0, List.length_set]
          simp (disch := omega) only [hset] at ⊢
          simp only [← hK0] at hK ⊢
          -- one name for the length, so that the walk finds what lies behind `K`
          simp only [← hKl] at hK ⊢
          clear hset hK0 hj hoth hkb hkbl hKl
          minirust_tidy
          minirust_walk_to []
          refine Reaches.here (M := BasicMemory) (AddExit.of_bytes (R := ((a + cy) % 10) :: R) (s := s) (cap := cap') (p := some (kb', ab')) (d := d') prog gp fp vp (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
            (addExit_cons (by rw [hn]; exact hd) (by rw [hn]; exact htk)) ?_ rfl ?_)
          · rcases hK with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · buf_strip
              exact BufIn.right (by all_dead) (h1.cast (by first | omega | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]; omega)))
            · buf_strip
              exact h2.cast (by first | omega | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]; omega))
          · simp only [hn, List.length_cons, vecHdr, vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc]
            try rfl

end

end MiniRust.VGTest.VE0045
