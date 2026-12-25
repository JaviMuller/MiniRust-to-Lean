import AV0055.Collect

/-! AV-0055: `drop_ring` and `from_ring`. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

minirust_generic_library DropRing from "program.json" fn 8 uses DropVec

/-- **`drop_in_place::<Ring<i64>>`**: the buffer is freed. -/
theorem drop_ring (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropRing.Names) (hb : DropRing.Body prog ns) (hp : DropRing.Ptrs fp ns)
    (nsN : DropSliceNop.Names) (hbN : DropSliceNop.Body prog nsN i64T 8 8) (hpN : DropSliceNop.Ptrs fp nsN)
    (hn : ns.DropVec.ptr_drop_in_place_103 = nsN.ptr_drop_in_place)
    (pre : List Allocation) (kr kb : Nat) (ar ab : Int) (cap : Nat) (n hd sz : Int) (d : Bytes)
    (hR : pre[kr]? = some ⟨(ringBytes cap (ptrBytes kb ab) n hd sz).toArray, ar, 8, .Stack, true, ()⟩) (har : LocalAddr ar 8 40)
    (hB : VecBuf 8 8 pre cap (some (kb, ab)) d) (hrb : kr ≠ kb) (hn0 : 0 ≤ n) (hnc : n ≤ cap) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kr ar pre (vecFree pre 8 (some (kb, ab)) d) := by
  minirust_open hb hp
  have hs := dropSliceNop o prog gp fp vp nsN i64T 8 8 hbN hpN rfl (by decide) (by decide) (.inr (.inr (.inr rfl))) pre (some (kb, ab)) cap n d hB hn0 hnc
  rw [← hn] at hs
  have hv := dropVec o prog gp fp vp ns.DropVec 8 8 h_DropVec p_DropVec (by decide) (by decide) (.inr (.inr (.inr rfl))) kr ar .Stack .Stack []
    ((u64Bytes hd).toList ++ (u64Bytes sz).toList) [] ((u64Bytes hd).toList ++ (u64Bytes sz).toList) pre pre (some (kb, ab)) cap n d
    (by simpa [ringBytes, vecPtr] using hR) (by simpa [ringBytes, vecPtr] using hR) rfl rfl rfl har (by rintro _ _ ⟨⟩; exact hrb) hn0 hnc hB hs
  refine ⟨⟨_, by constructor <;> assumption⟩, by simp, DropRing.ptr_drop_in_place ns, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hv := hv.append L
  replace hR := getElem?_append_of_some (l₂ := L) hR
  generalize hF : vecFree pre 8 (some (kb, ab)) d ++ L = F at *
  generalize pre ++ L = pre at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, f1, ls1, bl1, st1, hfe, hf1, hc1⟩ := hv
  obtain rfl := FnIn.inj hf1 h_DropVec.ptr_drop_in_place
  have hst : (5 : Nat) = st1 := congrArg (fun g => g.start.id) hfe
  subst hst
  clear hfe hf1
  obtain ⟨r1, r2, r3⟩ := har
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at hc1
  simp only [ringBytes, vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hR
  simp only [ptrBytes] at hc1 ⊢
  minirust_facts
  simp only [dropFrame1, soloMachine] at ⊢
  minirust_steps_to_top [DropVec.ptr_drop_in_place]
  minirust_call2 hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      true_and]
    repeat' apply And.intro
    all_goals assumption)

/-- `drop_ring` for any memory. -/
theorem drop_ring_at (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropRing.Names) (hb : DropRing.Body prog ns) (hp : DropRing.Ptrs fp ns)
    (nsN : DropSliceNop.Names) (hbN : DropSliceNop.Body prog nsN i64T 8 8) (hpN : DropSliceNop.Ptrs fp nsN)
    (hn : ns.DropVec.ptr_drop_in_place_103 = nsN.ptr_drop_in_place) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kr kb : Nat) (ar ab : Int) (cap : Nat) (n hd sz : Int) (d : Bytes),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kr]? = some ⟨(ringBytes cap (ptrBytes kb ab) n hd sz).toArray, ar, 8, .Stack, true, ()⟩ → LocalAddr ar 8 40 →
      VecBuf 8 8 pre cap (some (kb, ab)) d → kr ≠ kb → 0 ≤ n → n ≤ cap →
      Reaches o (CallExitZ prog gp fp vp (vecFree pre 8 (some (kb, ab)) d) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kr ar).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (DropRing.ptr_drop_in_place ns) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out kr kb ar ab cap n hd sz d hk h0 h1 hR har hB hrb hn0 hnc
  obtain ⟨-, -, f, ls, bl, st, hf, hfn, H⟩ := drop_ring o prog gp fp vp ns hb hp nsN hbN hpN hn pre kr kb ar ab cap n hd sz d hR har hB hrb hn0 hnc
  obtain rfl := FnIn.inj hfn hb.ptr_drop_in_place
  have hst : (2 : Nat) = st := congrArg (fun g => g.start.id) hf
  subst hst
  simpa only [List.append_nil] using H [] k x0 x1 acc cf callers nb ub c out (by simpa using hk) h0 h1

minirust_generic_library FromRing from "program.json" fn 7 uses VecLen, IterMap, Collect, DropRing

/-- **`from_ring(r)`**, the ring not empty: its elements in a new buffer; the ring's buffer is freed. -/
theorem from_ring_ne (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromRing.Names) (hb : FromRing.Body prog ns) (hp : FromRing.Ptrs fp ns)
    (nsK : Clo.Names) (H : CollectFns prog fp ns.Collect nsK)
    (nsN : DropSliceNop.Names) (hbN : DropSliceNop.Body prog nsN i64T 8 8) (hpN : DropSliceNop.Ptrs fp nsN)
    (hnN : ns.DropRing.DropVec.ptr_drop_in_place_103 = nsN.ptr_drop_in_place)
    (ys : List Int) (hys : ∀ y ∈ ys, I64 y) (hd m : Nat) (hh : hd < ys.length) (h0m : 0 < m) (hm : m ≤ ys.length)
    (hmb : 8 * m < OBJECT_BYTES_SUP) (hyb : ys.length ≤ VEC_WORDS_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int) (cap : Nat) (sp : Bytes),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 40 →
      VecBuf 8 8 pre cap (some (kb, ab)) (i64Data ys ++ sp) → kb ≠ r →
      Reaches o (fun m' => ∃ (kn : Nat) (an : Int), k ≤ kn ∧ (LocalAddr an 8 (8 * m) ∧ Fresh pre an (8 * m)) ∧
          CallExitH prog gp fp vp (vecFree pre 8 (some (kb, ab)) (i64Data ys ++ sp)) r raddr 8
            (vecHdr m (ptrBytes kn an) m ++ (u64Bytes ys.length).toList).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(i64Data (ringList ys hd m)).toArray, an, 8, .Heap, true, ()⟩) cf callers nb out m')
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ringBytes cap (ptrBytes kb ab) ys.length hd m).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FromRing.translation_from_ring ns) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab cap sp hk hslot hr h0 h1 hB hkr
  subst hk
  minirust_open hb hp
  dsimp only [FromRing.c0, FromRing.c1, FromRing.c2, FromRing.c3, FromRing.c4, FromRing.c5, FromRing.c6, FromRing.c7, FromRing.c8, FromRing.c9, FromRing.c10] at *
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have hszI : (32 : Int) ≤ (data.size : Int) := by omega
  have hkl : kb < pre.length := hB.lt_length kb ab rfl
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, hab, hdl⟩ := hB
  have hdl' := hdl
  simp only [List.length_append, i64Data_length] at hdl'
  have hLn := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecLen_summary o prog gp fp vp ns.VecLen _ h_VecLen p_VecLen 8 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack []
      ((u64Bytes hd).toList ++ (u64Bytes m).toList) (some (kb, ab)) cap ys.length
  have hMp := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kc ac =>
    map_ring o prog gp fp vp ns.IterMap h_IterMap p_IterMap m (by omega) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (pre.length + 1) kc x1 ac
      cap ys.length hd m ys.length kb ab
  have hCo := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kc ac =>
    collect_ring o prog gp fp vp ns.Collect nsK H ys hys hd m hh h0m hm hmb hyb pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
      (pre.length + 1) kc kb x1 ac ab cap sp
  have hDr := fun pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    drop_ring_at o prog gp fp vp ns.DropRing h_DropRing p_DropRing nsN hbN hpN hnN pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) kb x1 ab
      cap ys.length hd m (i64Data ys ++ sp)
  have g1 : (0 : Int) < m := by omega
  have g2 : (m : Int) < U64_MOD := by omega
  have g3 : (hd : Int) < U64_MOD := by omega
  have g4 : (ys.length : Int) ≤ cap := by omega
  have g5 : (ys.length : Int) ≤ VEC_WORDS_MAX := by omega
  have g6 : (0 : Int) ≤ hd := by omega
  have g7 : (0 : Int) < ys.length := by omega
  clear hdl'
  generalize i64Data ys ++ sp = d at *
  generalize (ys.length : Int) = n at *
  generalize (hd : Int) = h at *
  generalize (m : Int) = mi at *
  have hbox : BoxAddr x1 40 := h1
  simp only [cloEnv, ringBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_assoc, Nat.cast_ofNat] at hLn hMp hCo hDr ⊢
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  minirust_call2 hLn entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [IterMap.Range_map]
  minirust_call2 hMp entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [Collect.Map_collect]
  minirust_call_h hCo entering 2
  obtain ⟨kn, an, hkn, ⟨hal, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  subst hkn
  minirust_facts
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [DropRing.ptr_drop_in_place]
  minirust_call2 hDr entering 2
  simp only [soloMachine, vecFree_append hB0.lt_length] at ⊢
  have hR1 : (vecFree pre 8 (some (kb, ab)) d)[r]? = _ := (vecFree_get (hB0.ne_slot hslot)).trans hR
  have hlen1 : (vecFree pre 8 (some (kb, ab)) d).length = pre.length := vecFree_length ..
  clear hLn hMp hCo hDr hR hK hslot hB0
  generalize vecFree pre 8 (some (kb, ab)) d = m1 at *
  have hrl1 : r < m1.length := by omega
  simp only [← hlen1] at ⊢
  minirust_facts
  clear hszI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := arr32 hsz0
  minirust_step
  repeat minirust_step
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, by omega, ⟨hal, hfr⟩, ?_⟩
  subst hk0
  simp only [← hlen1] at ⊢
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

/-- **`from_ring(r)`**, the ring empty: an empty `Vec`; the ring's buffer is freed. -/
theorem from_ring_zero (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromRing.Names) (hb : FromRing.Body prog ns) (hp : FromRing.Ptrs fp ns)
    (nsK : Clo.Names) (H : CollectFns prog fp ns.Collect nsK)
    (nsN : DropSliceNop.Names) (hbN : DropSliceNop.Body prog nsN i64T 8 8) (hpN : DropSliceNop.Ptrs fp nsN)
    (hnN : ns.DropRing.DropVec.ptr_drop_in_place_103 = nsN.ptr_drop_in_place)
    (ys : List Int) (hys : ∀ y ∈ ys, I64 y) (hd : Nat) (hh : hd < ys.length) (hyb : ys.length ≤ VEC_WORDS_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int) (cap : Nat) (sp : Bytes),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 40 →
      VecBuf 8 8 pre cap (some (kb, ab)) (i64Data ys ++ sp) → kb ≠ r →
      Reaches o (CallExit prog gp fp vp (vecFree pre 8 (some (kb, ab)) (i64Data ys ++ sp)) r raddr 8
            (vecHdr 0 (vecPtr 8 none) 0 ++ (u64Bytes ys.length).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ringBytes cap (ptrBytes kb ab) ys.length hd 0).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FromRing.translation_from_ring ns) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab cap sp hk hslot hr h0 h1 hB hkr
  subst hk
  minirust_open hb hp
  dsimp only [FromRing.c0, FromRing.c1, FromRing.c2, FromRing.c3, FromRing.c4, FromRing.c5, FromRing.c6, FromRing.c7, FromRing.c8, FromRing.c9, FromRing.c10] at *
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have hszI : (32 : Int) ≤ (data.size : Int) := by omega
  have hkl : kb < pre.length := hB.lt_length kb ab rfl
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, hab, hdl⟩ := hB
  have hdl' := hdl
  simp only [List.length_append, i64Data_length] at hdl'
  have hLn := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecLen_summary o prog gp fp vp ns.VecLen _ h_VecLen p_VecLen 8 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack []
      ((u64Bytes hd).toList ++ (u64Bytes 0).toList) (some (kb, ab)) cap ys.length
  have hMp := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kc ac =>
    map_ring o prog gp fp vp ns.IterMap h_IterMap p_IterMap 0 (by decide) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (pre.length + 1) kc x1 ac
      cap ys.length hd 0 ys.length kb ab
  have hCo := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kc ac =>
    collect_ring0 o prog gp fp vp ns.Collect nsK H ys hys hd hh hyb pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
      (pre.length + 1) kc kb x1 ac ab cap sp
  have hDr := fun pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    drop_ring_at o prog gp fp vp ns.DropRing h_DropRing p_DropRing nsN hbN hpN hnN pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) kb x1 ab
      cap ys.length hd 0 (i64Data ys ++ sp)
  have g3 : (hd : Int) < U64_MOD := by omega
  have g4 : (ys.length : Int) ≤ cap := by omega
  have g5 : (ys.length : Int) ≤ VEC_WORDS_MAX := by omega
  have g6 : (0 : Int) ≤ hd := by omega
  have g7 : (0 : Int) < ys.length := by omega
  clear hdl'
  generalize i64Data ys ++ sp = d at *
  generalize (ys.length : Int) = n at *
  generalize (hd : Int) = h at *
  have hbox : BoxAddr x1 40 := h1
  simp only [cloEnv, ringBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_assoc, Nat.cast_ofNat] at hLn hMp hCo hDr ⊢
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  minirust_call2 hLn entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [IterMap.Range_map]
  minirust_call2 hMp entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [Collect.Map_collect]
  minirust_call2 hCo entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_top [DropRing.ptr_drop_in_place]
  minirust_call2 hDr entering 2
  simp only [soloMachine, vecFree_append hB0.lt_length] at ⊢
  have hR1 : (vecFree pre 8 (some (kb, ab)) d)[r]? = _ := (vecFree_get (hB0.ne_slot hslot)).trans hR
  have hlen1 : (vecFree pre 8 (some (kb, ab)) d).length = pre.length := vecFree_length ..
  clear hLn hMp hCo hDr hR hK hslot hB0
  generalize vecFree pre 8 (some (kb, ab)) d = m1 at *
  have hrl1 : r < m1.length := by omega
  simp only [← hlen1] at ⊢
  minirust_facts
  clear hszI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := arr32 hsz0
  minirust_step
  repeat minirust_step
  minirust_return_any

end MiniRust.VGTest.AV0055
