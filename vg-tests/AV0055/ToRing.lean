import AV0055.Defs

/-! AV-0055: `to_ring`, with and without a new buffer. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

minirust_generic_library ToRing from "program.json" fn 5 uses VecLen, I64Default, VecResize

theorem i64Data_app (xs ys : List Int) : i64Data (xs ++ ys) = i64Data xs ++ i64Data ys := by simp [i64Data]

theorem i64Data_replicate (n : Nat) : (List.replicate n (i64Bytes 0)).flatten = i64Data (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, i64Data_cons]

/-- The buffer that `resize` leaves: the old elements, then zeros, then spare bytes. -/
theorem fill_zero (xs : List Int) (n : Nat) (u : Bytes) (hu : 8 * n ≤ u.length) :
    fillBytes (i64Data xs ++ u) (i64Bytes 0) (8 * xs.length) n = i64Data (xs ++ List.replicate n 0) ++ u.drop (8 * n) := by
  have hl := i64Data_length xs
  unfold fillBytes
  rw [i64Data_replicate, i64Data_app, List.take_left' hl, show (i64Bytes 0 : Bytes).length = 8 from rfl, ← List.drop_drop, List.drop_left' hl,
    Nat.mul_comm n 8]

/-- **`to_ring(rb)`**, the capacity equal to the length: the buffer stays where it is. -/
theorem to_ring_eq (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToRing.Names) (hb : ToRing.Body prog ns) (hp : ToRing.Ptrs fp ns)
    (xs : List Int) (hM : (xs.length : Int) ≤ VEC_WORDS_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 32 →
      VecBuf 8 8 pre xs.length (some (kb, ab)) (i64Data xs) → kb ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ringBytes xs.length (ptrBytes kb ab) xs.length 0 xs.length).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr xs.length (ptrBytes kb ab) xs.length ++ (u64Bytes xs.length).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (ToRing.translation_to_ring ns) 8 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab hk hslot hr h0 h1 hB hkr
  subst hk
  minirust_open hb hp
  dsimp only [ToRing.c0, ToRing.c1, ToRing.c2, ToRing.c3, ToRing.c4, ToRing.c5, ToRing.c6] at *
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have hszI : (40 : Int) ≤ (data.size : Int) := by omega
  have hkl : kb < pre.length := hB.lt_length kb ab rfl
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, hab, hdl⟩ := hB
  have hLn := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecLen_summary o prog gp fp vp ns.VecLen _ h_VecLen p_VecLen 8 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack []
      (u64Bytes xs.length).toList (some (kb, ab)) xs.length xs.length
  have hDf := i64Default_summary o prog gp fp vp ns.I64Default h_I64Default p_I64Default
  have hT : TypedBytes i64T (.Int 0) (i64Bytes 0) := TypedBytes.int (it := ⟨.Signed, 8⟩) (encodeInt_i64 (by decide)) (by decide)
  have hRs := fun pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kx' ax' =>
    vecResize_shrink_summary o prog gp fp vp ns.VecResize i64T _ 8 8 h_VecResize p_VecResize (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl (by decide)
      (.Int 0) (i64Bytes 0) rfl hT xs.length hM pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kx' ax' .Stack [] []
      (some (kb, ab)) xs.length xs.length (i64Data xs)
  have g3 : (0 : Int) < xs.length := by omega
  have g5 : (xs.length : Int) < U64_MOD := by omega
  generalize i64Data xs = d at *
  generalize (xs.length : Int) = n at *
  have hbox : BoxAddr x1 32 := h1
  simp only [vecPtr, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero] at hLn hRs
  simp only [vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hLn hRs ⊢
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hRs
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  minirust_call2 hLn entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [I64Default.i64_default]
  minirust_call2 hDf entering 1
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_tidy
  minirust_steps_to [VecResize.Vec_resize]
  minirust_call2 hRs entering 4
  simp only [soloMachine] at ⊢
  minirust_tidy
  clear hszI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, rfl⟩ := arr40 hsz0
  repeat minirust_step
  minirust_return_any

/-- **`to_ring(rb)`**, the capacity above the length: a new buffer with zeros behind the elements; the old one is freed. -/
theorem to_ring_grow (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToRing.Names) (hb : ToRing.Body prog ns) (hp : ToRing.Ptrs fp ns)
    (hcl : RefCallTo o prog gp fp vp ns.VecResize.ExtendWith.impls_clone 8 8 i64T 8 8 (i64Bytes 0) (i64Bytes 0))
    (xs : List Int) (n : Nat) (hn : 0 < n) (hM : (xs.length : Int) ≤ VEC_WORDS_MAX)
    (hG : 8 * growCap 8 xs.length (xs.length + n) ≤ VEC_BYTES_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 32 →
      VecBuf 8 8 pre xs.length (some (kb, ab)) (i64Data xs) → kb ≠ r →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int) (cap : Nat) (sp : Bytes), k ≤ kn ∧ xs.length + n ≤ cap ∧
          (cap : Int) = growCap 8 xs.length (xs.length + n) ∧ LocalAddr an 8 (8 * cap) ∧ Fresh pre an (8 * cap) ∧
          (i64Data (xs ++ List.replicate n 0) ++ sp).length = 8 * cap ∧
          CallExitH prog gp fp vp (pre.set kb ⟨(i64Data xs).toArray, ab, 8, .Heap, false, ()⟩) r raddr 8
            (ringBytes cap (ptrBytes kn an) (xs.length + n) 0 xs.length).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(i64Data (xs ++ List.replicate n 0) ++ sp).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr xs.length (ptrBytes kb ab) xs.length ++ (u64Bytes ((xs.length : Int) + n)).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (ToRing.translation_to_ring ns) 8 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab hk hslot hr h0 h1 hB hkr
  subst hk
  minirust_open hb hp
  dsimp only [ToRing.c0, ToRing.c1, ToRing.c2, ToRing.c3, ToRing.c4, ToRing.c5, ToRing.c6] at *
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have hszI : (40 : Int) ≤ (data.size : Int) := by omega
  have hkl : kb < pre.length := hB.lt_length kb ab rfl
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, hab, hdl⟩ := hB
  obtain ⟨cap, hcap⟩ : ∃ cap : Nat, (cap : Int) = growCap 8 xs.length (xs.length + n) := by
    have := le_growCap 8 xs.length (xs.length + n)
    exact ⟨(growCap 8 xs.length (xs.length + n)).toNat, by omega⟩
  have hle : (xs.length : Int) + n ≤ cap := by rw [hcap]; exact le_growCap ..
  have hG' : 8 * (cap : Int) ≤ VEC_BYTES_MAX := by rw [hcap]; exact hG
  obtain ⟨sp, hsp⟩ : ∃ sp : Bytes, sp = (List.replicate ((8 * (cap : Int)).toNat - (i64Data xs).length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).drop (8 * n) := ⟨_, rfl⟩
  have hxl := i64Data_length xs
  have hfill := fill_zero xs n (List.replicate ((8 * (cap : Int)).toNat - (i64Data xs).length) (AbstractByte.Uninit : AbstractByte BasicProvenance))
    (by rw [List.length_replicate]; omega)
  rw [← hsp] at hfill
  have hDl : (i64Data (xs ++ List.replicate n 0) ++ sp).length = 8 * cap := by
    rw [hsp, List.length_append, i64Data_length, List.length_append, List.length_replicate, List.length_drop, List.length_replicate]; omega
  refine Reaches.mono (I := fun m => ∃ (kn : Nat) (an : Int), pre.length ≤ kn ∧ LocalAddr an 8 (8 * cap) ∧ Fresh pre an (8 * cap) ∧
      CallExitH prog gp fp vp (pre.set kb ⟨(i64Data xs).toArray, ab, 8, .Heap, false, ()⟩) r raddr 8
        (ringBytes cap (ptrBytes kn an) (xs.length + n) 0 xs.length).toArray [kn]
        (fun allocs => allocs[kn]? = some ⟨(i64Data (xs ++ List.replicate n 0) ++ sp).toArray, an, 8, .Heap, true, ()⟩)
        cf callers nb out m) ?_ (fun m ⟨kn, an, q1, q2, q3, q4⟩ => ⟨kn, an, cap, sp, q1, by omega, hcap, q2, q3, hDl, q4⟩) (fun _ _ h => h)
  have hLn := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    vecLen_summary o prog gp fp vp ns.VecLen _ h_VecLen p_VecLen 8 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack []
      (u64Bytes ((xs.length : Int) + n)).toList (some (kb, ab)) xs.length xs.length a1 a2 a3 a4 a5 a6 a7 a8 a9 (by omega) (by omega) (by omega)
  have hDf := i64Default_summary o prog gp fp vp ns.I64Default h_I64Default p_I64Default
  have hT : TypedBytes i64T (.Int 0) (i64Bytes 0) := TypedBytes.int (it := ⟨.Signed, 8⟩) (encodeInt_i64 (by decide)) (by decide)
  have hRs := fun pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kx' ax' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    vecResize_grow_summary o prog gp fp vp ns.VecResize i64T _ 8 8 h_VecResize p_VecResize (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl (by decide)
      (.Int 0) (i64Bytes 0) rfl hT hcl xs.length n hM pre' k' r'' raddr' x0' x1' x2' x3' acc' cf' callers' nb' ub' c' out' kx' ax' .Stack [] []
      (some (kb, ab)) xs.length ((xs.length : Int) + n) (i64Data xs) a1 a2 a3 a4 a5 a6 a7 rfl a8 a9 a10 a11 a12 a13 (Nat.le_refl _) (by omega) hG
  simp only [Nat.cast_ofNat] at hRs
  simp only [← hcap] at hRs
  simp only [hfill] at hRs
  generalize i64Data (xs ++ List.replicate n 0) ++ sp = D at *
  have g3 : (0 : Int) < xs.length := by omega
  have g5 : (xs.length : Int) + n < U64_MOD := by omega
  have g6 : (cap : Int) < U64_MOD := by omega
  have g7 : (0 : Int) < n := by omega
  have g8 : (0 : Int) ≤ (xs.length : Int) + n := by omega
  have g9 : (xs.length : Int) < (xs.length : Int) + n := by omega
  have g10 : (0 : Int) ≤ xs.length := Int.natCast_nonneg _
  generalize i64Data xs = d at *
  generalize (xs.length : Int) = l at *
  generalize (n : Int) = ni at *
  generalize hte : l + ni = t at *
  have hcapU : Unit → _ := fun _ => hcap
  have hteU : Unit → _ := fun _ => hte
  clear hG' hcap hte hG hfill hsp hxl
  have hbox : BoxAddr x1 32 := h1
  simp only [vecPtr, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero] at hLn hRs
  simp only [vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hLn hRs ⊢
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hRs
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  minirust_call2 hLn entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [I64Default.i64_default]
  minirust_call2 hDf entering 1
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_tidy
  minirust_steps_to [VecResize.Vec_resize]
  minirust_call_h hRs entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [vecFree_append hB0.lt_length] at hcj hpost ⊢
  minirust_split_new hcj hpost hkn
  obtain ⟨kn0, hk0⟩ : ∃ x, x = kn := ⟨_, rfl⟩
  subst hkn
  have e1 : pre.set kb ⟨d.toArray, ab, 8, .Heap, false, ()⟩ = vecFree pre 8 (some (kb, ab)) d := rfl
  rw [e1]
  have hR1 : (vecFree pre 8 (some (kb, ab)) d)[r]? = _ := (vecFree_get (hB0.ne_slot hslot)).trans hR
  have hlen1 : (vecFree pre 8 (some (kb, ab)) d).length = pre.length := vecFree_length ..
  clear hLn hDf hRs hR hK hslot hB0 e1
  generalize vecFree pre 8 (some (kb, ab)) d = m1 at *
  have hrl1 : r < m1.length := by omega
  simp only [← hlen1] at ⊢
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, vecHdr, List.nil_append, List.append_nil, List.cons_append, List.append_assoc] at ⊢
  minirust_tidy
  clear hszI
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, rfl⟩ := arr40 hsz0
  repeat minirust_step
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn0, an, by omega, ⟨by omega, by omega, by omega⟩, hfr, ?_⟩
  subst hk0
  simp only [← hlen1] at ⊢
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

end MiniRust.VGTest.AV0055
