import VE0045.Defs

/-! VE-0045, `add_aux` on two empty slices: `vec![]`, or `vec![1]` for the carry. -/

namespace MiniRust.VGTest.VE0045
open MiniRust MiniRust.Entry MiniRust.Library
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
set_option maxHeartbeats 0
set_option maxRecDepth 100000

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- Both slices empty: no digit, or the carry. -/
theorem add_nil_nil (ns : AddAux.Names) (hb : AddAux.Body prog ns) (hp : AddAux.Ptrs fp ns) (hgB : GlobOk gp ns.BoxNewUninitT.BoxNewUninit.g0) :
    AddSpec o prog gp fp vp ns [] [] := by
  intro cy pre k r raddr x0 x1 x2 x3 acc cf callers nb ub ch out j1 q1 j2 q2 s hk hslot hr h0 h1 h2 h3 hc hd1 hd2 hs1 hs2 hr1 hr2 hroom
  subst hk
  minirust_open hb hp
  delta AddAux.c0 AddAux.c1 AddAux.c2 AddAux.c3 AddAux.c4 AddAux.c5 AddAux.c6 AddAux.c7 AddAux.c8 AddAux.c9 AddAux.c10 AddAux.c11 AddAux.c12 AddAux.c13 AddAux.c14 AddAux.c15 at *
  minirust_only [AddAux.translation_add_aux]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  obtain ⟨e1, e2, -, -⟩ := hs1
  obtain ⟨e3, e4, -, -⟩ := hs2
  obtain ⟨ag, kg, hg, hag, hag'⟩ := hgB
  have sN := vecNew_summary o prog gp fp vp ns.VecNew 1 h_VecNew p_VecNew (.inl rfl)
  have sB := boxNewUninitT_summary o prog gp fp vp ns.BoxNewUninitT 1 1 h_BoxNewUninitT p_BoxNewUninitT ag kg hg hag hag' (.inl rfl) (by decide) (by decide)
  have sI := boxIntoVec_summary o prog gp fp vp ns.BoxIntoVec 1 1 1 1 (.Int ⟨.Unsigned, 1⟩) h_BoxIntoVec p_BoxIntoVec (by decide) (.inl rfl) (by decide) (by decide) (by decide)
  have hsl := hroom.le
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at e1 e2 e3 e4
  clear hr1 hr2 hd1 hd2 hslot
  minirust_facts
  simp only [soloMachine, List.length_nil, ptrBytes, u64Bytes, dig, byteOf, List.toList_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_to_block 0 0
  minirust_steps_to_block 0 3
  have hfr4 := Fresh.of_noOverlap (pre := pre) (sz := 32) (n := 32) (by assumption) rfl
  have hroom4 : 32 + s ≤ 18446744073709551616 :=
    (hroom.push (L := [⟨Array.replicate 32 .Uninit, _, 8, .Stack, true, ()⟩]) (j := 0) rfl (by simpa using hfr4) (by omega) (by simp; omega)).le
  clear hfr4 hroom
  obtain rfl | rfl : cy = 0 ∨ cy = 1 := by omega
  · minirust_walk_to [VecNew.Vec_new]
    minirust_call' sN entering 1
    simp only [soloMachine, vecHdr, vecPtr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_tidy
    minirust_walk_to []
    refine Reaches.here (M := BasicMemory) (AddExit.of_bytes (cap := 0) (p := none) (d := []) prog gp fp vp (by simpa [addAux_nil_nil] using hsl) (by simp [addAux_nil_nil])
      (by simp [addAux_nil_nil]) ⟨rfl, rfl, ?_⟩ rfl ?_)
    · refine fun a ha => (?_ : ∀ a ∈ _, a.live = false ∧ a.kind = .Stack) a ha |>.1
      first | minirust_junk_parts | minirust_junk_dead
    · simp only [vecHdr, vecPtr, u64Bytes, addAux_nil_nil, ite_true, List.length_nil, List.toList_toArray, List.cons_append, List.nil_append]; rfl
  · minirust_walk_to_block 12 0
    minirust_walk_to [BoxNewUninitT.Box_new_uninit]
    minirust_call_h sB entering 1
    obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, -⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_split_new hcj hpost hkh
    rw [show ∀ P J : Nat, P + 67 + J = P + (J + 67) from fun P J => by omega] at hkh
    obtain ⟨kb0, hk0⟩ : ∃ x, x = kh := ⟨_, rfl⟩
    subst hkh
    minirust_facts
    simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_assoc] at ⊢
    minirust_tidy
    minirust_walk_to [BoxIntoVec.boxed_box_assume_init_into_vec_unsafe]
    minirust_call2 sI entering 2
    simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_tidy
    minirust_walk_to []
    refine Reaches.here (M := BasicMemory) (AddExit.of_bytes (cap := 1) (p := some (kb0, ah)) (d := [dig 1]) prog gp fp vp (by simp [addAux_nil_nil]; omega) (by simp [addAux_nil_nil])
      (by simp [addAux_nil_nil]) ?_ rfl ?_)
    pick_goal 2
    · simp only [hk0, vecHdr, vecPtr, ptrBytes, u64Bytes, addAux_nil_nil, List.toList_toArray, List.cons_append, List.nil_append]; try rfl
    · buf_strip
      refine BufIn.here (by omega) (by decide) (by decide) rfl ⟨by omega, by omega, by omega⟩ ?_
      refine fun a ha => (?_ : ∀ a ∈ _, a.live = false ∧ a.kind = .Stack) a ha |>.1
      first | minirust_junk_parts | minirust_junk_dead

end

end MiniRust.VGTest.VE0045
