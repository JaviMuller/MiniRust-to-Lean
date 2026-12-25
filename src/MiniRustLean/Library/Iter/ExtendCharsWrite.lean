import MiniRustLean.Library.Iter.ExtendCharsInv

/-!
# `Vec::<char>::extend_desugared(chars)`: the write of a character

The write behind the last element, and `set_len`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/- The constants of the bundle (sizes, the element type), unfolded by symbolic execution. -/
attribute [local minirust_unfold] ExtendChars.c0 ExtendChars.c1 ExtendChars.c2 ExtendChars.c3 ExtendChars.c4 ExtendChars.c5

/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header unfolded to the bytes the executor wrote. -/
local macro "minirust_call_vec " h:term " entering " k:num : tactic => `(tactic| (
    minirust_split_allocs $k
    apply Reaches.call
    case hd => minirust_depth_le
    case summary =>
      apply $h <;> try minirust_call_side
      all_goals first
        | minirust_call_side
        | (simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
            List.append_nil]; minirust_call_side)
    intro _ hexit
    first | unfold CallExit at hexit | unfold CallExitZ at hexit
    obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
    subst hm
    have hnoheap := CallExit.junk_noHeap hjunk))

set_option hygiene false in
/-- The new buffer among the allocations of the call that made it. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine ⟨by omega, by omega, ?_, (by first | assumption | exact ⟨by omega, by omega, by omega⟩), by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      first | done | assumption))


set_option hygiene false in
/-- The leak condition over the function's own writes. -/
local macro "ext_new" : tactic => `(tactic| (
      repeat first
        | with_reducible refine NewBut.append_in ?_ ?_
        | (with_reducible refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [extSlots] <;> fail)))
        | (with_reducible refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_; (on_goal 1 => rfl); (on_goal 1 => (first | assumption | (simp <;> fail))))
        | (with_reducible refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (with_reducible refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (with_reducible refine NewBut.mono ?_ ?_ hnew; (on_goal 1 => (simp [extSlots] <;> fail)); (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append] at hi ⊢; revert hi; clear * -; tauto))))
      all_goals
        try simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
        repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [extSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [extSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)))

set_option hygiene false in
/-- What the function kept of the `Vec`'s memory. -/
local macro "ext_vec" : tactic => `(tactic| (
      constructor
      case hpre =>
        intro i hi hiv hib
        have hib' : i ≠ kb := by rcases hkbs () with h | h <;> omega
        minirust_lookup
        exact hpre i hi hiv hib
      case hdl => first | assumption | (simp; omega)
      case hab => assumption
      case hkbl => simp; omega
      case hidk => assumption))


set_option hygiene false in
/-- A freed allocation `i` that the function made earlier is none of its locals, so it is unchanged. -/
local macro "ext_old" : tactic => `(tactic| (
      have n0 := ne_of_dead h3' h4' h0 rfl
      have n1 := ne_of_dead h3' h4' h1 rfl
      have n2 := ne_of_dead h3' h4' h2 rfl
      have n3 := ne_of_dead h3' h4' h3 rfl
      have n4 := ne_of_dead h3' h4' K6 rfl
      have n5 := ne_of_dead h3' h4' h32 rfl
      have n6 := ne_of_dead h3' h4' h34 rfl
      have n7 := ne_of_dead h3' h4' h35 rfl
      minirust_lookup
      exact h3'))

set_option hygiene false in
/-- The typed character through the function's own writes. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| exact TypedBytes.at (by assumption) _)

theorem extendChars_write (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendChars.Names) (hb : ExtendChars.Body prog ns) (hp : ExtendChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 ks : Nat)
    (hsv : ks < kv) (hvb : kv < kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (hA : ExtAddrs a0 a1 a2 a3 a6 a32 a34 a35)
    (v : Int) (hv0 : 0 ≤ v) (hv1 : v < 128) (sp se : Int)
    (cap len : Nat) (hcM : 4 * cap ≤ I64_MAX) (D : Bytes) (m : Machine BasicMemory)
    (hm : ExtMid prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 sp se cap len D v m) :
    Reaches o (ExtHead prog gp fp vp ns pre k kv kb0 ks av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 sp se cap (len + 1) (D ++ u32Bytes v)) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, ids, i4, i7, i8, i10, i11, a4, a7, a8, a10, a11, rfl, hA2, ⟨o1, o2, o3, o4, o5, o6⟩, hkb2, hlc, hD, ⟨hpre, hv, hB, hdl, hab, hkb, hkbl, hidk, hids⟩, ⟨h0, h1, h2, h3, h6, h32, h34⟩, h35, ⟨w4, hw4, h4⟩, h7, h8, h10, ⟨w11, hw11, h11⟩, hnew⟩ := hm
  obtain ⟨ha4, ha7, ha8, ha10, ha11⟩ := id hA2
  obtain ⟨y40, y41, y42, y43, rfl⟩ := bytes_size4 hw4
  obtain ⟨y110, rfl⟩ := bytes_size1 hw11
  clear hw4 hw11
  obtain ⟨ha0, ha1, ha2, ha3, ha6, ha32, ha34, ha35⟩ := id hA
  obtain ⟨hav0, hav1, hav2⟩ := id hav
  have hal4 : ElemAlign 4 := .inr (.inr (.inl rfl))
  have hT := typedBytes_ascii hv0 hv1
  have hD2 : (d.take (4 * len) ++ (([.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] : Bytes) ++ d.drop (4 * len + 4))).take (4 * (len + 1)) = D ++ u32Bytes v := by
    rw [hD, u32Bytes_ascii hv0 hv1, ← List.append_assoc]
    refine List.take_left' ?_
    rw [← hD]; simp; omega
  rw [u32Bytes_ascii hv0 hv1] at h7
  minirust_open hb hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l6, K6, K6'⟩ := h6.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hkbs : Unit → _ := fun _ => hkb
  have hpv : kv < k := by omega
  have hkvb : kv < kb := by rcases hkb with h | h <;> omega
  clear hkb
  have hvs : Unit → _ := fun _ => hv
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 hv h7 h8
  minirust_facts
  simp only [soloMachine, extFrameMid] at ⊢
  rcases hkb2 with e | ⟨hkb2, hkb3⟩ | hkb2
  · have hks : kb < k := by omega
    have es : Unit → _ := fun _ => e
    clear e
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 4 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [MutPtrAdd.mut_ptr_add]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd 4 h_MutPtrAdd p_MutPtrAdd 4 hal4 len ((4 * len : Nat) : Int) (by omega) (by omega) (by decide) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [PtrWrite.ptr_write]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Unsigned, 4⟩) h_PtrWrite p_PtrWrite 4 4 rfl (by decide) (by decide) hal4 (.Int v) [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] rfl (4 * len) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 4 h_SetLen p_SetLen 4 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len ((len : Int) + 1) a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, _, ids, rfl, ?_, .inl (es ()), hD2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · ext_vec
      case hB =>
        minirust_lookup
        first | done | rfl | (simp only [hD, List.cons_append, List.nil_append]; done) | (simp only [hD, List.cons_append, List.nil_append]; rfl)
      case hkb =>
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · exact .inl h
        · exact .inr ⟨h1', h2', b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        obtain ⟨b, h3', h4'⟩ := hids i hi hib
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by have n8 := ne_of_dead h3' h4' h4 rfl; have n9 := ne_of_dead h3' h4' h7 rfl; have n10 := ne_of_dead h3' h4' h8 rfl; have n11 := ne_of_dead h3' h4' h10 rfl; have n12 := ne_of_dead h3' h4' h11 rfl; ext_old, h4'⟩
      all_goals first
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
    · constructor <;> first
        | (unfold RetSlot; minirust_lookup; (try rfl); done)
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; rw [K6]; rfl)
        | (unfold RetSlot at h6 ⊢; minirust_lookup; exact h6)
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · ext_new
  · have hkin : kb ∈ ids := by
      rcases hkbs () with e | ⟨-, h, -⟩
      · exfalso; omega
      · exact h
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 4 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [MutPtrAdd.mut_ptr_add]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd 4 h_MutPtrAdd p_MutPtrAdd 4 hal4 len ((4 * len : Nat) : Int) (by omega) (by omega) (by decide) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [PtrWrite.ptr_write]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Unsigned, 4⟩) h_PtrWrite p_PtrWrite 4 4 rfl (by decide) (by decide) hal4 (.Int v) [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] rfl (4 * len) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 4 h_SetLen p_SetLen 4 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len ((len : Int) + 1) a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, _, ids, rfl, ?_, .inr (by omega), hD2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · ext_vec
      case hB =>
        minirust_lookup
        first | done | rfl | (simp only [hD, List.cons_append, List.nil_append]; done) | (simp only [hD, List.cons_append, List.nil_append]; rfl)
      case hkb =>
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · exact .inl h
        · exact .inr ⟨h1', h2', b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        obtain ⟨b, h3', h4'⟩ := hids i hi hib
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by have n8 := ne_of_dead h3' h4' h4 rfl; have n9 := ne_of_dead h3' h4' h7 rfl; have n10 := ne_of_dead h3' h4' h8 rfl; have n11 := ne_of_dead h3' h4' h10 rfl; have n12 := ne_of_dead h3' h4' h11 rfl; ext_old, h4'⟩
      all_goals first
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
    · constructor <;> first
        | (unfold RetSlot; minirust_lookup; (try rfl); done)
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; rw [K6]; rfl)
        | (unfold RetSlot at h6 ⊢; minirust_lookup; exact h6)
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · ext_new
  · have hkin : kb ∈ ids := by
      rcases hkbs () with e | ⟨-, h, -⟩
      · exfalso; omega
      · exact h
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 4 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [MutPtrAdd.mut_ptr_add]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd 4 h_MutPtrAdd p_MutPtrAdd 4 hal4 len ((4 * len : Nat) : Int) (by omega) (by omega) (by decide) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [PtrWrite.ptr_write]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Unsigned, 4⟩) h_PtrWrite p_PtrWrite 4 4 rfl (by decide) (by decide) hal4 (.Int v) [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] rfl (4 * len) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 4 h_SetLen p_SetLen 4 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len ((len : Int) + 1) a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 3
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, _, ids, rfl, ?_, .inr (by omega), hD2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · ext_vec
      case hB =>
        minirust_lookup
        first | done | rfl | (simp only [hD, List.cons_append, List.nil_append]; done) | (simp only [hD, List.cons_append, List.nil_append]; rfl)
      case hkb =>
        rcases hkbs () with h | ⟨h1', h2', b, h3', h4'⟩
        · exact .inl h
        · exact .inr ⟨h1', h2', b, by minirust_lookup; exact h3', h4'⟩
      case hids =>
        intro i hi hib
        obtain ⟨b, h3', h4'⟩ := hids i hi hib
        have h5 := (List.getElem?_eq_some_iff.mp h3').1
        have h6 := hidk i hi
        exact ⟨b, by have n8 := ne_of_dead h3' h4' h4 rfl; have n9 := ne_of_dead h3' h4' h7 rfl; have n10 := ne_of_dead h3' h4' h8 rfl; have n11 := ne_of_dead h3' h4' h10 rfl; have n12 := ne_of_dead h3' h4' h11 rfl; ext_old, h4'⟩
      all_goals first
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
    · constructor <;> first
        | (unfold RetSlot; minirust_lookup; (try rfl); done)
        | (minirust_lookup; (try rfl); done)
        | (minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; assumption)
        | (unfold RetSlot; minirust_lookup; rw [K6]; rfl)
        | (unfold RetSlot at h6 ⊢; minirust_lookup; exact h6)
    · minirust_lookup; try first | rfl | (rw [u32Bytes_ascii hv0 hv1]; done) | (rw [u32Bytes_ascii hv0 hv1]; rfl)
    · ext_new

end MiniRust.Library
