import MiniRustTools.Types.Literals
import MiniRustStd.Vec.Basic
import MiniRustStd.Vec.Push
import MiniRustStd.Vec.ToVec
import MiniRustStd.Iter.ExtendGrowInv

/-!
# `Vec::<i64>::extend_desugared(iter)` with growth: the write of an element

The write behind the last element, and `set_len`.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

open scoped MiniRust.Rules.NewBuffer MiniRust.Rules.TypedBytesAt MiniRust.Library.Rules.Starts

theorem extendGrow_write (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0) (pb : List Allocation)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (kv kb0 : Nat)
    (hP : Starts pb pre) (hbv : pb.length ≤ kv) (hbb : pb.length ≤ kb0) (hvk : kv < k) (hvb : kv ≠ kb0) (hbk : kb0 < k) (av : Int) (kd : AllocationKind) (hav : LocalAddr av 8 24)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (hA : ExtAddrs isz a0 a1 a2 a3 a6 a32 a34 a35)
    (v : Int) (hvI : I64 v) (ib : Bytes) (hib : ib.length = isz)
    (cap len : Nat) (hcM : 8 * cap ≤ I64_MAX) (D : Bytes) (m : Machine BasicMemory)
    (hm : ExtMid prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap len D v m) :
    Reaches o (ExtHead prog gp fp vp ns isz mf pre k kv kb0 av kd cf callers nb ub r raddr out a0 a1 a2 a3 a6 a32 a34 a35 ib cap (len + 1) (D ++ i64Bytes v)) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨A, acc, c, kb, ab, d, ids, i4, i7, i8, i10, i11, a4, a7, a8, a10, a11, rfl, hA2, ⟨o1, o2, o3, o4, o5, o6⟩, hkb2, hlc, hD, ⟨hpre, hv, hB, hdl, hab, hkb, hkbl, hidk, hids⟩, ⟨h0, h1, h2, h3, h6, h32, h34⟩, h35, ⟨w4, hw4, h4⟩, h7, h8, h10, ⟨w11, hw11, h11⟩, hnew⟩ := hm
  obtain ⟨ha4, ha7, ha8, ha10, ha11⟩ := id hA2
  obtain ⟨y40, y41, y42, y43, y44, y45, y46, y47, z48, z49, z410, z411, z412, z413, z414, z415, rfl⟩ := Bytes.sixteenArray hw4
  obtain ⟨y110, rfl⟩ := Bytes.oneArray hw11
  clear hw4 hw11
  obtain ⟨ha0, ha1, ha2, ha3, ha6, ha32, ha34, ha35⟩ := id hA
  obtain ⟨hav0, hav1, hav2⟩ := id hav
  have hal8 : ElemAlign 8 := .inr (.inr (.inr rfl))
  obtain ⟨hg0, hg1⟩ := I64.bounds hvI
  have hel : (i64Bytes v).length = 8 := rfl
  have hD2 : (d.take (8 * len) ++ (i64Bytes v ++ d.drop (8 * len + 8))).take (8 * (len + 1)) = D ++ i64Bytes v := by
    rw [hD, ← List.append_assoc]
    refine List.take_left' ?_
    rw [← hD]; simp [hel]; omega
  have htv : TypedBytes (.Int ⟨.Signed, 8⟩) (.Int v) (i64Bytes v) := TypedBytes.int (encodeInt_i64 hvI) (by decide)
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hD2 htv
  minirust_open hb hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, l6, K6, K6'⟩ := h6.elim8
  obtain ⟨hab0, hab1, hab2⟩ := id hab
  have hkbs : Unit → _ := fun _ => hkb
  have hpv : kv < k := hvk
  have hkvb : kv ≠ kb := by rcases hkb with h | h <;> omega
  clear hkb
  have hvs : Unit → _ := fun _ => hv
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, i64Bytes, i64LE, List.map_cons, List.map_nil] at h1 h2 hv h7 h8
  minirust_facts
  simp only [soloMachine, extFrameMid] at ⊢
  rcases hkb2 with e | ⟨hkb2, hkb3⟩ | hkb2
  · have hks : kb < k := by omega
    have es : Unit → _ := fun _ => e
    clear e
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [MutPtrAdd.mut_ptr_add]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd 8 h_MutPtrAdd p_MutPtrAdd 8 hal8 len ((8 * len : Nat) : Int) (by omega) (by omega) (by decide) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [PtrWrite.ptr_write]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Signed, 8⟩) h_PtrWrite p_PtrWrite 8 8 rfl (by decide) (by decide) hal8 (.Int v) (i64Bytes v) rfl (8 * len) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 8 h_SetLen p_SetLen 8 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len ((len : Int) + 1) a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, _, ids, rfl, ?_, .inl (es ()), hD2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · grow_vec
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
        exact ⟨b, by have n8 := ne_of_dead h3' h4' h4 rfl; have n9 := ne_of_dead h3' h4' h7 rfl; have n10 := ne_of_dead h3' h4' h8 rfl; have n11 := ne_of_dead h3' h4' h10 rfl; have n12 := ne_of_dead h3' h4' h11 rfl; grow_old, h4'⟩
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
    · minirust_lookup; try rfl
    · minirust_new_but extSlots hnew
  · have hkin : kb ∈ ids := by
      rcases hkbs () with e | ⟨-, h, -⟩
      · exfalso; omega
      · exact h
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [MutPtrAdd.mut_ptr_add]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd 8 h_MutPtrAdd p_MutPtrAdd 8 hal8 len ((8 * len : Nat) : Int) (by omega) (by omega) (by decide) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [PtrWrite.ptr_write]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Signed, 8⟩) h_PtrWrite p_PtrWrite 8 8 rfl (by decide) (by decide) hal8 (.Int v) (i64Bytes v) rfl (8 * len) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 8 h_SetLen p_SetLen 8 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len ((len : Int) + 1) a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, _, ids, rfl, ?_, .inr (by omega), hD2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · grow_vec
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
        exact ⟨b, by have n8 := ne_of_dead h3' h4' h4 rfl; have n9 := ne_of_dead h3' h4' h7 rfl; have n10 := ne_of_dead h3' h4' h8 rfl; have n11 := ne_of_dead h3' h4' h10 rfl; have n12 := ne_of_dead h3' h4' h11 rfl; grow_old, h4'⟩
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
    · minirust_lookup; try rfl
    · minirust_new_but extSlots hnew
  · have hkin : kb ∈ ids := by
      rcases hkbs () with e | ⟨-, h, -⟩
      · exfalso; omega
      · exact h
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8 p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 2
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [MutPtrAdd.mut_ptr_add]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd 8 h_MutPtrAdd p_MutPtrAdd 8 hal8 len ((8 * len : Nat) : Int) (by omega) (by omega) (by decide) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [PtrWrite.ptr_write]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Signed, 8⟩) h_PtrWrite p_PtrWrite 8 8 rfl (by decide) (by decide) hal8 (.Int v) (i64Bytes v) rfl (8 * len) p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kb ab .Heap d
    simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hC
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      fun a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 => vecSetLen_summary o prog gp fp vp ns.SetLen 8 h_SetLen p_SetLen 8 p₁ k₁ r₁ s₁ y0 y1 y2 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ kv av kd [] [] (some (kb, ab)) cap len ((len : Int) + 1) a300 a301 a302 a303 a304 a305 a306 a307 a308 a309 (by omega) (by omega)
    simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Nat.zero_add, Int.add_zero, List.nil_append, List.append_nil] at hC
    minirust_call_vec hC entering 3
    clear hC
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, kb, ab, _, ids, rfl, ?_, .inr (by omega), hD2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
    · grow_vec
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
        exact ⟨b, by have n8 := ne_of_dead h3' h4' h4 rfl; have n9 := ne_of_dead h3' h4' h7 rfl; have n10 := ne_of_dead h3' h4' h8 rfl; have n11 := ne_of_dead h3' h4' h10 rfl; have n12 := ne_of_dead h3' h4' h11 rfl; grow_old, h4'⟩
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
    · minirust_lookup; try rfl
    · minirust_new_but extSlots hnew

end MiniRust.Library.ExtendGrow
