import MiniRustLean.Library.ConvertToVecDInv

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory: the entry

From the entry to the return of `with_capacity_in`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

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

/-- The new buffer among the allocations of the call that made it. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine ⟨by omega, by omega, ?_, ⟨by omega, by omega, by omega⟩, by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      done))

theorem convertToVecD_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ 9223372036854775807)
    (n : Nat) (hn0 : 0 < n) (hn : sz * n < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      (sa + sl.length) % 8 = 0 →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Reaches o (CloneStart prog gp fp vp ns pt sz n (sz * n) ks sp pre k cf callers nb ub r raddr out x0 x1 x2)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVecD.Node_to_vec ns pt sz sz 8 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨26⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks sl S sr sp hk hslot hr h0 h1 h2 hS hSl hsl has hkr hsp
  subst hk
  have hQ0 : SliceRef sz 8 pre n (some (ks, sp)) :=
    ⟨sa, als, kks, sl, S, sr, hS, hSl, hsp, by rw [hsp]; exact hsl, has, by omega⟩
  subst hsp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have n1 : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have n2 : sz ≤ sz * n := Nat.le_mul_of_pos_right sz hn0
  have hcI : (sz : Int) * n = ((sz * n : Nat) : Int) := by push_cast; rfl
  have hcI' : (n : Int) * sz = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  generalize hcb : sz * n = cb at *
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
  minirust_call_h (vecWithCapacityIn_summary o prog gp fp vp ns.VecWithCapacityIn sz 8 hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn n (by omega) (by omega)) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  rw [hcI] at ha2 hfr hpost
  obtain ⟨d0, hd0, hd0l⟩ : ∃ d0 : Bytes, Array.replicate ((cb : Nat) : Int).toNat .Uninit = d0.toArray ∧ d0.length = cb :=
    ⟨List.replicate cb .Uninit, by simp, by simp⟩
  rw [hd0] at hpost
  clear hd0
  minirust_fresh hfr
  have hsplit := CallJunk.split hcj (by simp) hpost (by simpa using hkn)
  clear hcj hpost hkn
  obtain ⟨j₁, j₂, rfl, hkn, hd₁, hd₂⟩ := hsplit
  simp at hkn
  subst hkn
  have hnoheap₁ := CallExit.junk_noHeap hd₁
  have hnoheap₂ := CallExit.junk_noHeap hd₂
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_assoc, List.cons_append] at ⊢
  minirust_store
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.append_assoc, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to_block 2 3
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, pre.length + 12, pre.length + 22 + j₁.length, an, d0, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> omega)
  · constructor
    case hpre => intro i hi; rw [List.getElem?_append_left hi]
    case hdl => exact hd0l
    case hd => minirust_lookup
    case hi3 => omega
    case hkb => omega
    case hkbl => simp; omega
    all_goals first
      | (unfold RetSlot; minirust_lookup; (try rfl); done)
      | (minirust_lookup; (try rfl); done)
  · unfold RetSlot; minirust_lookup; try rfl
  · minirust_lookup; try rfl
  · refine NewBut.append_in (.pre rfl) ?_
    simp only [NewIn.append_iff, NewIn.cons_iff, cloneSlots, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
    repeat' apply And.intro
    all_goals first
      | exact NewIn.nil _ _ _
      | (apply NewIn.of_dead; assumption)
      | (simp only [List.mem_cons, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [List.mem_cons, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)

end MiniRust.Library
