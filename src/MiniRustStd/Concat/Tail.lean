import MiniRustTools.Calls.Walk
import MiniRustStd.Concat.Defs

/-!
# `concat`: from the end of the loop to the return

The `Vec` moves to the return slot; everything else is dead.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The end of `concat`**: from block 10 with the loop's temporaries dead to the return of the `Vec`; `L` is what the call has allocated. -/
theorem sliceConcat_tail (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceConcat.Names) (pt ptT : Ty) (es sz al : Nat)
    (hb : SliceConcat.Body prog ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) (hp : SliceConcat.Ptrs fp ns)
    (hpt : pt.layout T = .Sized es 8) (hes : 0 < es) (hesa : es % 8 = 0) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (pre L : List Allocation) (r : Nat) (raddr : Int) (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24)
    (k0 k1 k13 k18 k19 k2 k7 k9 k10 k12 : Nat) (x0 x1 x13 x18 x19 x2 x7 x9 x10 x12 : Int) (d1 d18 d2 d10 d12 : Array (AbstractByte BasicProvenance)) (p : Option (Nat × Int)) (N len : Nat)
    (ho : pre.length ≤ k0 ∧ k0 < k1 ∧ k1 < k13 ∧ k13 < k18 ∧ k18 < k19 ∧ k19 < k2 ∧ k2 < k7 ∧ k7 < k9 ∧ k9 < k10 ∧ k10 < k12)
    (e0 : (pre ++ L)[k0]? = some ⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩) (h0 : LocalAddr x0 8 24)
    (e1 : (pre ++ L)[k1]? = some ⟨d1, x1, 8, .Stack, true, ()⟩) (h1 : LocalAddr x1 8 16) (hd1 : d1.size = 16)
    (e13 : (pre ++ L)[k13]? = some ⟨#[], x13, 1, .Stack, true, ()⟩) (h13 : LocalAddr x13 1 0)
    (e18 : (pre ++ L)[k18]? = some ⟨d18, x18, 8, .Stack, true, ()⟩) (h18 : LocalAddr x18 8 8) (hd18 : d18.size = 8)
    (e19 : (pre ++ L)[k19]? = some ⟨#[], x19, 1, .Stack, true, ()⟩) (h19 : LocalAddr x19 1 0)
    (e2 : (pre ++ L)[k2]? = some ⟨d2, x2, 8, .Stack, true, ()⟩) (h2 : LocalAddr x2 8 8) (hd2 : d2.size = 8)
    (e7 : (pre ++ L)[k7]? = some ⟨(vecHdr N (vecPtr al p) len).toArray, x7, 8, .Stack, true, ()⟩) (h7 : LocalAddr x7 8 24)
    (e9 : (pre ++ L)[k9]? = some ⟨#[], x9, 1, .Stack, true, ()⟩) (h9 : LocalAddr x9 1 0)
    (e10 : (pre ++ L)[k10]? = some ⟨d10, x10, 8, .Stack, true, ()⟩) (h10 : LocalAddr x10 8 16) (hd10 : d10.size = 16)
    (e12 : (pre ++ L)[k12]? = some ⟨d12, x12, 8, .Stack, true, ()⟩) (h12 : LocalAddr x12 8 16) (hd12 : d12.size = 16)
    (hp0 : ∀ kb ab, p = some (kb, ab) → 0 < ab ∧ ab < 18446744073709551616)
    (hcl : ∀ (j : Nat) (a : Allocation), L[j]? = some a → (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ ∃ ab, p = some (pre.length + j, ab)) ∨ pre.length + j = k0 ∨ pre.length + j = k1 ∨ pre.length + j = k13 ∨ pre.length + j = k18 ∨ pre.length + j = k19 ∨ pre.length + j = k2 ∨ pre.length + j = k7 ∨ pre.length + j = k9 ∨ pre.length + j = k10 ∨ pre.length + j = k12)
    (hN1 : (N : Int) < 18446744073709551616) (hl1 : (len : Int) < 18446744073709551616)
    (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (Q : Machine BasicMemory → Prop)
    (fin : ∀ (M : List Allocation) (acc' : List Access) (c' : Nat), (∃ L' : List Allocation, M = pre.set r ⟨(vecHdr N (vecPtr al p) len).toArray, raddr, 8, .Stack, true, ()⟩ ++ L' ∧
        (∀ (j : Nat) (a : Allocation), L'[j]? = some a → (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ ∃ ab, p = some (pre.length + j, ab))) ∧
        (∀ kb, kb ∉ [k0, k1, k13, k18, k19, k2, k7, k9, k10, k12] → pre.length ≤ kb → L'[kb - pre.length]? = L[kb - pre.length]?)) →
      Q (soloMachine prog gp fp vp M acc' ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c')) :
    Reaches o Q
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (pre ++ L) acc
        (concatFrame (SliceConcat.___i64___concat ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) ⟨x0, some (⟨k0⟩, ())⟩ ⟨x1, some (⟨k1⟩, ())⟩ ⟨x13, some (⟨k13⟩, ())⟩ ⟨x19, some (⟨k19⟩, ())⟩ ⟨x2, some (⟨k2⟩, ())⟩ ⟨x9, some (⟨k9⟩, ())⟩ ⟨x10, some (⟨k10⟩, ())⟩ k7 k12 k18 x7 x12 x18 (.BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩) 10 4 :: cf :: callers) out c) := by
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have eR := (List.getElem?_append_left (l₂ := L) hrl).trans hR
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := ho
  have hl12 : k12 < (pre ++ L).length := (List.getElem?_eq_some_iff.mp e12).1
  obtain ⟨B, hB⟩ : ∃ B, B = pre ++ L := ⟨_, rfl⟩
  have hnk : ∀ x, x ≠ r ∨ x < pre.length := fun x => by omega
  have hr0 : r ≠ k0 := by omega
  have hr1 : r ≠ k1 := by omega
  have hr13 : r ≠ k13 := by omega
  have hr18 : r ≠ k18 := by omega
  have hr19 : r ≠ k19 := by omega
  have hr2 : r ≠ k2 := by omega
  have hr7 : r ≠ k7 := by omega
  have hr9 : r ≠ k9 := by omega
  have hr10 : r ≠ k10 := by omega
  have hr12 : r ≠ k12 := by omega
  have hlr : r < (pre ++ L).length := by simp only [List.length_append]; omega
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = pre.length := ⟨_, rfl⟩
  rw [← hB] at hl12 hlr eR e0 e1 e13 e18 e19 e2 e7 e9 e10 e12 ⊢
  have hU : Unit → _ := fun _ => And.intro hcl (And.intro hR (And.intro hrl hB))
  clear hB hn0 hcl hR hR' hnk hslot hpt hes hesa
  rcases p with _ | ⟨kb, ab⟩
  all_goals
    first | (obtain ⟨p1, p2⟩ := hp0 _ _ rfl) | skip
    clear hp0
    have e00 : (0 : Int) < al := by exact_mod_cast hal.pos
    have e01 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
    have ep := hal.pow2
    try simp only [vecHdr, vecPtr, u64Bytes_align hal] at e7 fin
    try simp only [alignBytes] at e7 fin
    simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero, Int.toNat_natCast] at e0 e7 fin
    minirust_facts
    simp only [concatFrame, soloMachine] at ⊢

    minirust_walk_to []

    any_goals first
      | exact not_not.mpr hd1.symm
      | exact not_not.mpr hd2.symm
      | exact not_not.mpr hd10.symm
      | exact not_not.mpr hd12.symm
      | exact not_not.mpr hd18.symm
    refine Reaches.here (M := BasicMemory) (fin _ _ _ ?_)
    obtain ⟨hcl, hR, hrl, hB⟩ := hU ()
    subst hB
    simp (disch := omega) only [List.set_append_right, List.set_append_left]
    refine ⟨_, rfl, ?_, ?_⟩
    · intro j a h
      repeat (rcases getElem?_set_or h with ⟨hj, rfl⟩ | ⟨hj, h⟩; · first | exact .inl ⟨rfl, rfl⟩ | (exfalso; omega))
      rcases hcl j a h with h | h | h
      · exact .inl h
      · exact .inr h
      · exfalso; omega
    · intro x hx hxl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp (disch := omega) only [List.getElem?_set_ne]

end MiniRust.Library
