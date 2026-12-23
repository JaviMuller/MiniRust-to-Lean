import MiniRustLean.Library.SliceIterNext

/-!
# `next` of `slice.iter().enumerate().take(n)`, for every element type of alignment 8

The loop of `Vec<T>::clone` (`rust/vec11.rs`) for elements that own memory.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

minirust_generic_library TakeEnumNext from "rust/vec11.json" fn 279 also 294, 314, 336 uses SliceIterNext

/-- `Iter::next`'s side conditions: the iterator's slot, in which `next` has already written the new count. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | (rw [List.getElem?_append_left (by rw [List.length_set]; assumption), List.getElem?_set_self (by assumption)]
         simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc]
         done)
      | (refine SliceRef.append _ (SliceRef.frame (by assumption) ?_)
         intro _ _ h
         cases h
         exact List.getElem?_set_ne (Ne.symm (by assumption))))

/-- **`<Take<Enumerate<slice::Iter<T>>> as Iterator>::next(&mut self)`** with `t + 1` steps left, of an iterator over `m + 1` elements at
`a`: `Some((i, pointer to the first one))`. -/
theorem takeEnumNext_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : TakeEnumNext.Names) (pt : Ty) (sz : Nat) (hb : TakeEnumNext.Body prog ns sz 8 pt sz) (hp : TakeEnumNext.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (ks : Nat) (a e i t : Int) (m : Nat),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(ptrBytes ks a ++ ptrBytes ks e ++ (u64Bytes i).toList ++ (u64Bytes (t + 1)).toList).toArray, ax, 8, kd, true, ()⟩ →
      e = a + sz * (m + 1) →
      0 ≤ i →
      i < 9223372036854775807 →
      0 ≤ t →
      t < 9223372036854775807 →
      LocalAddr ax 8 32 →
      kx ≠ r →
      SliceRef sz 8 pre (m + 1) (some (ks, a)) →
      ks ≠ r →
      ks ≠ kx →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(ptrBytes ks (a + sz) ++ ptrBytes ks e ++ (u64Bytes (i + 1)).toList ++ (u64Bytes t).toList).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes i ++ (ptrBytes ks a).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := TakeEnumNext.Take_next ns sz 8 pt sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd ks a e i t m hk hslot hr h0 h1 hX he hi0 hi1 ht0 ht1 hax hrk hQ hkr hkx
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hQ0 := hQ
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have hSl : (S.length : Int) = sz * (m + 1) := by exact_mod_cast hSl0
  have hm0 : (0 : Int) ≤ sz * m := Int.mul_nonneg (by omega) (by omega)
  have hms : (sz : Int) * (m + 1) = sz * m + sz := by rw [Int.mul_add, Int.mul_one]
  have hszn' : (sz : Int) * (m + 1) < 9223372036854775808 := by exact_mod_cast Nat.lt_succ_of_le hszn
  obtain ⟨has0, has1, has2⟩ := has
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  subst he
  try simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    sliceIterNext_some o prog gp fp vp ns.SliceIterNext pt sz 8 h_SliceIterNext p_SliceIterNext hpt0 hsz hsa hal
      pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd [] ((u64Bytes i).toList ++ (u64Bytes t).toList) ks (sa + sl.length) m
  simp only [List.length_nil, Int.ofNat_zero, Nat.cast_zero, Int.add_zero, List.nil_append] at hC
  minirust_call2 hC entering 2
  clear hC
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_facts
  minirust_run 24 then (first | minirust_return | minirust_return_junk)
/-- **`<Take<Enumerate<slice::Iter<T>>> as Iterator>::next(&mut self)`** with no step left: `None`, nothing changes. -/
theorem takeEnumNext_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : TakeEnumNext.Names) (pt : Ty) (sz : Nat) (hb : TakeEnumNext.Body prog ns sz 8 pt sz) (hp : TakeEnumNext.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(d ++ (u64Bytes 0).toList).toArray, ax, 8, kd, true, ()⟩ →
      d.length = 24 →
      LocalAddr ax 8 32 →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (Array.replicate 8 .Uninit ++ u64Bytes 0) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := TakeEnumNext.Take_next ns sz 8 pt sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd d hk hslot hr h0 h1 hX hdl hax hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, rfl⟩ : ∃ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, d = [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23] := by
    match d, hdl with
    | [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23], _ => exact ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, rfl⟩
  clear hdl
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
