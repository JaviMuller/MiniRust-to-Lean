import MiniRustLean.Library.Bundles.Chars
import MiniRustLean.Library.Slice.IterNext
import MiniRustLean.Proof.Return

/-!
# `<str::Chars as Iterator>::next`, for an ASCII character and at the end

The iterator is the pair of the addresses of the next byte and of the string's end.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign


/-- The 4 bytes of a `u32` value, or of a `char`'s code point (little endian). -/
def u32Bytes (v : Int) : Bytes :=
  [.Init (UInt8.ofNat (v.toNat % 256)) none, .Init (UInt8.ofNat (v.toNat / 256 % 256)) none,
    .Init (UInt8.ofNat (v.toNat / 65536 % 256)) none, .Init (UInt8.ofNat (v.toNat / 16777216)) none]

theorem u32Bytes_ascii {v : Int} (h0 : 0 ≤ v) (h1 : v < 128) :
    u32Bytes v = [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] := by
  have e0 : v.toNat % 256 = v.toNat := by omega
  have e1 : v.toNat / 256 % 256 = 0 := by omega
  have e2 : v.toNat / 65536 % 256 = 0 := by omega
  have e3 : v.toNat / 16777216 = 0 := by omega
  simp only [u32Bytes, e0, e1, e2, e3]
  rfl

set_option hygiene false in
/-- The exit: the dead allocations taken apart, the result's bytes compared as numbers. -/
local macro "chars_return" : tactic => `(tactic| (
    refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    apply CallExit.of_bytes
    on_goal 1 =>
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts
    all_goals
      first
        | (simp only [u32Bytes_ascii hv0 hv1]; done)
        | (simp only [u32Bytes_ascii hv0 hv1]; rfl)
        | minirust_bytes_eq))

/-- `Iter::next`'s side conditions: the string behind the caller's allocations. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine SliceRef.append _ ?_; assumption))

-- The byte read is the first one after a prefix `sl`, and its value is not negative.
section
private theorem natCast_neg_false (n : Nat) : ((n : Int) < 0) = False := by simp
attribute [local minirust_simps] List.drop_eq_nil_of_le Int.natCast_nonneg natCast_neg_false
/-- `core::str::validations::next_code_point` where the next byte `v` is below 128: `Some(v)`, and the iterator behind it. -/
theorem nextCodePoint_ascii (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CharsNext.Names) (hb : CharsNext.Body prog ns) (hp : CharsNext.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (v : Int) (m : Nat),
      pre.length = k →
      RetSlot pre r raddr 8 4 →
      LocalAddr raddr 4 8 →
      LocalAddr x0 4 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(ptrBytes ks (sa + sl.length) ++ ptrBytes ks (sa + sl.length + (m + 1))).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      pre[ks]? = some ⟨(sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr).toArray, sa, als, kks, true, ()⟩ →
      LocalAddr sa 1 (sl.length + 1 + sr.length) →
      m ≤ sr.length →
      sl.length + 1 + sr.length < TWO_POW_63 →
      ks ≠ r →
      ks ≠ kx →
      0 ≤ v →
      v < 128 →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(ptrBytes ks (sa + sl.length + 1) ++ ptrBytes ks (sa + sl.length + (m + 1))).toArray, ax, 8, kd, true, ()⟩) r raddr 4 (.Init 1 none :: .Init 0 none :: .Init 0 none :: .Init 0 none :: u32Bytes v).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CharsNext.validations_next_code_point ns) 27 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd ks sa als kks sl sr v m hk hslot hr h0 h1 hX hax hrk hS has hm hle hkr hkx hv0 hv1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hQ : SliceRef 1 1 pre (m + 1) (some (ks, sa + sl.length)) := by
    refine ⟨sa, als, kks, sl, .Init (UInt8.ofNat (v.toNat % 256)) none :: sr.take m, sr.drop m, ?_, ?_, rfl, by omega, ?_, by omega⟩
    · rw [hS]; simp
    · simp; omega
    · have := has; simp only [LocalAddr, List.length_cons, List.length_take, List.length_drop] at this ⊢; omega
  have hX0 := hX
  obtain ⟨has0, has1, has2⟩ := has
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    sliceIterNext_some_summary o prog gp fp vp ns.SliceIterNext (.Int ⟨.Unsigned, 1⟩) 1 1 h_SliceIterNext p_SliceIterNext rfl (by decide) rfl (.inl rfl)
      pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd [] [] ks (sa + sl.length) m
  simp only [List.length_nil, Nat.cast_zero, Nat.cast_one, Int.one_mul, Int.add_zero, List.nil_append, List.append_nil] at hC
  simp only [ptrBytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
  minirust_facts
  simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  minirust_call2 hC entering 2
  clear hC
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  have hS1 : pre[ks]? = some ⟨(sl ++ [(AbstractByte.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance)] ++ sr).toArray, sa, als, kks, true, ()⟩ := by rw [hS]; simp
  clear hS hQ
  minirust_facts
  minirust_run 120 then chars_return

/-- **`<Chars as Iterator>::next(&mut self)`** where the next byte `v` is below 128: that character, and the iterator behind it. -/
theorem charsNext_ascii_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CharsNext.Names) (hb : CharsNext.Body prog ns) (hp : CharsNext.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (v : Int) (m : Nat),
      pre.length = k →
      RetSlot pre r raddr 4 4 →
      LocalAddr raddr 4 4 →
      LocalAddr x0 4 4 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(ptrBytes ks (sa + sl.length) ++ ptrBytes ks (sa + sl.length + (m + 1))).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      pre[ks]? = some ⟨(sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr).toArray, sa, als, kks, true, ()⟩ →
      LocalAddr sa 1 (sl.length + 1 + sr.length) →
      m ≤ sr.length →
      sl.length + 1 + sr.length < TWO_POW_63 →
      ks ≠ r →
      ks ≠ kx →
      0 ≤ v →
      v < 128 →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(ptrBytes ks (sa + sl.length + 1) ++ ptrBytes ks (sa + sl.length + (m + 1))).toArray, ax, 8, kd, true, ()⟩) r raddr 4 (u32Bytes v).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 4 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CharsNext.Chars_next ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd ks sa als kks sl sr v m hk hslot hr h0 h1 hX hax hrk hS has hm hle hkr hkx hv0 hv1
  subst hk
  have hb0 := hb; have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, hrl, hR, hR'⟩ := hslot.elim4
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hQ : SliceRef 1 1 pre (m + 1) (some (ks, sa + sl.length)) := by
    refine ⟨sa, als, kks, sl, .Init (UInt8.ofNat (v.toNat % 256)) none :: sr.take m, sr.drop m, ?_, ?_, rfl, by omega, ?_, by omega⟩
    · rw [hS]; simp
    · simp; omega
    · have := has; simp only [LocalAddr, List.length_cons, List.length_take, List.length_drop] at this ⊢; omega
  have hX0 := hX
  obtain ⟨has0, has1, has2⟩ := has
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  simp only [ptrBytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
  minirust_facts
  simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CharsNext.validations_next_code_point]
  have hX2 := hX0
  minirust_call2 (nextCodePoint_ascii o prog gp fp vp ns hb0 hp0) entering 2
  clear hX2 hX0 hb0 hp0
  simp only [u32Bytes_ascii hv0 hv1] at ⊢
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  clear hS hQ
  minirust_facts
  minirust_run 120 then chars_return
end

/-- **`<Chars as Iterator>::next(&mut self)`** at the end of the string: `None`, nothing changes. -/
theorem charsNext_none_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CharsNext.Names) (hb : CharsNext.Body prog ns) (hp : CharsNext.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 4 4 →
      LocalAddr raddr 4 4 →
      LocalAddr x0 4 4 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(vecPtr 1 q ++ vecPtr 1 q).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      0 < vecAddr 1 q →
      vecAddr 1 q < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 4 #[.Init 255 none, .Init 255 none, .Init 255 none, .Init 255 none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 4 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CharsNext.Chars_next ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd q hk hslot hr h0 h1 hX hax hrk hq0 hq1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, hrl, hR, hR'⟩ := hslot.elim4
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    sliceIterNext_none_summary o prog gp fp vp ns.SliceIterNext (.Int ⟨.Unsigned, 1⟩) 1 1 h_SliceIterNext p_SliceIterNext rfl (by decide) rfl (.inl rfl)
      pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd [] [] q
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero, List.nil_append, List.append_nil] at hC
  minirust_facts
  simp only [soloMachine, callFrame1, vecHdr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  minirust_call2 hC entering 2
  clear hC
  simp only [optPtrBytes] at ⊢
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_facts
  minirust_run 120 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
