import MiniRustStd.Bundles.Step
import MiniRustStd.Iter.MapAdaptor
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
/-!
# `<Range<i64> as Iterator>::{next, nth}`, for a range inside a larger value

`StepBy<Range<i64>>` starts with its range: the summaries leave the bytes behind the range as they are.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`<Range<i64> as Iterator>::next`** of `s..e`, `s < e`: `Some(s)`, the range `s + 1..e`. The range may be the start of a larger value (`dr`). -/
theorem rangeNextI64_in_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextI64.Names) (hb : RangeNextI64.Body prog ns) (hp : RangeNextI64.Ptrs fp ns)
    (s e : Int) (hs : I64 s) (he : I64 e) (hse : s < e) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → 
      pre[kx]? = some ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 (16 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(i64Bytes (s + 1) ++ (i64Bytes e ++ dr)).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ (i64Bytes (s)).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextI64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dr hk hslot hr h0 h1 hX hax hrk
    subst hk
    obtain ⟨hs0, hs1⟩ := I64.bounds hs
    obtain ⟨he0, he1⟩ := I64.bounds he
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- `<Range<i64> as Iterator>::next` of an empty range: `None`, nothing changes. -/
theorem rangeNextI64_in_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNextI64.Names) (hb : RangeNextI64.Body prog ns) (hp : RangeNextI64.Ptrs fp ns)
    (s e : Int) (hs : I64 s) (he : I64 e) (hse : e ≤ s) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → 
      pre[kx]? = some ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 (16 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeNextI64.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dr hk hslot hr h0 h1 hX hax hrk
    subst hk
    obtain ⟨hs0, hs1⟩ := I64.bounds hs
    obtain ⟨he0, he1⟩ := I64.bounds he
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- `<Range<i64> as Iterator>::nth(n)` with `e ≤ s + n`: `None`, the range `e..e`. -/
theorem rangeNthI64_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNthI64.Names) (hb : RangeNthI64.Body prog ns) (hp : RangeNthI64.Ptrs fp ns)
    (s e : Int) (hs : I64 s) (he : I64 e) (n : Int) (hn : 0 ≤ n) (hn1 : n < U64_MOD) (hse : e ≤ s + n) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → 
      pre[kx]? = some ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 (16 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(i64Bytes (e) ++ (i64Bytes e ++ dr)).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (RangeNthI64.range_nth ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dr hk hslot hr h0 h1 h2 hX hax hrk
    subst hk
    obtain ⟨hs0, hs1⟩ := I64.bounds hs
    obtain ⟨he0, he1⟩ := I64.bounds he
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame2, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    rcases Int.lt_or_le n TWO_POW_63 with hn63 | hn63 <;> rcases Int.lt_or_le (s + n) TWO_POW_63 with hsn | hsn
    all_goals
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine] at ⊢)
          (try minirust_simp)
          (try with_reducible rfl)
          done
        on_goal 1 => minirust_junk_parts

/-- The signed decode of the 8 bytes of an unsigned number: `decode_signed64_emod` for a value that is not written as a remainder. -/
@[local minirust_simps ↓] theorem decode_signed64_unsigned (v : Int) (h0 : 0 ≤ v) (h1 : v < U64_MOD) :
    List.foldl (fun acc (b : UInt8) => acc * 256 + (b.toNat : Int))
      (if 128 ≤ (UInt8.ofNat (v.toNat / 72057594037927936)).toNat
        then ((UInt8.ofNat (v.toNat / 72057594037927936)).toNat : Int) - 256
        else ((UInt8.ofNat (v.toNat / 72057594037927936)).toNat : Int))
      [UInt8.ofNat (v.toNat / 281474976710656 % 256),
       UInt8.ofNat (v.toNat / 1099511627776 % 256),
       UInt8.ofNat (v.toNat / U32_MOD % 256),
       UInt8.ofNat (v.toNat / 16777216 % 256),
       UInt8.ofNat (v.toNat / 65536 % 256),
       UInt8.ofNat (v.toNat / 256 % 256),
       UInt8.ofNat (v.toNat % 256)] =
    if TWO_POW_63 ≤ v then v - U64_MOD else v := by
  have h := decode_signed64_emod v
  rwa [Int.emod_eq_of_lt h0 h1] at h

/-- `decode_signed64_unsigned` of a `Nat`. -/
@[local minirust_simps ↓] theorem decode_signed64_natCast (n : Nat) (h1 : n < U64_MOD) :
    List.foldl (fun acc (b : UInt8) => acc * 256 + (b.toNat : Int))
      (if 128 ≤ (UInt8.ofNat (n / 72057594037927936)).toNat
        then ((UInt8.ofNat (n / 72057594037927936)).toNat : Int) - 256
        else ((UInt8.ofNat (n / 72057594037927936)).toNat : Int))
      [UInt8.ofNat (n / 281474976710656 % 256),
       UInt8.ofNat (n / 1099511627776 % 256),
       UInt8.ofNat (n / U32_MOD % 256),
       UInt8.ofNat (n / 16777216 % 256),
       UInt8.ofNat (n / 65536 % 256),
       UInt8.ofNat (n / 256 % 256),
       UInt8.ofNat (n % 256)] =
    if TWO_POW_63 ≤ (n : Int) then (n : Int) - U64_MOD else (n : Int) := by
  have h := decode_signed64_unsigned (n : Int) (by omega) (by omega)
  simpa only [Int.toNat_natCast] using h

-- a start below 0 plus an `n` of `2 ^ 63` or more: the sum of the two signed values wraps around

@[local minirust_simps] theorem emod_sub_self (x : Int) : (x - U64_MOD) % U64_MOD = x % U64_MOD := by omega

@[local minirust_simps] theorem emod_emod_self (x : Int) : x % U64_MOD % U64_MOD = x % U64_MOD := by omega

/-- **`<Range<i64> as Iterator>::nth(n)`** of `s..e`, `s + n < e`: `Some(s + n)`, the range `s + n + 1..e`. -/
theorem rangeNthI64_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNthI64.Names) (hb : RangeNthI64.Body prog ns) (hp : RangeNthI64.Ptrs fp ns)
    (s e : Int) (hs : I64 s) (he : I64 e) (n : Int) (hn : 0 ≤ n) (hn1 : n < U64_MOD) (hse : s + n < e) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → 
      pre[kx]? = some ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 (16 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(i64Bytes (s + n + 1) ++ (i64Bytes e ++ dr)).toArray, ax, 8, kd, true, ()⟩) r raddr 8 (u64Bytes 1 ++ (i64Bytes (s + n)).toArray) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (RangeNthI64.range_nth ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dr hk hslot hr h0 h1 h2 hX hax hrk
    subst hk
    obtain ⟨hs0, hs1⟩ := I64.bounds hs
    obtain ⟨he0, he1⟩ := I64.bounds he
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    simp only [List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame2, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    rcases Int.lt_or_le n TWO_POW_63 with hn63 | hn63
    ·
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
          (try minirust_simp)
          (try with_reducible rfl)
          done
        on_goal 1 => minirust_junk_parts
    · have k0 : 0 ≤ s + n ∧ s + n < TWO_POW_63 := by omega
      have k1 : (s % U64_MOD - U64_MOD + (n % U64_MOD - U64_MOD)) % U64_MOD = s + n := by omega
      have k2 : (s % U64_MOD - U64_MOD + (n - U64_MOD)) % U64_MOD = s + n := by omega
      have k3 : (s + n) % U64_MOD = s + n := by omega
      have k5 : e % U64_MOD = e := by omega
      have k4 : (s + n + 1) % U64_MOD = s + n + 1 := by omega
      minirust_walk_to []
      all_goals
        (try simp only [emod_sub_self, emod_emod_self, k1, k2, k3, k4, k5] at ⊢)
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
          (try minirust_simp)
          (try with_reducible rfl)
          done
        on_goal 1 => minirust_junk_parts

end MiniRust.Library
