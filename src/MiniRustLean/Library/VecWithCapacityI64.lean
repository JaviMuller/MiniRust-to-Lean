import MiniRustLean.Library.WithCapacity
import MiniRustLean.Proof.Compose

/-!
# `Vec::<i64>::with_capacity_in`, in every program

`Vec::<i64>::with_capacity_in(cap, Global)` (bundle `VecWithCapacityInI64`, fn 208 of
`rust/vec2.json`) calls `RawVec::<i64>::with_capacity_in`, which calls
`RawVecInner::with_capacity_in` (`rawVecInnerWithCapacityIn_summary`, `Library/WithCapacity.lean`),
and returns `Vec { buf, len: 0 }`. `slice::to_vec` uses it for the copy's destination.
-/

namespace MiniRust.Library
open MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Field MiniRust.Simps.Sublist

minirust_library VecWithCapacityInI64 from "rust/vec2.json" fn 208 uses WithCapacityIn

/-- `Vec::<i64>::with_capacity_in`'s frame right after the `Call` (block 3 is its start block): the
return place (the `Vec`, 24 bytes) and the arguments `capacity`, `alloc` at `x0` to `x2`. -/
def vecWithCapacityInI64Frame (ns : VecWithCapacityInI64.Names) (k : Nat) (x0 x1 x2 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecWithCapacityInI64.Vec_with_capacity_in ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`Vec::<i64>::with_capacity_in(cap, Global)`**, `0 < cap < 2^59`: a new heap allocation
`kh` of `8 * cap` uninitialised bytes; the result is `Vec { cap, ptr: kh, len: 0 }`. -/
theorem vecWithCapacityInI64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecWithCapacityInI64.Names) (hb : VecWithCapacityInI64.Body prog ns)
    (hp : VecWithCapacityInI64.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      0 < x2 → x2 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % 8 = 0 ∧ 0 < ah ∧ ah + 8 * cap < 18446744073709551616 ∧
            Fresh pre ah (8 * cap)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr cap (ptrBytes kh ah) 0).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨Array.replicate (8 * cap).toNat .Uninit, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cap, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (vecWithCapacityInI64Frame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2'
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  simp only [soloMachine, vecWithCapacityInI64Frame, u64Bytes, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [WithCapacityIn.RawVecInner_with_capacity_in]
  minirust_call_h (rawVecInnerWithCapacityIn_summary o prog gp fp vp ns.WithCapacityIn h_WithCapacityIn p_WithCapacityIn cap
    hc hc') entering 4
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append] at hpost ⊢
  repeat minirust_step
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · minirust_lookup_close hpost

end MiniRust.Library
