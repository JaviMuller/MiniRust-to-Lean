import MiniRustLean.Library.WithCapacity
import MiniRustLean.Library.VecReserve

/-!
# `vec![0; n]` for `i64`, in every program

`vec![elem; n]` is `<i64 as SpecFromElem>::from_elem(elem, n, Global)` (bundle `FromElem`,
fn 44). It asks `elem.is_zero()`: for `elem = 0` it allocates the buffer zeroed
(`RawVec::with_capacity_zeroed_in`, `rawVecInnerWithCapacityZeroedIn_summary` in
`Library/WithCapacity.lean`) and sets the length to `n`; `specFromElemZero_summary` states that
case. For any other element it allocates uninitialised memory (`Vec::with_capacity_in`) and
fills it with `Vec::extend_with` (bundle `ExtendWith`, fn 74), a loop that writes `n - 1` clones
and then the element itself; that path has no summary yet.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Field MiniRust.Simps.Sublist

-- `Vec::<i64>::extend_with(&mut self, n, value)`: `n` clones of `value` after the length.
minirust_library ExtendWith from "rust/lib.json" fn 74 uses RangeNext, VecReserve

-- `<i64 as SpecFromElem>::from_elem(elem, n, Global)`: `vec![elem; n]`.
minirust_library FromElem from "rust/lib.json" fn 44 uses WithCapacityZeroedIn, WithCapacityIn,
  ExtendWith

/-- `from_elem`'s frame right after the `Call` (block 14 is its start block): the return place
(the `Vec`, 24 bytes) and the arguments `elem`, `n`, `alloc` at `x0` to `x3`. -/
def fromElemFrame (ns : FromElem.Names) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := FromElem.i64_from_elem ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨14⟩
    next_stmt := 0
    extra := () }

/-- **`vec![0; n]` for `i64`** (`<i64 as SpecFromElem>::from_elem(0, n, Global)`),
`0 < n < 2^59`: `is_zero` holds, so the buffer is allocated zeroed
(`RawVec::with_capacity_zeroed_in`); the result is a new `Vec` of length and capacity `n` whose
buffer, a new live heap allocation `kh`, holds `n` zeros. -/
theorem specFromElemZero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromElem.Names) (hb : FromElem.Body prog ns) (hp : FromElem.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.g1 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < 18446744073709551616)
    (n : Int) (hn : 0 < n) (hn' : n < 576460752303423488) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      0 < x3 → x3 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧
          (ah % 8 = 0 ∧ 0 < ah ∧ ah + 8 * n < 18446744073709551616 ∧
            Fresh pre ah (8 * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (ptrBytes kh ah) n).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨(i64Data (List.replicate n.toNat 0)).toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes 0).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩])
          acc (fromElemFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3'
  subst hk
  have hZ := hb.WithCapacityZeroedIn; have pZ := hp.WithCapacityZeroedIn
  have := hZ.RawVecInner_with_capacity_zeroed_in; have := pZ.RawVecInner_with_capacity_zeroed_in
  revert hZ pZ
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hZ pZ
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  simp only [soloMachine, fromElemFrame, i64Bytes, i64LE, List.map_cons, List.map_nil, u64Bytes,
    Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  -- `is_zero` holds: zeroed memory
  minirust_steps_to [WithCapacityZeroedIn.RawVecInner_with_capacity_zeroed_in]
  minirust_call_h (rawVecInnerWithCapacityZeroedIn_summary o prog gp fp vp
    ns.WithCapacityZeroedIn hZ pZ n hn hn') entering 4
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append] at hpost ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kh, ah, by omega, ⟨ha0, ha1, by omega, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · rw [i64Data_replicate_zero, show 8 * n.toNat = (8 * n).toNat by omega]
    minirust_lookup_close hpost

end MiniRust.Library
