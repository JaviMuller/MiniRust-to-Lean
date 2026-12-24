import MiniRustLean.Library.VecExtendWith
import MiniRustLean.Library.VecZeroed
import MiniRustLean.Proof.RefCall
import MiniRustLean.Proof.IntVar
import MiniRustLean.Proof.CallMem

/-!
# `vec![elem; n]`, for every element type

`<T as SpecFromElem>::from_elem`. `<T as IsZero>::is_zero` and `T`'s `clone` are arguments (`RefCallTo`): one theorem for a
value of zero bytes (the buffer comes from `alloc_zeroed`), one for `n = 0` of such a value, one for any other value
(`Vec::extend_with`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `<T as SpecFromElem>::from_elem(elem, n, alloc)` (`vec![elem; n]`); `<T as IsZero>::is_zero` is left out.
minirust_generic_library FromElem from "rust/vec2.json" fn 32 also 33, 34, 35 uses WithCapacityZeroedInner, VecWithCapacityIn, ExtendWith leaving 73


/-- **`vec![elem; n]`**, `n > 0`, of a value whose `is_zero` returns `true`: `n` elements of zero bytes, from
`alloc_zeroed`. -/
theorem fromElem_zeroed_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromElem.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : FromElem.Body prog ns sz al pt sz al M) (hp : FromElem.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hz : RefCallTo o prog gp fp vp ns.usize_is_zero sz al .Bool 1 1 pl [.Init 1 none])
    (n : Int) (hn0 : 0 < n) (hn : sz * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 al sz →
      LocalAddr x2 8 8 →
      LocalAddr x3 1 0 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (vecPtr al (some (kn, an))) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(List.replicate (sz * n).toNat (.Init 0 none)).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x1, al, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩])
          acc ({ func := FromElem.usize_from_elem ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ n by omega) (show (0 : Int) ≤ sz by omega)
    omega
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  obtain ⟨⟨pz, hpz⟩, _, lsz, blz, stz, rfl, hfz, hzc⟩ := hz.whole
  simp only [FnIn, FnAt, Map.get?] at hpz hfz
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 hzc entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [WithCapacityZeroedInner.RawVecInner_with_capacity_zeroed_in]
  minirust_call_h (withCapacityZeroedInner_summary o prog gp fp vp ns.WithCapacityZeroedInner h_WithCapacityZeroedInner p_WithCapacityZeroedInner pl.length al hsz hsz2 hal n hn0 hn) entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [vecHdr, vecPtr] at ⊢
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

/-- **`vec![elem; 0]`** of a value whose `is_zero` returns `true`: the empty `Vec`, without a buffer. -/
theorem fromElem_zeroed_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromElem.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : FromElem.Body prog ns sz al pt sz al M) (hp : FromElem.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hz : RefCallTo o prog gp fp vp ns.usize_is_zero sz al .Bool 1 1 pl [.Init 1 none]) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 al sz →
      LocalAddr x2 8 8 →
      LocalAddr x3 1 0 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr al none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x1, al, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩])
          acc ({ func := FromElem.usize_from_elem ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  obtain ⟨⟨pz, hpz⟩, _, lsz, blz, stz, rfl, hfz, hzc⟩ := hz.whole
  simp only [FnIn, FnAt, Map.get?] at hpz hfz
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 hzc entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [WithCapacityZeroedInner.RawVecInner_with_capacity_zeroed_in]
  minirust_call2 (withCapacityZeroedInner_zero_summary o prog gp fp vp ns.WithCapacityZeroedInner h_WithCapacityZeroedInner p_WithCapacityZeroedInner pl.length al hsz hsz2 hal) entering 4
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header (`vecHdr`, `vecPtr`) unfolded to the bytes the executor wrote. -/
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

/-- **`vec![elem; n]`**, `n > 0`, of a value whose `is_zero` returns `false`: `n` copies of `elem`, by `extend_with`. -/
theorem fromElem_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromElem.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : FromElem.Body prog ns sz al pt sz al M) (hp : FromElem.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hz : RefCallTo o prog gp fp vp ns.usize_is_zero sz al .Bool 1 1 pl [.Init 0 none])
    (hcl : RefCallTo o prog gp fp vp ns.ExtendWith.impls_clone sz al pt sz al pl pl) (hM : 0 ≤ M)
    (n : Nat) (hn0 : 0 < n) (hn : (sz : Int) * n ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 al sz →
      LocalAddr x2 8 8 →
      LocalAddr x3 1 0 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * n < 18446744073709551616 ∧ Fresh pre an (sz * n)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr n (vecPtr al (some (kn, an))) n).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨((List.replicate n pl).flatten).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x1, al, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨#[], x3, 1, .Stack, true, ()⟩])
          acc ({ func := FromElem.usize_from_elem ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨14⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out  hk hslot hr h0 h1 h2 h3 
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have n0 : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have n1 : (n : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (n : Int) by omega)
    omega
  have n2 : (sz : Int) ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (n : Int) by omega) (show (0 : Int) ≤ sz by omega)
    omega
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  obtain ⟨⟨pz, hpz⟩, _, lsz, blz, stz, rfl, hfz, hzc⟩ := hz.whole
  simp only [FnIn, FnAt, Map.get?] at hpz hfz
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 hzc entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  rename List Allocation => jk
  minirust_steps_to [VecWithCapacityIn.Vec_with_capacity_in]
  minirust_call_h (vecWithCapacityIn_summary o prog gp fp vp ns.VecWithCapacityIn pl.length al hsz hsz2 hal h_VecWithCapacityIn p_VecWithCapacityIn n (by omega) (by omega)) entering 3
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  have hsplit := CallJunk.split hcj (by simp) hpost (by simpa using hkn)
  clear hcj hpost hkn
  obtain ⟨j₁, j₂, rfl, hkn, hd₁, hd₂⟩ := hsplit
  simp at hkn
  have hnoheap₁ := CallExit.junk_noHeap hd₁
  have hnoheap₂ := CallExit.junk_noHeap hd₂
  replace hkn : kn = pre.length + (jk.length + (j₁.length + 3) + 10) := by omega
  subst hkn
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_steps_to [ExtendWith.Vec_extend_with]
  have hloc : LocalAddr an al (pl.length * n) := ⟨ha0, ha1, by rw [Int.natCast_mul]; exact ha2⟩
  minirust_call_vec (extendWith_fresh_summary o prog gp fp vp ns.ExtendWith pt pl.length al M h_ExtendWith p_ExtendWith hsz hsz2 hal hpt0 hsa v pl rfl hT0
    hcl n hM hn0 (by omega) (kd := .Stack) (kb := pre.length + (jk.length + (j₁.length + 3) + 10)) (ab := an)) entering 4
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (jk.length + (j₁.length + 3) + 10), an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

end MiniRust.Library
