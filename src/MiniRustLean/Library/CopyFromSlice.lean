import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.Slices
import MiniRustLean.Library.VecCopyTo
import MiniRustLean.Library.VecToVec

/-!
# `<[T]>::copy_from_slice`, for every element type

Two slices of the same length, in different allocations or in one without an overlap. Their places are given as offsets in the
allocations; the slices of length 0, which may be dangling, are in `Library/CopyFromSliceZero.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `<[T]>::as_mut_ptr(&mut self)`.
minirust_generic_library SliceAsMutPtr from "rust/vec5.json" fn 237 also 270, 300
-- `<[T]>::copy_from_slice(&mut self, src)` and its body.
minirust_generic_library CopyFromSliceImpl from "rust/vec5.json" fn 146 also 171, 196 uses SliceLen, SliceAsPtr, SliceAsMutPtr, CopyNonoverlapping leaving 247
minirust_generic_library CopyFromSlice from "rust/vec5.json" fn 50 also 75, 100 uses CopyFromSliceImpl

/-- **`<[T]>::as_mut_ptr(&mut self)`** of the slice of `n` elements `S` at offset `sl.length` of the allocation `ks`: the pointer
to its first element. -/
theorem sliceAsMutPtr_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceAsMutPtr.Names) (pt : Ty) (sz al : Nat) (hb : SliceAsMutPtr.Body prog ns pt sz al) (hp : SliceAsMutPtr.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (n : Int) (hn : 0 ≤ n)
    (hn2 : sz * n < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      (sa + sl.length) % al = 0 →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks (sa + sl.length)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length) ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceAsMutPtr.slice_as_mut_ptr ns pt sz al) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out ks sa als kks sl S sr hk hslot hr h0 h1 hS hSl hsl has hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) hn
    omega
  have hcomm : n * (sz : Int) = sz * n := Int.mul_comm _ _
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

theorem sliceRef_at {sz al : Nat} {A : List Allocation} {n k a : Nat} {d : Bytes} {sa p : Int} {als : Nat} {kk : AllocationKind}
    (h : A[k]? = some ⟨d.toArray, sa, als, kk, true, ()⟩) (hp : p = sa + a) (hl : a + sz * n ≤ d.length) (hm : p % al = 0)
    (ha : LocalAddr sa 1 d.length) (hn : sz * n ≤ 9223372036854775807) : SliceRef sz al A n (some (k, p)) := by
  have e1 : (d.take a).length = a := by simp; omega
  have e2 : ((d.drop a).take (sz * n)).length = sz * n := by simp; omega
  have hd : d.take a ++ (d.drop a).take (sz * n) ++ d.drop (a + sz * n) = d := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  refine ⟨sa, als, kk, d.take a, (d.drop a).take (sz * n), d.drop (a + sz * n), by rw [hd]; exact h, e2, by rw [e1]; exact hp, hm,
    ?_, hn⟩
  obtain ⟨p1, p2, p3⟩ := ha
  have : (a : Int) + (sz * n : Nat) + (d.drop (a + sz * n)).length = d.length := by simp only [List.length_drop]; omega
  exact ⟨by omega, p2, by rw [e1, e2]; omega⟩


/-- `sliceAsPtr_summary` with the place of the slice as an offset `a` in the allocation. -/
theorem sliceAsPtr_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceAsPtr.Names) (pt : Ty) (sz al : Nat) (hb : SliceAsPtr.Body prog ns pt sz al) (hp : SliceAsPtr.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (nI : Int) (hn : 0 ≤ nI)
    (L : Nat) (hL : (L : Int) = sz * nI) (hL2 : L < 9223372036854775808) (a : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (d : Bytes) (p : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      pre[ks]? = some ⟨d.toArray, sa, als, kks, true, ()⟩ →
      p = sa + a →
      a + L ≤ d.length →
      p % al = 0 →
      LocalAddr sa 1 d.length →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks p ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceAsPtr.slice_as_ptr ns pt sz al) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out ks sa als kks d p hk hslot hr h0 h1 hS hp0 hl hm had hkr
  subst hp0
  have e1 : (d.take a).length = a := by simp; omega
  have e2 : ((d.drop a).take L).length = L := by simp; omega
  have hd : d.take a ++ (d.drop a).take L ++ d.drop (a + L) = d := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h := sliceAsPtr_summary o prog gp fp vp ns pt sz al hb hp hsz hal nI hn (by omega) pre k r raddr x0 x1 acc cf callers nb ub c out
    ks sa als kks (d.take a) ((d.drop a).take L) (d.drop (a + L)) hk hslot hr h0 h1 (by rw [hd]; exact hS) (by rw [e2]; exact hL)
    (by rw [e1]; exact hm)
    (by have : (a : Int) + L + (d.drop (a + L)).length = d.length := by simp only [List.length_drop]; omega
        rw [e1, e2]; obtain ⟨p1, p2, p3⟩ := had; exact ⟨by omega, p2, by omega⟩) hkr
  rw [e1] at h
  simpa [callFrame1] using h

/-- `sliceAsMutPtr_summary` with the place of the slice as an offset `a` in the allocation. -/
theorem sliceAsMutPtr_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceAsMutPtr.Names) (pt : Ty) (sz al : Nat) (hb : SliceAsMutPtr.Body prog ns pt sz al) (hp : SliceAsMutPtr.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (nI : Int) (hn : 0 ≤ nI)
    (L : Nat) (hL : (L : Int) = sz * nI) (hL2 : L < 9223372036854775808) (a : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (d : Bytes) (p : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      pre[ks]? = some ⟨d.toArray, sa, als, kks, true, ()⟩ →
      p = sa + a →
      a + L ≤ d.length →
      p % al = 0 →
      LocalAddr sa 1 d.length →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks p).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks p ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceAsMutPtr.slice_as_mut_ptr ns pt sz al) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out ks sa als kks d p hk hslot hr h0 h1 hS hp0 hl hm had hkr
  subst hp0
  have e1 : (d.take a).length = a := by simp; omega
  have e2 : ((d.drop a).take L).length = L := by simp; omega
  have hd : d.take a ++ (d.drop a).take L ++ d.drop (a + L) = d := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h := sliceAsMutPtr_summary o prog gp fp vp ns pt sz al hb hp hsz hal nI hn (by omega) pre k r raddr x0 x1 acc cf callers nb ub c out
    ks sa als kks (d.take a) ((d.drop a).take L) (d.drop (a + L)) hk hslot hr h0 h1 (by rw [hd]; exact hS) (by rw [e2]; exact hL)
    (by rw [e1]; exact hm)
    (by have : (a : Int) + L + (d.drop (a + L)).length = d.length := by simp only [List.length_drop]; omega
        rw [e1, e2]; obtain ⟨p1, p2, p3⟩ := had; exact ⟨by omega, p2, by omega⟩) hkr
  rw [e1] at h
  simpa [callFrame1] using h

/-- `copyNonoverlapping_summary` with the two places as offsets in their allocations. -/
theorem copyNonoverlapping_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyNonoverlapping.Names) (sz al : Nat) (M : Int) (hb : CopyNonoverlapping.Body prog ns sz al M) (hp : CopyNonoverlapping.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (cnt : Int) (hc : 0 < cnt) (hM : cnt ≤ M)
    (L : Nat) (hL : (L : Int) = sz * cnt) (hL2 : L < 9223372036854775808) (a b : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (ps pd : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩ →
      ps = sa + a →
      a + L ≤ ds.length →
      ps % al = 0 →
      LocalAddr sa 1 ds.length →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      pd = ad + b →
      b + L ≤ d.length →
      pd % al = 0 →
      LocalAddr ad 1 d.length →
      ks ≠ kd →
      r ≠ kd →
      (pd + L ≤ ps ∨ ps + L ≤ pd) →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(d.take b ++ ((ds.drop a).take L ++ d.drop (b + L))).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks ps).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd pd).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc ({ func := CopyNonoverlapping.ptr_copy_nonoverlapping ns sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨8⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks ds kd ad ald kkd d ps pd hk hslot hr h0 h1 h2 h3 hS hps hsl hsm hsa hT hpd htl htm had hsd hrd hov
  subst hps hpd
  obtain ⟨_, hr1, hr2⟩ := hr
  obtain ⟨_, h01, h02⟩ := h0
  have e1 : (ds.take a).length = a := by simp; omega
  have e2 : ((ds.drop a).take L).length = L := by simp; omega
  have hd : ds.take a ++ (ds.drop a).take L ++ ds.drop (a + L) = ds := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have f1 : (d.take b).length = b := by simp; omega
  have f2 : ((d.drop b).take L).length = L := by simp; omega
  have hf : d.take b ++ (d.drop b).take L ++ d.drop (b + L) = d := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h := copyNonoverlapping_summary o prog gp fp vp ns sz al M hb hp hsz hal cnt hc hM (by omega) pre k r raddr x0 x1 x2 x3
    acc cf callers nb ub c out ks sa als kks (ds.take a) ((ds.drop a).take L) (ds.drop (a + L)) kd ad ald kkd (d.take b) ((d.drop b).take L)
    (d.drop (b + L)) hk hslot hr1 (by simpa using hr2) h01 (by simpa using h02) h1 h2 h3 (by rw [hd]; exact hS) (by rw [e2]; exact hL)
    (by rw [e1]; exact hsm)
    (by have : (a : Int) + L + (ds.drop (a + L)).length = ds.length := by simp only [List.length_drop]; omega
        rw [e1, e2]; obtain ⟨p1, p2, p3⟩ := hsa; exact ⟨by omega, p2, by omega⟩)
    (by rw [hf]; exact hT) (by rw [f2]; exact hL) (by rw [f1]; exact htm)
    (by have : (b : Int) + L + (d.drop (b + L)).length = d.length := by simp only [List.length_drop]; omega
        rw [f1, f2]; obtain ⟨p1, p2, p3⟩ := had; exact ⟨by omega, p2, by omega⟩)
    hsd hrd (by rw [e1, f1, ← hL]; exact hov)
  rw [e1, f1] at h
  simpa [copyNonoverlappingFrame] using h

/-- The end of a `()` function that changed one allocation: the caller's slot for the result keeps its contents. -/
local macro "minirust_exit_unit " hR:term " and " hne:term : tactic => `(tactic| (
  refine Reaches.here (M := BasicMemory) ?_
  try minirust_exec
  unfold CallExit
  rw [set_slot_self (A := List.set _ _ _) ((List.getElem?_set_ne $hne).trans $hR)]
  refine ⟨_, _, _, ?_, rfl⟩
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    true_and]
  repeat' apply And.intro
  all_goals assumption))


/-- The body of `copyFromSlice_summary`. -/
theorem copyFromSliceImpl_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyFromSliceImpl.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : CopyFromSliceImpl.Body prog ns pt sz al sz al M) (hp : CopyFromSliceImpl.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes)
      (b n : Nat) (nI ps pd : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      nI = n →
      0 < n →
      nI ≤ M →
      sz * n ≤ 9223372036854775807 →
      pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩ →
      ps = sa + a →
      a + sz * n ≤ ds.length →
      ps % al = 0 →
      LocalAddr sa 1 ds.length →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      pd = ad + b →
      b + sz * n ≤ d.length →
      pd % al = 0 →
      LocalAddr ad 1 d.length →
      ks ≠ kd →
      ks ≠ r →
      kd ≠ r →
      (pd + (sz * n : Nat) ≤ ps ∨ ps + (sz * n : Nat) ≤ pd) →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(d.take b ++ ((ds.drop a).take (sz * n) ++ d.drop (b + sz * n))).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd pd ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks ps ++ (u64Bytes nI).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CopyFromSliceImpl.slice_copy_from_slice_impl ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨11⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks ds a kd ad ald kkd d b n nI ps pd hk hslot hr h0 h1 h2 hnI hn0 hnM hszn hS hps hsl hsm hsa2 hT hpd htl htm had hsd hsr hdr hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hQs : SliceRef sz al pre n (some (ks, ps)) := sliceRef_at hS hps hsl hsm hsa2 hszn
  have hQd : SliceRef sz al pre n (some (kd, pd)) := sliceRef_at hT hpd htl htm had hszn
  subst hps hpd
  obtain ⟨hsa20, hsa21, hsa22⟩ := id hsa2
  obtain ⟨had0, had1, had2⟩ := id had
  have hn3 : n < 9223372036854775808 := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  have hnn : nI * (sz : Int) = ((sz * n : Nat) : Int) := by rw [hnI]; push_cast; exact Int.mul_comm ..
  have hnn' : (sz : Int) * nI = ((sz * n : Nat) : Int) := by rw [hnI]; push_cast; rfl
  have hnI0 : 0 < nI := by omega
  have hnI1 : nI < 9223372036854775808 := by omega
  have hnIs : Unit → nI = n := fun _ => hnI
  clear hnI
  have hL0 : 0 < sz * n := Nat.mul_pos hsz hn0
  generalize sz * n = L at *
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SliceLen.slice_len]
  have hC := sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := some (kd, ad + b)) (n := n) (nI := nI)
  simp only [vecPtr] at hC
  have hnI := hnIs ()
  minirust_call2 hC entering 2
  clear hC hnI
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SliceLen.slice_len]
  have hC := sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := some (ks, sa + a)) (n := n) (nI := nI)
  simp only [vecPtr] at hC
  have hnI := hnIs ()
  minirust_call2 hC entering 2
  clear hC hnI
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SliceAsPtr.slice_as_ptr]
  minirust_call2 (sliceAsPtr_at o prog gp fp vp ns.SliceAsPtr pt sz al h_SliceAsPtr p_SliceAsPtr hsz hal nI (by omega) L (by omega) (by omega) a) entering 2
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SliceAsMutPtr.slice_as_mut_ptr]
  minirust_call2 (sliceAsMutPtr_at o prog gp fp vp ns.SliceAsMutPtr pt sz al h_SliceAsMutPtr p_SliceAsMutPtr hsz hal nI (by omega) L (by omega) (by omega) b) entering 2
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [SliceLen.slice_len]
  have hC := sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := some (kd, ad + b)) (n := n) (nI := nI)
  simp only [vecPtr] at hC
  have hnI := hnIs ()
  minirust_call2 hC entering 2
  clear hC hnI
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [CopyNonoverlapping.ptr_copy_nonoverlapping]
  minirust_call2 (copyNonoverlapping_at o prog gp fp vp ns.CopyNonoverlapping sz al M h_CopyNonoverlapping p_CopyNonoverlapping hsz hal nI (by omega) hnM L (by omega) (by omega) a b) entering 4
  simp only [soloMachine] at ⊢
  minirust_run 24 then minirust_exit_unit hR and hdr

/-- **`<[T]>::copy_from_slice(&mut self, src)`** of two slices of the same length `n > 0` in different allocations: the bytes
of `src` replace those of `self`. -/
theorem copyFromSlice_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyFromSlice.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : CopyFromSlice.Body prog ns pt sz al sz al M) (hp : CopyFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes)
      (b n : Nat) (nI ps pd : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      nI = n →
      0 < n →
      nI ≤ M →
      sz * n ≤ 9223372036854775807 →
      pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩ →
      ps = sa + a →
      a + sz * n ≤ ds.length →
      ps % al = 0 →
      LocalAddr sa 1 ds.length →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      pd = ad + b →
      b + sz * n ≤ d.length →
      pd % al = 0 →
      LocalAddr ad 1 d.length →
      ks ≠ kd →
      ks ≠ r →
      kd ≠ r →
      (pd + (sz * n : Nat) ≤ ps ∨ ps + (sz * n : Nat) ≤ pd) →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(d.take b ++ ((ds.drop a).take (sz * n) ++ d.drop (b + sz * n))).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd pd ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks ps ++ (u64Bytes nI).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := CopyFromSlice.slice_copy_from_slice ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks ds a kd ad ald kkd d b n nI ps pd hk hslot hr h0 h1 h2 hnI hn0 hnM hszn hS hps hsl hsm hsa2 hT hpd htl htm had hsd hsr hdr hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hQs : SliceRef sz al pre n (some (ks, ps)) := sliceRef_at hS hps hsl hsm hsa2 hszn
  have hQd : SliceRef sz al pre n (some (kd, pd)) := sliceRef_at hT hpd htl htm had hszn
  subst hps hpd
  obtain ⟨hsa20, hsa21, hsa22⟩ := id hsa2
  obtain ⟨had0, had1, had2⟩ := id had
  have hn3 : n < 9223372036854775808 := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  have hnn : nI * (sz : Int) = ((sz * n : Nat) : Int) := by rw [hnI]; push_cast; exact Int.mul_comm ..
  have hnn' : (sz : Int) * nI = ((sz * n : Nat) : Int) := by rw [hnI]; push_cast; rfl
  have hnI0 : 0 < nI := by omega
  have hnI1 : nI < 9223372036854775808 := by omega
  have hnIs : Unit → nI = n := fun _ => hnI
  clear hnI
  have hszI : Unit → _ := fun _ => hszn
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [CopyFromSliceImpl.slice_copy_from_slice_impl]
  have hnI := hnIs ()
  minirust_call2 (copyFromSliceImpl_summary o prog gp fp vp ns.CopyFromSliceImpl pt sz al M h_CopyFromSliceImpl p_CopyFromSliceImpl hpt0 hsz hsa hal) entering 3
  clear hnI
  simp only [soloMachine] at ⊢
  minirust_run 24 then minirust_exit_unit hR and hdr

end MiniRust.Library
