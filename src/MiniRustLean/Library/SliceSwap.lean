import MiniRustLean.Library.PtrCopyMem
import MiniRustLean.Library.VecCopyTo
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.VecLayout
import MiniRustLean.Proof.CallMem
import MiniRustLean.Proof.IntVar
import MiniRustLean.Proof.Tidy

/-!
# `<[T]>::swap` and `ptr::swap`, for every element type

Two elements of a slice change places, in the one allocation that holds the slice; the two may be the same element.
`swapBytes d a b sz` are the bytes after it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- `copyNonoverlapping_summary` of one element, from offset `a` of an allocation to a whole other one (a local). -/
theorem copyNonoverlapping_read_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyNonoverlapping.Names) (sz al : Nat) (M : Int) (hb : CopyNonoverlapping.Body prog ns sz al M) (hp : CopyNonoverlapping.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (hM : 1 ≤ M) (hsz2 : sz < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (d : Bytes) (a : Nat) (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (R : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[ks]? = some ⟨d.toArray, sa, als, kks, true, ()⟩ →
      a + sz ≤ d.length →
      (sa + a) % al = 0 →
      LocalAddr sa 1 d.length →
      pre[kd]? = some ⟨R.toArray, ad, ald, kkd, true, ()⟩ →
      R.length = sz →
      LocalAddr ad al sz →
      ks ≠ kd →
      r ≠ kd →
      (ad + sz ≤ sa + a ∨ sa + a + sz ≤ ad) →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨((d.drop a).take sz).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + a)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd ad).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 1, x3, 8, .Stack, true, ()⟩])
          acc ({ func := CopyNonoverlapping.ptr_copy_nonoverlapping ns sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨8⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks d a kd ad ald kkd R hk hslot hr h0 h1 h2 h3 hS ha has hsa hT hTl had hsd hrd hov
  subst hk
  obtain ⟨_, hr1, hr2⟩ := hr
  obtain ⟨_, h01, h02⟩ := h0
  have e1 : (d.take a).length = a := by simp; omega
  have e2 : ((d.drop a).take sz).length = sz := by simp; omega
  have hd : d.take a ++ (d.drop a).take sz ++ d.drop (a + sz) = d := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h := copyNonoverlapping_summary o prog gp fp vp ns sz al M hb hp hsz hal 1 (by omega) hM (by omega) pre pre.length r raddr x0 x1 x2 x3
    acc cf callers nb ub c out ks sa als kks (d.take a) ((d.drop a).take sz) (d.drop (a + sz)) kd ad ald kkd [] R [] rfl hslot
    hr1 (by simpa using hr2) h01 (by simpa using h02) h1 h2 h3 (by rw [hd]; exact hS) (by rw [e2]; omega) (by rw [e1]; exact has)
    (by have : (a : Int) + sz + (d.drop (a + sz)).length = d.length := by simp; omega
        rw [e1, e2]; obtain ⟨p1, p2, p3⟩ := hsa; exact ⟨by omega, p2, by omega⟩)
    (by simpa using hT) (by omega) (by simpa using had.1) (by obtain ⟨p1, p2, p3⟩ := had; exact ⟨by omega, p2, by simp; omega⟩)
    hsd hrd (by rw [e1]; simpa using hov)
  rw [e1] at h
  simpa [copyNonoverlappingFrame] using h

/-- `copyNonoverlapping_summary` of one element, from a whole allocation (a local) to offset `b` of another one. -/
theorem copyNonoverlapping_write_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyNonoverlapping.Names) (sz al : Nat) (M : Int) (hb : CopyNonoverlapping.Body prog ns sz al M) (hp : CopyNonoverlapping.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (hM : 1 ≤ M) (hsz2 : sz < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (S : Bytes) (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (b : Nat),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[ks]? = some ⟨S.toArray, sa, als, kks, true, ()⟩ →
      S.length = sz →
      LocalAddr sa al sz →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      b + sz ≤ d.length →
      (ad + b) % al = 0 →
      LocalAddr ad 1 d.length →
      ks ≠ kd →
      r ≠ kd →
      (ad + b + sz ≤ sa ∨ sa + sz ≤ ad + b) →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(d.take b ++ (S ++ d.drop (b + sz))).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sa).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + b)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 1, x3, 8, .Stack, true, ()⟩])
          acc ({ func := CopyNonoverlapping.ptr_copy_nonoverlapping ns sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨8⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks S kd ad ald kkd d b hk hslot hr h0 h1 h2 h3 hS hSl hsa hT hbd htl had hsd hrd hov
  subst hk
  obtain ⟨_, hr1, hr2⟩ := hr
  obtain ⟨_, h01, h02⟩ := h0
  have e1 : (d.take b).length = b := by simp; omega
  have e2 : ((d.drop b).take sz).length = sz := by simp; omega
  have hd : d.take b ++ (d.drop b).take sz ++ d.drop (b + sz) = d := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h := copyNonoverlapping_summary o prog gp fp vp ns sz al M hb hp hsz hal 1 (by omega) hM (by omega) pre pre.length r raddr x0 x1 x2 x3
    acc cf callers nb ub c out ks sa als kks [] S [] kd ad ald kkd (d.take b) ((d.drop b).take sz) (d.drop (b + sz)) rfl hslot
    hr1 (by simpa using hr2) h01 (by simpa using h02) h1 h2 h3 (by simpa using hS) (by omega) (by simpa using hsa.1)
    (by obtain ⟨p1, p2, p3⟩ := hsa; exact ⟨by omega, p2, by simp; omega⟩) (by rw [hd]; exact hT) (by rw [e2]; omega) (by rw [e1]; exact htl)
    (by have : (b : Int) + sz + (d.drop (b + sz)).length = d.length := by simp; omega
        rw [e1, e2]; obtain ⟨p1, p2, p3⟩ := had; exact ⟨by omega, p2, by omega⟩)
    hsd hrd (by rw [e1]; simpa using hov)
  rw [e1] at h
  simpa [copyNonoverlappingFrame] using h

-- `ptr::swap::<T>(x, y)`.
minirust_generic_library PtrSwap from "rust/vec5.json" fn 135 also 160, 185 uses CopyNonoverlapping, PtrCopy
-- `<[T]>::swap(&mut self, a, b)`.
minirust_generic_library SliceSwap from "rust/vec5.json" fn 42 also 67, 92 uses PtrSwap

/-- `d` after `ptr::swap` of its `sz` bytes at `a` with those at `b`: first `b`'s to `a`, then the old ones of `a` to `b`. -/
def swapBytes (d : Bytes) (a b sz : Nat) : Bytes :=
  (moveBytes d b a sz).take b ++ ((d.drop a).take sz ++ (moveBytes d b a sz).drop (b + sz))


theorem set_slot_self {A : List Allocation} {r : Nat} {e : Allocation} (h : A[r]? = some e) : A.set r e = A := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
  rw [← h2]; exact List.set_getElem_self h1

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


/-- **`ptr::swap::<T>(x, y)`**, `x` and `y` at offsets `a` and `b` of one allocation (the same or not). -/
theorem ptrSwap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PtrSwap.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : PtrSwap.Body prog ns sz al pt sz al M) (hp : PtrSwap.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsz2 : sz < 9223372036854775808) (hal : ElemAlign al)
    (hsa : sz % al = 0) (hM : 1 ≤ M) (habi : check_abi_compatibility pt pt = true) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (a b : Nat),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      LocalAddr ad 1 d.length →
      a + sz ≤ d.length →
      b + sz ≤ d.length →
      (ad + a) % al = 0 →
      (ad + b) % al = 0 →
      r ≠ kd →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(swapBytes d a b sz).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + a)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + b)).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := PtrSwap.ptr_swap ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨7⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kd ad ald kkd d a b hk hslot hr h0 h1 h2 hK had ha hb1 hma hmb hrk
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  obtain ⟨had0, had1, had2⟩ := id had
  simp only [swapBytes] at ⊢
  have hkl : kd < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyNonoverlapping.ptr_copy_nonoverlapping]
  have hov := (Fresh.of_noOverlap (by assumption) rfl : Fresh pre a_c_2 sz).disjoint hK
  simp only [List.size_toArray] at hov
  minirust_call2 (copyNonoverlapping_read_summary o prog gp fp vp ns.CopyNonoverlapping sz al M h_CopyNonoverlapping p_CopyNonoverlapping hsz hal hM hsz2) entering 4
  have hm1 : (moveBytes d b a sz).length = d.length := moveBytes_length hb1 ha
  have hml : ((d.drop a).take sz).length = sz := by simp; omega
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [PtrCopy.ptr_copy]
  minirust_call2 (ptrCopy_summary o prog gp fp vp ns.PtrCopy M sz al h_PtrCopy p_PtrCopy hsz hal 1 (by omega) hM sz (by omega) (by omega)) entering 4
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyNonoverlapping.ptr_copy_nonoverlapping]
  have hov2 : ad + (b : Int) + sz ≤ a_c_2 ∨ a_c_2 + sz ≤ ad + (b : Int) := by omega
  have hbm : b + sz ≤ (moveBytes d b a sz).length := by omega
  have hadm : LocalAddr ad 1 (moveBytes d b a sz).length := by rw [hm1]; exact had
  minirust_call2 (copyNonoverlapping_write_summary o prog gp fp vp ns.CopyNonoverlapping sz al M h_CopyNonoverlapping p_CopyNonoverlapping hsz hal hM hsz2) entering 4
  simp only [soloMachine] at ⊢
  minirust_facts
  minirust_run 24 then minirust_exit_unit hR and hrk.symm

/-- `ptrSwap_summary` with the two addresses as values, and the offsets given. -/
theorem ptrSwap_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PtrSwap.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : PtrSwap.Body prog ns sz al pt sz al M) (hp : PtrSwap.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsz2 : sz < 9223372036854775808) (hal : ElemAlign al)
    (hsa : sz % al = 0) (hM : 1 ≤ M) (habi : check_abi_compatibility pt pt = true) (a b : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (pa pb : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      pa = ad + a →
      pb = ad + b →
      LocalAddr ad 1 d.length →
      a + sz ≤ d.length →
      b + sz ≤ d.length →
      pa % al = 0 →
      pb % al = 0 →
      r ≠ kd →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(swapBytes d a b sz).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd pa).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd pb).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := PtrSwap.ptr_swap ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨7⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kd ad ald kkd d pa pb hk hslot hr h0 h1 h2 hK hpa hpb had ha hb1 hma hmb hrk
  subst hpa hpb
  exact ptrSwap_summary o prog gp fp vp ns pt sz al M hb hp hpt hsz hsz2 hal hsa hM habi pre k r raddr x0 x1 x2 acc cf callers nb ub c out
    kd ad ald kkd d a b hk hslot hr h0 h1 h2 hK had ha hb1 hma hmb hrk

/-- **`<[T]>::swap(&mut self, i, j)`** in bounds: the slice starts at offset `s` of an allocation, the elements `i` and `j`
of the buffer change places. -/
theorem sliceSwap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceSwap.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : SliceSwap.Body prog ns pt sz al sz al M) (hp : SliceSwap.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsz2 : sz < 9223372036854775808) (hal : ElemAlign al)
    (hsa : sz % al = 0) (hM : 1 ≤ M) (habi : check_abi_compatibility pt pt = true) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (s n i j : Nat) (p nI iI jI : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      LocalAddr ad 1 d.length →
      p = ad + s →
      p % al = 0 →
      s + sz * n ≤ d.length →
      sz * n ≤ 9223372036854775807 →
      nI = n →
      iI = i →
      jI = j →
      i < n →
      j < n →
      r ≠ kd →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(swapBytes d (s + sz * i) (s + sz * j) sz).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd p ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes iI, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes jI, x3, 8, .Stack, true, ()⟩])
          acc ({ func := SliceSwap.slice_swap ns pt sz al sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kd ad ald kkd d s n i j p nI iI jI hk hslot hr h0 h1 h2 h3 hK had hp0 hpa hsn hszn hnI hiI hjI hin hjn hrk
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  obtain ⟨had0, had1, had2⟩ := id had
  have hn3 : n < 9223372036854775808 := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  have hnn : nI * (sz : Int) = ((sz * n : Nat) : Int) := by rw [hnI]; push_cast; exact Int.mul_comm ..
  have hnn' : (sz : Int) * nI = ((sz * n : Nat) : Int) := by rw [hnI]; push_cast; rfl
  have hii : iI * (sz : Int) = ((sz * i : Nat) : Int) := by rw [hiI]; push_cast; exact Int.mul_comm ..
  have hjj : jI * (sz : Int) = ((sz * j : Nat) : Int) := by rw [hjI]; push_cast; exact Int.mul_comm ..
  have hie : sz * i + sz ≤ sz * n := by
    have := Nat.mul_le_mul_left sz (show i + 1 ≤ n by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hje : sz * j + sz ≤ sz * n := by
    have := Nat.mul_le_mul_left sz (show j + 1 ≤ n by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hia : (p + ((sz * i : Nat) : Int)) % al = 0 := by
    have h : ((sz * i : Nat) : Int) % al = 0 := by exact_mod_cast (show sz * i % al = 0 by rw [Nat.mul_mod, hsa]; simp)
    rw [Int.add_emod, hpa, h]; simp
  have hja : (p + ((sz * j : Nat) : Int)) % al = 0 := by
    have h : ((sz * j : Nat) : Int) % al = 0 := by exact_mod_cast (show sz * j % al = 0 by rw [Nat.mul_mod, hsa]; simp)
    rw [Int.add_emod, hpa, h]; simp
  have hnI0 : 0 ≤ nI := by omega
  have hnI1 : nI < 9223372036854775808 := by omega
  have hiI0 : 0 ≤ iI := by omega
  have hjI0 : 0 ≤ jI := by omega
  have hiI1 : iI < nI := by omega
  have hjI1 : jI < nI := by omega
  clear hnI hiI hjI
  generalize sz * n = L at *
  generalize sz * i = oi at *
  generalize sz * j = oj at *
  have hpa' : (ad + (s : Int)) % al = 0 := by rw [← hp0]; exact hpa
  have hia' : (ad + (s : Int) + (oi : Int)) % al = 0 := by rw [← hp0]; exact hia
  have hja' : (ad + (s : Int) + (oj : Int)) % al = 0 := by rw [← hp0]; exact hja
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [PtrSwap.ptr_swap]
  simp only [hii, hjj] at ⊢
  minirust_call2 (ptrSwap_at o prog gp fp vp ns.PtrSwap pt sz al M h_PtrSwap p_PtrSwap hpt0 hsz hsz2 hal hsa hM habi (s + oi) (s + oj)) entering 3
  simp only [soloMachine] at ⊢
  minirust_run 24 then minirust_exit_unit hR and hrk.symm

end MiniRust.Library
