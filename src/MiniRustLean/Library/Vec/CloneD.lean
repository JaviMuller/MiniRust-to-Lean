import MiniRustLean.Library.Vec.ConvertToVecD
import MiniRustLean.Library.Vec.DerefAt

/-!
# `to_vec` and `Vec::clone` for elements that own memory

`<[T]>::to_vec_in`, `<[T]>::to_vec` and `<Vec<T> as Clone>::clone`. `vecCloneD_cloneTo` has the form of its own hypothesis about the
elements (`RefCloneTo`), so that the clone of a recursive type follows by induction.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

minirust_generic_library ToVecInD from "../rust/vec11.json" fn 105 also 110, 116, 124 uses ConvertToVecD
minirust_generic_library SliceToVecD from "../rust/vec11.json" fn 50 also 53, 58, 65 uses ToVecInD
minirust_generic_library VecCloneD from "../rust/vec11.json" fn 51 also 54, 59, 66 uses VecDeref, ToVecInD

/-- Side conditions of the calls: the values of the caller's slice. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | (refine SliceVals.append (by assumption) _ ?_; assumption)
      | (refine SliceVals.append (by assumption) _ ?_; refine SliceVals.append (by assumption) _ ?_; assumption))

/-- The exit's bytes, written differently. -/
theorem CallExitH.of_bytes' {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {al : Nat}
    {b b' : Array (AbstractByte BasicProvenance)} {ids : List Nat} {post : List Allocation → Prop}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : CallExitH prog gp fp vp pre r raddr al b ids post cf callers nb out m) (e : b = b') :
    CallExitH prog gp fp vp pre r raddr al b' ids post cf callers nb out m := e ▸ h

set_option hygiene false in
/-- Behind the call that made the result: run to the return, then the caller's exit from the callee's. -/
local macro "own_exit" : tactic => `(tactic| (
    obtain ⟨ids', res, hge, hnd', hrl', junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    have hbd := (Rep.vec_good hg).bound _ _ _ _ hpost
    have hpost0 := hpost
    obtain ⟨cap', q', -, rfl, hc1, hc2, hc3, ⟨hq1, hq2, hq3⟩, -, -, -⟩ := Rep.vec_cases hsz hpost
    clear hpost
    rcases q' with _ | ⟨kq, aq⟩ <;>
    · (try simp only [vecAddr] at hq1 hq2 hq3)
      simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      (try minirust_store)
      minirust_run 24
      refine Reaches.here (M := BasicMemory) ?_
      refine ⟨ids', _, ?_, hnd', hrl', ?_⟩
      · intro i hi
        have := hge i hi
        (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at this)
        omega
      refine CallExitH.of_bytes' ⟨_, _, _, ?_, ?_, rfl⟩ ?_
      · (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢)
        minirust_call_junk hcj
      · refine (Rep.vec_good hg).local_ _ _ _ _ _ (fun i hi => ?_) hpost0
        have h1 := hge i hi
        have h2 := hbd i hi
        (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at h1 h2)
        minirust_lookup
        first | done | rfl | (congr 1; omega)
      · (try simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append])
        (try simp only [hN])
        (try simp only [List.length_nil, Nat.cast_zero])
        minirust_bytes_eq))

/-- **`<[T]>::to_vec_in(&self, Global)`** of a slice of elements that own memory: each is cloned. -/
theorem toVecInD_summary {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToVecInD.Names) (pt : Ty) (sz : Nat) (hb : ToVecInD.Body prog ns pt sz sz 8 8) (hp : ToVecInD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (hty : ∀ A x ids bs, rp A x ids bs → bs.length = sz → ∃ v, TypedBytes pt v bs)
    (xs : List α) (hn : sz * xs.length ≤ VEC_BYTES_MAX)
    (hcl : ∀ x ∈ xs, RefCloneTo o prog gp fp vp ns.ConvertToVecD.Node_clone pt sz 8 rp x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (idsx : List Nat),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      SliceVals sz rp pre xs idsx q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (fun m => ∃ (ids' : List Nat) (res : Bytes), (∀ i ∈ ids', k ≤ i) ∧ ids'.Nodup ∧ res.length = 24 ∧
        CallExitH prog gp fp vp pre r raddr 8 res.toArray ids' (fun A => Rep.vec sz 8 rp A xs ids' res) cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 q ++ (u64Bytes xs.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ToVecInD.slice_to_vec_in ns pt sz sz 8 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q idsx hk hslot hr h0 h1 h2 hQ hqr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hV := convertToVecD_vals o prog gp fp vp ns.ConvertToVecD pt sz h_ConvertToVecD p_ConvertToVecD hpt hsz hsa hsz2 rp hg hty xs hn hcl
  have hsl : sz * xs.length ≤ I64_MAX := by omega
  have hxl : xs.length ≤ sz * xs.length := Nat.le_mul_of_pos_left _ hsz
  rcases q with _ | ⟨ks, sp⟩
  · obtain ⟨rfl, rfl⟩ := hQ
    simp only [List.length_nil, Nat.cast_zero, Int.ofNat_zero] at hV ⊢
    have hQ : SliceVals sz rp pre [] [] none := ⟨rfl, rfl⟩
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ConvertToVecD.Node_to_vec]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => hV pre k r raddr x0 x1 x2 acc cf callers nb ub c out none []
    simp only [vecPtr, vecAddr] at hC
    minirust_call_h hC entering 3
    clear hC
    own_exit
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, hsp, hsp8, ⟨hs1, hs2, hs3⟩, -⟩ := hQ
    have hkr := hqr _ _ rfl
    subst hsp
    have hcI : (sz : Int) * xs.length = ((sz * xs.length : Nat) : Int) := by push_cast; rfl
    have hcI' : (xs.length : Int) * sz = ((sz * xs.length : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
    generalize hN : xs.length = N at *
    generalize hcb : sz * N = cb at *
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ConvertToVecD.Node_to_vec]
    minirust_call_h (fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => hV pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa + (sl.length : Int))) idsx) entering 3
    own_exit

/-- **`<[T]>::to_vec(&self)`** of a slice of elements that own memory: each is cloned. -/
theorem sliceToVecD_summary {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceToVecD.Names) (pt : Ty) (sz : Nat) (hb : SliceToVecD.Body prog ns pt sz sz 8 8) (hp : SliceToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (hty : ∀ A x ids bs, rp A x ids bs → bs.length = sz → ∃ v, TypedBytes pt v bs)
    (xs : List α) (hn : sz * xs.length ≤ VEC_BYTES_MAX)
    (hcl : ∀ x ∈ xs, RefCloneTo o prog gp fp vp ns.ToVecInD.ConvertToVecD.Node_clone pt sz 8 rp x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (idsx : List Nat),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      SliceVals sz rp pre xs idsx q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (fun m => ∃ (ids' : List Nat) (res : Bytes), (∀ i ∈ ids', k ≤ i) ∧ ids'.Nodup ∧ res.length = 24 ∧
        CallExitH prog gp fp vp pre r raddr 8 res.toArray ids' (fun A => Rep.vec sz 8 rp A xs ids' res) cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 q ++ (u64Bytes xs.length).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceToVecD.slice_to_vec ns pt sz sz 8 8) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q idsx hk hslot hr h0 h1 hQ hqr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hV := toVecInD_summary o prog gp fp vp ns.ToVecInD pt sz h_ToVecInD p_ToVecInD hpt hsz hsa hsz2 rp hg hty xs hn hcl
  have hsl : sz * xs.length ≤ I64_MAX := by omega
  have hxl : xs.length ≤ sz * xs.length := Nat.le_mul_of_pos_left _ hsz
  rcases q with _ | ⟨ks, sp⟩
  · obtain ⟨rfl, rfl⟩ := hQ
    simp only [List.length_nil, Nat.cast_zero, Int.ofNat_zero] at hV ⊢
    have hQ : SliceVals sz rp pre [] [] none := ⟨rfl, rfl⟩
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ToVecInD.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => hV pre k r raddr x0 x1 x2 acc cf callers nb ub c out none []
    simp only [vecPtr, vecAddr] at hC
    minirust_call_h hC entering 3
    clear hC
    own_exit
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, hsp, hsp8, ⟨hs1, hs2, hs3⟩, -⟩ := hQ
    have hkr := hqr _ _ rfl
    subst hsp
    have hcI : (sz : Int) * xs.length = ((sz * xs.length : Nat) : Int) := by push_cast; rfl
    have hcI' : (xs.length : Int) * sz = ((sz * xs.length : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
    generalize hN : xs.length = N at *
    generalize hcb : sz * N = cb at *
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ToVecInD.slice_to_vec_in]
    minirust_call_h (fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => hV pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa + (sl.length : Int))) idsx) entering 3
    own_exit

/-- **`<Vec<T> as Clone>::clone(&self)`** for elements that own memory: if each element's `clone` returns a new representation of
its value (`hcl`), so does the `Vec`'s. The values of a recursive type (`struct Node { c: Vec<Node> }`) follow by induction. -/
theorem vecCloneD_cloneTo {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecCloneD.Names) (pt : Ty) (sz : Nat) (hb : VecCloneD.Body prog ns pt sz 8 sz 8) (hp : VecCloneD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (hty : ∀ A x ids bs, rp A x ids bs → bs.length = sz → ∃ v, TypedBytes pt v bs)
    (xs : List α) (hn : sz * xs.length ≤ VEC_BYTES_MAX)
    (hcl : ∀ x ∈ xs, RefCloneTo o prog gp fp vp ns.ToVecInD.ConvertToVecD.Node_clone pt sz 8 rp x) :
    ∃ rt, RefCloneTo o prog gp fp vp ns.Vec_clone rt 24 8 (Rep.vec sz 8 rp) xs := by
  refine ⟨_, hp.Vec_clone, _, _, _, _, rfl, hb.Vec_clone, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax als kd dl pl dr ids hk hslot hr h0 h1 hX hax0 hax hkr hrp hpl hrid
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hpt8 : pt.layout T = .Sized sz 8 := hpt
  obtain ⟨cap, q, idsx, rfl, hc1, hc2, hc3, ⟨hq1, hq2, hq3⟩, -, hqi, hQ, d, hB⟩ := Rep.vec_cases hsz hrp
  have hqr : ∀ k a, q = some (k, a) → k ≠ r := fun k a h e => hrid (e ▸ hqi k a h)
  rw [hpl] at hax
  clear hrp hpl hrid hqi
  have hV := toVecInD_summary o prog gp fp vp ns.ToVecInD pt sz h_ToVecInD p_ToVecInD hpt hsz hsa hsz2 rp hg hty xs hn hcl
  have hD := fun pre k r raddr x0 x1 acc cf callers nb ub c out =>
    vecDeref_at_summary o prog gp fp vp ns.VecDeref pt sz 8 h_VecDeref p_VecDeref hpt hsz hsa hal
      pre k r raddr x0 x1 acc cf callers nb ub c out kx ax als kd dl dr q cap (xs.length : Nat) d
  have hxl : xs.length ≤ sz * xs.length := Nat.le_mul_of_pos_left _ hsz
  rcases q with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hQ
    simp only [List.length_nil, Nat.cast_zero, Int.ofNat_zero] at hV hX hD ⊢
    have hQ : SliceVals sz rp pre [] [] none := ⟨rfl, rfl⟩
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecDeref.Vec_deref]
    minirust_call2 hD entering 2
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ToVecInD.slice_to_vec_in]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => hV pre k r raddr x0 x1 x2 acc cf callers nb ub c out none []
    simp only [vecPtr, vecAddr] at hC
    minirust_call_h hC entering 3
    clear hC
    own_exit
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, hsp, hsp8, ⟨hs1, hs2, hs3⟩, -⟩ := hQ
    have hkr := hqr _ _ rfl
    subst hsp
    simp only [vecAddr] at hq1 hq2 hq3
    have hcI : (sz : Int) * xs.length = ((sz * xs.length : Nat) : Int) := by push_cast; rfl
    have hcI' : (xs.length : Int) * sz = ((sz * xs.length : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
    generalize hN : xs.length = N at *
    generalize hcb : sz * N = cb at *
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecDeref.Vec_deref]
    minirust_call2 hD entering 2
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ToVecInD.slice_to_vec_in]
    minirust_call_h (fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => hV pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (kb, sa + (sl.length : Int))) idsx) entering 3
    own_exit

end MiniRust.Library
