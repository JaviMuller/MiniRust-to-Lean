import MiniRustLean.Library.VecExtendLoop
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.RefCall
import MiniRustLean.Proof.IntVar
import MiniRustLean.Proof.CallMem

/-!
# `Vec::<T>::extend_with`, for every element type

`extendWith_summary`: `n` copies of `value` behind the elements, with room for them in the buffer; it is stated with `CallMem`
(`Proof/CallMem.lean`), because the callee leaves more dead stack slots than a caller should see.
`extendWith_fresh_summary`: the same for the empty `Vec` that `vec![x; n]` has just allocated.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- `Range::next`'s side conditions: the range's slot through the loop's `set`s. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      simp (disch := first | omega | (simp only [List.length_set, List.length_append]; omega)) only
        [List.getElem?_append_left, List.getElem?_set_self, List.getElem?_set_ne]
      try rfl))


/-- Every allocation of `l` at an index in `P` but not in `S` is a dead stack allocation. -/
def DeadBut (P : Nat → Prop) (S : List Nat) (l : List Allocation) : Prop :=
  ∀ i a, P i → i ∉ S → l[i]? = some a → a.live = false ∧ a.kind = .Stack

theorem DeadBut.out {P : Nat → Prop} {l : List Allocation} (h : DeadBut P [] l) :
    ∀ i a, P i → l[i]? = some a → a.live = false ∧ a.kind = .Stack :=
  fun i a hi => h i a hi List.not_mem_nil

theorem DeadBut.set_dead {P : Nat → Prop} {S : List Nat} {l : List Allocation} {i : Nat} {a : Allocation}
    (ha : a.live = false ∧ a.kind = .Stack) (h : DeadBut P (i :: S) l) : DeadBut P S (l.set i a) := by
  intro j b hj hS hb
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set] at hb
    split at hb
    · split at hb
      · cases hb; exact ha
      · cases hb
    · exact absurd rfl (by assumption)
  · rw [List.getElem?_set_ne hij] at hb
    exact h j b hj (by simp only [List.mem_cons, not_or]; exact ⟨fun h => hij h.symm, hS⟩) hb

theorem DeadBut.set_live {P : Nat → Prop} {S : List Nat} {l : List Allocation} {i : Nat} {a : Allocation}
    (hi : i ∈ S ∨ ¬ P i) (h : DeadBut P S l) : DeadBut P S (l.set i a) := by
  intro j b hj hS hb
  have hij : i ≠ j := by
    rintro rfl
    exact hi.elim hS (fun h => h hj)
  rw [List.getElem?_set_ne hij] at hb
  exact h j b hj hS hb

theorem DeadBut.append {P : Nat → Prop} {S : List Nat} {l l' : List Allocation}
    (h' : ∀ a ∈ l', a.live = false ∧ a.kind = .Stack) (h : DeadBut P S l) : DeadBut P S (l ++ l') := by
  intro j b hj hS hb
  rcases Nat.lt_or_ge j l.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hb; exact h j b hj hS hb
  · rw [List.getElem?_append_right hge] at hb; exact h' b (List.mem_of_getElem? hb)

theorem deadList_cons {a : Allocation} {l : List Allocation} (ha : a.live = false ∧ a.kind = .Stack)
    (h : ∀ b ∈ l, b.live = false ∧ b.kind = .Stack) : ∀ b ∈ a :: l, b.live = false ∧ b.kind = .Stack := by
  intro b hb; rcases List.mem_cons.mp hb with rfl | hb; exacts [ha, h b hb]

theorem deadList_append {l l' : List Allocation} (h : ∀ b ∈ l, b.live = false ∧ b.kind = .Stack)
    (h' : ∀ b ∈ l', b.live = false ∧ b.kind = .Stack) : ∀ b ∈ l ++ l', b.live = false ∧ b.kind = .Stack := by
  intro b hb; rcases List.mem_append.mp hb with hb | hb; exacts [h b hb, h' b hb]

theorem dead_from {p l : List Allocation} (h : ∀ b ∈ l, b.live = false ∧ b.kind = .Stack) (i : Nat) (a : Allocation)
    (hi : p.length ≤ i) (ha : (p ++ l)[i]? = some a) : a.live = false ∧ a.kind = .Stack := by
  rw [List.getElem?_append_right hi] at ha; exact h a (List.mem_of_getElem? ha)

/-- An index `t` of `E` outside the locals at `k` is none of the indices of the loop's locals. -/
theorem ewIdx {k N i7 i12 i15 i16 i19 t : Nat} (ht : t < N) (h7 : N ≤ i7) (h12 : i7 < i12) (h15 : i12 < i15) (h16 : i15 < i16)
    (h19 : i16 < i19) (h : t < k ∨ k + 7 < t) :
    i7 ≠ t ∧ i12 ≠ t ∧ i15 ≠ t ∧ i16 ≠ t ∧ i19 ≠ t ∧ k ≠ t ∧ k + 1 ≠ t ∧ k + 2 ≠ t ∧ k + 3 ≠ t ∧ k + 4 ≠ t ∧ k + 5 ≠ t ∧
      k + 6 ≠ t ∧ k + 7 ≠ t ∧ ¬ (k ≤ t ∧ t < k + 8 ∨ N ≤ t) := by
  rcases h with h | h <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

theorem ewLoc {k i : Nat} (h : k ≤ i) (h' : i < k + 8) :
    i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 ∨ i = k + 4 ∨ i = k + 5 ∨ i = k + 6 ∨ i = k + 7 := by omega

local macro "minirust_dead_list" : tactic => `(tactic| (
  repeat' first
    | assumption
    | exact fun _ h => absurd h List.not_mem_nil
    | refine deadList_cons ⟨rfl, rfl⟩ ?_
    | refine deadList_append ?_ ?_))

/-- `CallMem` of a memory given by `set`s on `E` and appended dead allocations; the hypotheses are `extendWith_tail`'s. -/
local macro "minirust_callmem" hN:ident hxN:ident hbN:ident hrN:ident hxk:ident hbk:ident hrk:ident h7:ident h12:ident h15:ident
    h16:ident h19:ident hdead:ident hxb:ident hrx:ident hrb:ident hR:ident : tactic => `(tactic| (
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, hPx⟩ := ewIdx $hxN $h7 $h12 $h15 $h16 $h19 $hxk
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hPb⟩ := ewIdx $hbN $h7 $h12 $h15 $h16 $h19 $hbk
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, hPr⟩ := ewIdx $hrN $h7 $h12 $h15 $h16 $h19 $hrk
  have nxb := $hxb
  have nxb' := Ne.symm $hxb
  have nrx := Ne.symm $hrx
  have nrb := Ne.symm $hrb
  have nR := $hR
  have lx := Nat.lt_of_lt_of_le $hxN $hN
  have lb := Nat.lt_of_lt_of_le $hbN $hN
  have lr := Nat.lt_of_lt_of_le $hrN $hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_set]; exact Nat.le_trans $hN (Nat.le_add_right _ _)
  · intro i hi1 hi2 hi3 _ hi5
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, _⟩ := ewIdx hi1 $h7 $h12 $h15 $h16 $h19 hi5
    have li := Nat.lt_of_lt_of_le hi1 $hN
    simp only [List.getElem?_append_left, List.getElem?_set, List.length_set, ite_true, ite_false, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hi2.symm, hi3.symm, li]
  · simp only [List.getElem?_append_left, List.getElem?_set, List.length_set, ite_true, ite_false, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, lx, nxb']
  · simp only [List.getElem?_append_left, List.getElem?_set, List.length_set, ite_true, ite_false, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, lb, nxb]
  · simp only [List.getElem?_append_left, List.getElem?_set, List.length_set, ite_true, ite_false, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, lr, nrx, nrb, nR]
  · refine DeadBut.out ?_
    repeat first
      | with_reducible refine DeadBut.append (by minirust_dead_list) ?_
      | with_reducible refine DeadBut.set_dead ⟨rfl, rfl⟩ ?_
      | with_reducible refine DeadBut.set_live (Or.inr hPx) ?_
      | with_reducible refine DeadBut.set_live (Or.inr hPb) ?_
      | with_reducible refine DeadBut.set_live (Or.inl (by simp only [List.mem_cons, true_or, or_true])) ?_
    intro i a hi hS ha
    simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hS
    casesm* _ ∧ _
    rcases hi with hi | hi
    · exfalso
      rcases ewLoc hi.1 hi.2 with h | h | h | h | h | h | h | h <;> contradiction
    · exact $hdead i a hi (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) ha))


-- The executor takes the hypotheses from the context.
set_option linter.unusedVariables false in
/-- Behind the loop: the last write moves `value` (`0 < n`; for `n = 0` it is dropped), the length is stored. -/
theorem extendWith_tail (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M)
    (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n cap : Nat) (hn : n < 9223372036854775808) (hln : len + n < 9223372036854775808) (E : List Allocation) (N : Nat) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (d : Bytes)
    (hd : sz * len + n * sz ≤ d.length) (hd2 : d.length ≤ 9223372036854775807)
    (hN : N ≤ E.length) (hkN : k + 7 < N) (hxN : kx < N) (hbN : kb < N) (hrN : r < N)
    (hxk : kx < k ∨ k + 7 < kx) (hbk : kb < k ∨ k + 7 < kb) (hrk : r < k ∨ k + 7 < r) (hxb : kx ≠ kb) (hrx : r ≠ kx) (hrb : r ≠ kb)
    (h7 : N ≤ i7) (h7' : i7 < i12) (h12 : i12 < i15) (h15 : i15 < i16) (h16 : i16 < i19) (h19 : i19 < E.length)
    (H0 : E[k]? = some ⟨#[], x0, 1, .Stack, true, ()⟩)
    (H1 : E[k + 1]? = some ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩)
    (H2 : E[k + 2]? = some ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩)
    (hV : E[k + 3]? = some ⟨pl.toArray, x3, al, .Stack, true, ()⟩)
    (H4 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (H6 : E[k + 6]? = some ⟨#[], a26, 1, .Stack, true, ()⟩)
    (H7 : E[k + 7]? = some ⟨#[.Init 1 none], a42, 1, .Stack, true, ()⟩)
    (H15 : E[i15]? = some ⟨#[], a15, 1, .Stack, true, ()⟩)
    (H16 : E[i16]? = some ⟨u64Bytes 1 ++ u64Bytes n, a16, 8, .Stack, true, ()⟩)
    (hR : E[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩)
    (hX : E[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) len ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdead : ∀ i a, N ≤ i → i ≠ i7 → i ≠ i12 → i ≠ i15 → i ≠ i16 → i ≠ i19 → E[i]? = some a → a.live = false ∧ a.kind = .Stack)
    (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 8) (hx2 : LocalAddr x2 8 8)
    (hx3 : LocalAddr x3 al sz) (ha20 : LocalAddr a20 1 0) (ha25 : LocalAddr a25 8 8) (ha26 : LocalAddr a26 1 0)
    (ha42 : LocalAddr a42 1 1) (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16) (ha15 : LocalAddr a15 1 0) (ha16 : LocalAddr a16 8 16)
    (ha19 : LocalAddr a19 8 16) (hab : LocalAddr ab al d.length) (hra : LocalAddr raddr 1 0)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 24 + dr.length))
    (m : Machine BasicMemory) (hm : EWEnd prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx (ax + dl.length + 16) kb ab d (n - 1) m) :
    Reaches o (CallPost prog gp fp vp E N k 8 kx kb r
        ⟨(dl ++ vecHdr cap (ptrBytes kb ab) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩
        ⟨(fillBytes d pl (sz * len) n).toArray, ab, al, .Heap, true, ()⟩ ⟨#[], raddr, 1, .Stack, true, ()⟩ cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨Tl, acc, c, d0, d1, d2, d3, d4, d5, d6, d7, hTl, rfl⟩ := hm
  minirust_open hb hp
  subst hl
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hoa : ∀ j, (pl.length * len + j * pl.length) % al = 0 := fun j => by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod j, hsa]; simp
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  simp only [vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hkl : k + 7 < E.length := by omega
  have hxl : kx < E.length := by omega
  have hbl : kb < E.length := by omega
  have hrl : r < E.length := by omega
  have hl7 : i7 < E.length := by omega
  have hl12 : i12 < E.length := by omega
  have hl15 : i15 < E.length := by omega
  have hl16 : i16 < E.length := by omega
  have hne0b : k ≠ kb := by omega
  have hne0x : k ≠ kx := by omega
  have hne0r : k ≠ r := by omega
  have hne1b : k + 1 ≠ kb := by omega
  have hne1x : k + 1 ≠ kx := by omega
  have hne1r : k + 1 ≠ r := by omega
  have hne2b : k + 2 ≠ kb := by omega
  have hne2x : k + 2 ≠ kx := by omega
  have hne2r : k + 2 ≠ r := by omega
  have hne3b : k + 3 ≠ kb := by omega
  have hne3x : k + 3 ≠ kx := by omega
  have hne3r : k + 3 ≠ r := by omega
  have hne4b : k + 4 ≠ kb := by omega
  have hne4x : k + 4 ≠ kx := by omega
  have hne4r : k + 4 ≠ r := by omega
  have hne5b : k + 5 ≠ kb := by omega
  have hne5x : k + 5 ≠ kx := by omega
  have hne5r : k + 5 ≠ r := by omega
  have hne6b : k + 6 ≠ kb := by omega
  have hne6x : k + 6 ≠ kx := by omega
  have hne6r : k + 6 ≠ r := by omega
  have hne7b : k + 7 ≠ kb := by omega
  have hne7x : k + 7 ≠ kx := by omega
  have hne7r : k + 7 ≠ r := by omega
  have hdj : Unit → (kx < k ∨ k + 7 < kx) ∧ (kb < k ∨ k + 7 < kb) ∧ (r < k ∨ k + 7 < r) := fun _ => ⟨hxk, hbk, hrk⟩
  clear hxk hbk hrk
  minirust_int_var nI hnI : (n : Int)
  minirust_int_var L hL : ((len + (n - 1) : Nat) : Int)
  minirust_int_var J hJ : ((n - 1 + 1 : Nat) : Int)
  have hvn := hnI (); have hvL := hL ()
  have hn0 : 0 ≤ nI := by omega
  have hn1 : nI < 9223372036854775808 := by omega
  have hL0 : 0 ≤ L := by omega
  have hL1 : L < 9223372036854775808 := by omega
  have hnz : 0 < n → 0 < nI := fun h => by omega
  have hnz' : n = 0 → nI = 0 := fun h => by omega
  clear hvn hvL
  have hns : 0 < n → (n - 1) * pl.length + pl.length = n * pl.length := fun h => by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hfl : (fillBytes d pl (pl.length * len) (n - 1)).length = d.length :=
    fillBytes_length (by rcases Nat.eq_zero_or_pos n with rfl | h <;> [simp; (have := hns h; omega)]; omega)
  have hfs : 0 < n → _ := fun h => fillBytes_succ (d := d) (pl := pl) (a := pl.length * len) (j := n - 1) (by have := hns h; omega)
  have hof1 : 0 < n → pl.length * len + (n - 1) * pl.length + pl.length ≤ d.length := fun h => by have := hns h; omega
  have hoa1 := hoa (n - 1)
  simp only [ewMem, ← (hnI ()), ← (hL ()), ← (hJ ())] at H2 H16 ⊢
  try simp only [ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at H1 H2 H16
  generalize hBd : fillBytes d pl (pl.length * len) (n - 1) = bj at *
  generalize pl.length * len + (n - 1) * pl.length = off at *
  have hel : (ab + (off : Int)) % al = 0 := by
    have h : ((off : Nat) : Int) % al = 0 := by exact_mod_cast hoa1
    rw [Int.add_emod, hab.1, h]; simp
  simp only [soloMachine, extendWithLoopFrame, ewUpd, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  rcases Nat.eq_zero_or_pos n with hn2 | hn2
  · have hbj : Unit → bj = fillBytes d pl (pl.length * len) 0 := fun _ => by rw [← hBd, hn2]
    have hle : Unit → L = (len : Int) := fun _ => by have := hL (); omega
    obtain rfl : nI = 0 := hnz' hn2
    minirust_facts
    minirust_steps_to_block 22 0
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, ?_, rfl⟩
    obtain ⟨hxk, hbk, hrk⟩ := hdj ()
    clear * - hN hkN hxN hbN hrN hxk hbk hrk hxb hrx hrb h7 h7' h12 h15 h16 h19 hR hdead hTl hbj hle
    -- the header and the buffer of the statement as the executor left them
    simp only [hle (), hbj (), Int.toNat_natCast, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_callmem hN hxN hbN hrN hxk hbk hrk h7 h7' h12 h15 h16 hdead hxb hrx hrb hR
  · have hle : Unit → L + 1 = (len : Int) + nI := fun _ => by have := hL (); have := hnI (); omega
    have hfs := hfs hn2
    have hof1 := hof1 hn2
    rw [show n - 1 + 1 = n by omega] at hfs
    have hn3 : 0 < nI := hnz hn2
    minirust_facts
    minirust_steps_to [PtrWrite.ptr_write]
    minirust_call2 (ptrWrite_summary o prog gp fp vp ns.PtrWrite pt h_PtrWrite p_PtrWrite pl.length al hpt0 hsz hsz2 hal v pl rfl off) entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, hfs] at ⊢
    minirust_steps_to_block 22 0
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨_, _, _, ?_, rfl⟩
    obtain ⟨hxk, hbk, hrk⟩ := hdj ()
    rename ∀ a ∈ _, Allocation.live a = false ∧ Allocation.kind a = .Stack => hj2
    clear * - hN hkN hxN hbN hrN hxk hbk hrk hxb hrx hrb h7 h7' h12 h15 h16 h19 hR hdead hTl hj2 hle
    -- the header and the buffer of the statement as the executor left them
    simp only [← hle (), Int.toNat_natCast, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_callmem hN hxN hbN hrN hxk hbk hrk h7 h7' h12 h15 h16 hdead hxb hrx hrb hR

-- `omega` takes the hypotheses from the context.
set_option linter.unusedVariables false in
/-- From the loop head on: the memory is `E ++ J`, `E` the memory after `reserve`, `J` the locals made since. -/
theorem extendWith_head (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M)
    (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n cap : Nat) (hn : n < 9223372036854775808) (hln : len + n < 9223372036854775808) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (d : Bytes)
    (hd : sz * len + n * sz ≤ d.length) (hd2 : d.length ≤ 9223372036854775807)
    (hkN : k + 7 < E.length) (hxN : kx < E.length) (hbN : kb < E.length) (hrN : r < E.length)
    (hxk : kx < k ∨ k + 7 < kx) (hbk : kb < k ∨ k + 7 < kb) (hrk : r < k ∨ k + 7 < r) (hxb : kx ≠ kb) (hrx : r ≠ kx) (hrb : r ≠ kb)
    (H0 : E[k]? = some ⟨#[], x0, 1, .Stack, true, ()⟩)
    (H1 : E[k + 1]? = some ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩)
    (H2 : E[k + 2]? = some ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩)
    (hV : E[k + 3]? = some ⟨pl.toArray, x3, al, .Stack, true, ()⟩)
    (H4 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (H5 : E[k + 5]? = some ⟨Array.replicate 8 .Uninit, a25, 8, .Stack, true, ()⟩)
    (H6 : E[k + 6]? = some ⟨#[], a26, 1, .Stack, true, ()⟩)
    (H7 : E[k + 7]? = some ⟨#[.Init 1 none], a42, 1, .Stack, true, ()⟩)
    (hR : E[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩)
    (hB : E[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩)
    (hX : E[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) len ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 8) (hx2 : LocalAddr x2 8 8)
    (hx3 : LocalAddr x3 al sz) (ha20 : LocalAddr a20 1 0) (ha25 : LocalAddr a25 8 8) (ha26 : LocalAddr a26 1 0)
    (ha42 : LocalAddr a42 1 1) (hab : LocalAddr ab al d.length) (hra : LocalAddr raddr 1 0)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 24 + dr.length))
    (J : List Allocation) (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (h7 : E.length ≤ i7) (h7' : i7 < i12) (h12 : i12 < i15) (h15 : i15 < i16) (h16 : i16 < i19)
    (K7 : (E ++ J)[i7]? = some ⟨(ptrBytes kb (ab + ((sz * len : Nat) : Int))).toArray, a7, 8, .Stack, true, ()⟩)
    (K12 : (E ++ J)[i12]? = some ⟨(ptrBytes kx (ax + dl.length + 16)).toArray ++ u64Bytes len, a12, 8, .Stack, true, ()⟩)
    (K15 : (E ++ J)[i15]? = some ⟨#[], a15, 1, .Stack, true, ()⟩)
    (K16 : (E ++ J)[i16]? = some ⟨u64Bytes 1 ++ u64Bytes n, a16, 8, .Stack, true, ()⟩)
    (K19 : (E ++ J)[i19]? = some ⟨u64Bytes 1 ++ u64Bytes n, a19, 8, .Stack, true, ()⟩)
    (hD : DeadExcept E.length [i7, i12, i15, i16, i19] J)
    (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16) (ha15 : LocalAddr a15 1 0) (ha16 : LocalAddr a16 8 16)
    (ha19 : LocalAddr a19 8 16) (acc : List Access) (c : Nat) :
    Reaches o (CallPost prog gp fp vp E E.length k 8 kx kb r
        ⟨(dl ++ vecHdr cap (ptrBytes kb ab) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩
        ⟨(fillBytes d pl (sz * len) n).toArray, ab, al, .Heap, true, ()⟩ ⟨#[], raddr, 1, .Stack, true, ()⟩ cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (E ++ J) acc
        (extendWithLoopFrame ns pt sz al M k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 nb ub r raddr
          :: cf :: callers) out c) := by
  have lk : ∀ (i : Nat) (a : Allocation), E[i]? = some a → (E ++ J)[i]? = some a := fun i a h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have hl19 : i19 < (E ++ J).length := (List.getElem?_eq_some_iff.mp K19).1
  have hlE : E.length ≤ (E ++ J).length := by simp
  have hax' := hax
  obtain ⟨hax0, hax1, hax2⟩ := hax'
  have hf : fillBytes d pl (sz * len) 0 = d := by simp [fillBytes]
  have H5' : E[k + 5]? = some ⟨#[.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit], a25, 8, .Stack, true, ()⟩ := H5
  have hinv : EWInv prog gp fp vp ns pt sz al M pl len n (E ++ J) k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx (ax + dl.length + 16) kb ab d 0
      (soloMachine prog gp fp vp (E ++ J) acc
        (extendWithLoopFrame ns pt sz al M k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 nb ub r raddr
          :: cf :: callers) out c) := by
    refine ⟨[], acc, c, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, Nat.zero_le _, by simp, ?_⟩
    have : ewMem pl sz al len n (E ++ J) k i7 i12 i19 a7 a12 a19 a25 kx (ax + dl.length + 16) kb ab d 0
        #[.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit] = E ++ J := by
      unfold ewMem ewUpd
      simp only [hf, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.cast_one]
      rw [List.set_of_getElem?_eq (lk _ _ hB), List.set_of_getElem?_eq K7, List.set_of_getElem?_eq K12,
        List.set_of_getElem?_eq K19, List.set_of_getElem?_eq (lk _ _ H5')]
    rw [this, List.append_nil]
  refine Reaches.of_depth (d := callers.length + 2) (by simp only [minirust_depth]) (ReachesF.bind
    (extendWith_loop o prog gp fp vp ns pt sz al M hb hp hsz hsz2 hal hpt hsa v pl hl hT hcl len n (E ++ J) k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr
      out kx (ax + dl.length + 16) kb ab d hd hd2 hln (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (lk _ _ hV) (lk _ _ H4) hx3 ha7 ha12 ha19 ha25 hab ⟨by omega, by omega, by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ hinv) fun m' hm' => ?_)
  refine ReachesF.floor (d' := Entry.depth m') (Reaches.mono (extendWith_tail o prog gp fp vp ns pt sz al M hb hp hsz hsz2 hal hpt hsa v pl hl hT hcl
    len n cap hn hln (E ++ J) E.length k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out
    kx ax kd dl dr kb ab d hd hd2 hlE hkN hxN hbN hrN hxk hbk hrk hxb hrx hrb h7 h7' h12 h15 h16 hl19 (lk _ _ H0) (lk _ _ H1)
    (lk _ _ H2) (lk _ _ hV) (lk _ _ H4) (lk _ _ H6) (lk _ _ H7) K15 K16 (lk _ _ hR) (lk _ _ hX) ?_ hx0 hx1 hx2 hx3 ha20 ha25 ha26
    ha42 ha7 ha12 ha15 ha16 ha19 hab hra hdl hax m' hm') ?_ (fun _ _ h => h)) ?_
  · intro i a hi h1 h2 h3 h4 h5 ha
    rw [List.getElem?_append_right hi] at ha
    rcases hD _ a ha with h | h
    · exact h
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rintro m ⟨A, acc, c, ⟨g1, g2, g3⟩, rfl⟩
    refine ⟨A, acc, c, ⟨g1, fun i hi h1 h2 h3 h4 => ?_, g3⟩, rfl⟩
    rw [g2 i hi h1 h2 h3 h4, List.getElem?_append_left hi]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hm'
    simp only [minirust_depth]; omega

-- The executor takes the hypotheses from the context.
set_option linter.unusedVariables false in
/-- `extend_with` behind its call of `reserve` (block 1, statement 3), over any memory `E` whose `Vec` has the capacity. -/
theorem extendWith_rest (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M)
    (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n cap : Nat) (hn : n < 9223372036854775808) (hln : len + n < 9223372036854775808) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (d : Bytes)
    (hd : sz * len + n * sz ≤ d.length) (hd2 : d.length ≤ 9223372036854775807)
    (hkN : k + 7 < E.length) (hxN : kx < E.length) (hbN : kb < E.length) (hrN : r < E.length)
    (hxk : kx < k ∨ k + 7 < kx) (hbk : kb < k ∨ k + 7 < kb) (hrk : r < k ∨ k + 7 < r) (hxb : kx ≠ kb) (hrx : r ≠ kx) (hrb : r ≠ kb)
    (H0 : E[k]? = some ⟨#[], x0, 1, .Stack, true, ()⟩)
    (H1 : E[k + 1]? = some ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩)
    (H2 : E[k + 2]? = some ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩)
    (hV : E[k + 3]? = some ⟨pl.toArray, x3, al, .Stack, true, ()⟩)
    (H4 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (H5 : E[k + 5]? = some ⟨Array.replicate 8 .Uninit, a25, 8, .Stack, true, ()⟩)
    (H6 : E[k + 6]? = some ⟨#[], a26, 1, .Stack, true, ()⟩)
    (H7 : E[k + 7]? = some ⟨#[.Init 1 none], a42, 1, .Stack, true, ()⟩)
    (hR : E[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩)
    (hB : E[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩)
    (hX : E[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) len ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 8) (hx2 : LocalAddr x2 8 8)
    (hx3 : LocalAddr x3 al sz) (ha20 : LocalAddr a20 1 0) (ha25 : LocalAddr a25 8 8) (ha26 : LocalAddr a26 1 0)
    (ha42 : LocalAddr a42 1 1) (hab : LocalAddr ab al d.length) (hra : LocalAddr raddr 1 0)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 24 + dr.length))
    (hM : (len : Int) ≤ M) (acc : List Access) (c : Nat) :
    Reaches o (CallPost prog gp fp vp E E.length k 8 kx kb r
        ⟨(dl ++ vecHdr cap (ptrBytes kb ab) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩
        ⟨(fillBytes d pl (sz * len) n).toArray, ab, al, .Heap, true, ()⟩ ⟨#[], raddr, 1, .Stack, true, ()⟩ cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp E acc
        ({ func := ExtendWith.Vec_extend_with ns sz al pt sz al M
           locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
              (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
              (⟨20⟩, ⟨a20, some (⟨k + 4⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨k + 5⟩, ())⟩),
              (⟨26⟩, ⟨a26, some (⟨k + 6⟩, ())⟩), (⟨42⟩, ⟨a42, some (⟨k + 7⟩, ())⟩)]
           stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
           next_block := ⟨1⟩, next_stmt := 3, extra := () } :: cf :: callers) out c) := by
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hoff : ((len : Nat) : Int) * (sz : Nat) = ((sz * len : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hoa : sz * len % al = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hol : sz * len ≤ d.length := by omega
  have hel : (ab + ((sz * len : Nat) : Int)) % al = 0 := by
    have h : ((sz * len : Nat) : Int) % al = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, hab.1, h]; simp
  have hpa0 : 0 < vecAddr al (some (kb, ab)) := hab.2.1
  have hpa1 : vecAddr al (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; show ab < _; omega
  have hX2 : E[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).toArray, ax, 8, kd, true, ()⟩ := hX
  have hXs : Unit → _ := fun _ => hX2
  clear hX2
  simp only [vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hkl : k + 7 < E.length := by omega
  generalize hof : sz * len = off at *
  minirust_int_var nI hnI : (n : Int)
  minirust_int_var lI hlI : (len : Int)
  have hvn := hnI (); have hvl := hlI ()
  have hn0 : 0 ≤ nI := by omega
  have hl0 : 0 ≤ lI := by omega
  have hln2 : lI + nI < 9223372036854775808 := by omega
  have hlM : lI ≤ M := by omega
  simp only [← hvn, ← hvl] at H2 hX hXs hoff
  clear hvn hvl
  simp only [ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at H1 H2 H5
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr al) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  have hX2 := hXs ()
  minirust_call2 (vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al) entering 2
  clear hX2
  simp only [soloMachine, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to_block 7 0
  obtain rfl := hnI ()
  obtain rfl := hlI ()
  subst hof
  have hcm : ((sz * len : Nat) : Int) = len * sz := by rw [Int.natCast_mul, Int.mul_comm]
  refine Reaches.call (extendWith_head o prog gp fp vp ns pt sz al M hb' hp' hsz hsz2 hal hpt hsa v pl hl hT hcl len n cap hn hln E k
    x0 x1 x2 x3 a20 a25 a26 a42 cf callers nb ub r raddr out kx ax kd dl dr kb ab d hd hd2 hkN hxN hbN hrN hxk hbk hrk hxb hrx hrb
    H0 H1 H2 hV H4 H5 H6 H7 hR hB (by simpa only [vecHdr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] using hX)
    hx0 hx1 hx2 hx3 ha20 ha25 ha26 ha42 hab hra hdl hax _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _)
    (by minirust_depth_le) (fun m h => Reaches.here (by simpa only [ptrBytes, List.append_assoc] using h))
  all_goals first
    | assumption
    | (try simp only [List.length_append, List.length_cons, List.length_nil]); omega
    | (minirust_lookup; done)
    | (minirust_lookup; rfl)
    | (rw [hcm]; minirust_lookup; done)
    | (rw [hcm]; minirust_lookup; rfl)
    | (minirust_dead_except; done)
    | minirust_call_side

/-- **`Vec::<T>::extend_with(&mut self, n, value)`** with room for `n` more elements: `n` copies of `value`
(bytes `pl`) behind the `len` elements, the length `len + n`. `hcl`: `<T as Clone>::clone` of `value` returns `value`. -/
theorem extendWith_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M) (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n : Nat) (hM : (len : Int) ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 al sz →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz al pre cap (some (kb, ab)) d →
      len + n ≤ cap →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(fillBytes d pl (sz * len) n).toArray, ab, al, .Heap, true, ()⟩).set kx
          ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, al, .Stack, true, ()⟩])
          acc ({ func := ExtendWith.Vec_extend_with ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨28⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kb ab cap d hk hslot hr h0 h1 h2 h3 hX hdl hax hrk hxb hB hnc
  subst hk
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hB.2.2.1] at hR
    simp at hR
  obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := id hB
  have hos : sz * len + n * sz ≤ sz * cap := by
    have := Nat.mul_le_mul_left sz hnc
    rwa [Nat.mul_add, Nat.mul_comm sz n] at this
  have hpa0 : 0 < vecAddr al (some (kb, ab)) := hab.2.1
  have hpa1 : vecAddr al (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; show ab < _; omega
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  have hXs : Unit → _ := fun _ => hX
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  subst hl
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  have hsz0 := hsz
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  minirust_facts
  minirust_int_var nI hnI : (n : Int)
  have hn0 : 0 ≤ nI := by have := hnI (); omega
  have hn1 : (len : Int) + nI ≤ cap := by have := hnI (); omega
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecReserve.Vec_reserve]
  have hX2 := hXs ()
  minirust_call2 (vecReserve_summary o prog gp fp vp ns.VecReserve pl.length al h_VecReserve p_VecReserve hsz hsz2 hal len nI (by omega) hn0) entering 3
  clear hX2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to_block 1 3
  obtain rfl := hnI ()
  try simp only [List.append_assoc, List.cons_append, List.nil_append] at ⊢
  rw [← List.append_assoc dl]
  have hkL : ∀ (L : List Allocation) (j : Nat), (pre ++ L)[pre.length + j]? = L[j]? := fun L j => by
    rw [List.getElem?_append_right (by omega)]; congr 1; omega
  have hkP : ∀ (L : List Allocation) (i : Nat), i < pre.length → (pre ++ L)[i]? = pre[i]? := fun L i h =>
    List.getElem?_append_left h
  have hX2 := hXs ()
  refine Reaches.mono (extendWith_rest o prog gp fp vp ns pt pl.length al M hb' hp' hsz0 hsz2 hal hpt0 hsa v pl rfl hT0 hcl len n cap
    (by omega) (by omega) (pre ++ _) pre.length x0 x1 x2 x3 _ _ _ _ cf callers nb ub r raddr out kx ax kd dl dr kb ab d
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM _ _)
    (fun m h => CallPost.callExit h ?_ ?_ hkxl hkbl hrl hxb hrk.symm hrb) (fun _ _ h => h)
  all_goals first
    | assumption
    | omega
    | (simp only [List.length_append, List.length_cons]; omega)
    | exact (hkL _ 0).trans rfl
    | exact (hkL _ 1).trans rfl
    | exact (hkL _ 2).trans rfl
    | exact (hkL _ 3).trans rfl
    | exact (hkL _ 4).trans rfl
    | exact (hkL _ 5).trans rfl
    | exact (hkL _ 6).trans rfl
    | exact (hkL _ 7).trans rfl
    | exact (hkP _ _ hrl).trans hR
    | exact (hkP _ _ hkbl).trans hK
    | exact (hkP _ _ hkxl).trans hX2
    | exact dead_from (p := [_, _, _, _, _, _, _, _]) (by minirust_dead_list)
    | minirust_call_side

/-- **`Vec::<T>::extend_with(&mut self, n, value)`** of an empty `Vec` that is a whole allocation (a local) with an
uninitialised buffer for `n` elements (`with_capacity(n)`): `extendWith_summary`, the buffer `n` copies of `value`. -/
theorem extendWith_fresh_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M) (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl) (n : Nat) (hM : 0 ≤ M) (hn0 : 0 < n) (hn : (sz : Int) * n ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (kb : Nat) (ab : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 al sz →
      pre[kx]? = some ⟨(vecHdr n (ptrBytes kb ab) 0).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 24 →
      kx ≠ r →
      kx ≠ kb →
      pre[kb]? = some ⟨Array.replicate ((sz : Int) * n).toNat .Uninit, ab, al, .Heap, true, ()⟩ →
      LocalAddr ab al (sz * n) →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨((List.replicate n pl).flatten).toArray, ab, al, .Heap, true, ()⟩).set kx
          ⟨(vecHdr n (ptrBytes kb ab) n).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x3, al, .Stack, true, ()⟩])
          acc ({ func := ExtendWith.Vec_extend_with ns sz al pt sz al M
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨28⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd kb ab hk hslot hr h0 h1 h2 h3 hX hax hrk hxb hK hab
  have hnt : ((sz : Int) * n).toNat = sz * n := by rw [← Int.natCast_mul]; exact Int.toNat_natCast _
  have hn' : sz * n ≤ 9223372036854775807 := by exact_mod_cast hn
  have hfl : fillBytes (List.replicate (sz * n) .Uninit) pl 0 n = (List.replicate n pl).flatten := by
    have : (sz * n) = n * pl.length := by rw [hl, Nat.mul_comm]
    simp [fillBytes, this]
  have hB : VecBuf sz al pre n (some (kb, ab)) (List.replicate (sz * n) .Uninit) :=
    ⟨hn0, hn', by rw [hK, hnt]; simp, by simpa using hab, by simp⟩
  have h := extendWith_summary o prog gp fp vp ns pt sz al M hb hp hsz hsz2 hal hpt hsa v pl hl hT hcl 0 n hM
    pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd [] [] kb ab n (List.replicate (sz * n) .Uninit)
    hk hslot hr h0 h1 h2 h3 (by simpa [vecPtr] using hX) (by simp) (by simpa [BoxAddr, LocalAddr] using hax) hrk hxb hB (by omega)
  simpa [vecPtr, hfl] using h

end MiniRust.Library
