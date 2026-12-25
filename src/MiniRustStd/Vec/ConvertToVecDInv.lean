import MiniRustStd.Bundles.VecOps
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.RefClone
import MiniRustTools.Types.Append
import MiniRustTools.Types.DecodeFields

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory: the function and its loop invariant

The bundle, and the machine at the loop head after `j` elements (`CloneInv`), over an opaque memory. The proof of the function is in
`Vec/ConvertToVecDStart.lean`, `Vec/ConvertToVecDEnter.lean`, `Vec/ConvertToVecDStep.lean`, `Vec/ConvertToVecDFinish.lean` and `Vec/ConvertToVecD.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- `to_vec`'s frame behind its call of `with_capacity_in` (block 2, statement 3). -/
def cloneFrame1 (ns : ConvertToVecD.Names) (pt : Ty) (sz k i3 : Nat) (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := ConvertToVecD.Node_to_vec ns pt sz sz 8 8
    locals := [(⟨0⟩, ⟨a0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨a1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨k + 2⟩, ())⟩),
      (⟨21⟩, ⟨a21, some (⟨k + 3⟩, ())⟩), (⟨26⟩, ⟨a26, some (⟨k + 4⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨k + 5⟩, ())⟩),
      (⟨34⟩, ⟨a34, some (⟨k + 6⟩, ())⟩), (⟨35⟩, ⟨a35, some (⟨k + 7⟩, ())⟩), (⟨36⟩, ⟨a36, some (⟨k + 8⟩, ())⟩),
      (⟨46⟩, ⟨a46, some (⟨k + 9⟩, ())⟩), (⟨47⟩, ⟨a47, some (⟨k + 10⟩, ())⟩), (⟨48⟩, ⟨a48, some (⟨k + 11⟩, ())⟩),
      (⟨3⟩, ⟨a3, some (⟨i3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩, next_stmt := 3, extra := () }

/-- `to_vec`'s frame at its loop head (block 9, statement 0). -/
def cloneFrame (ns : ConvertToVecD.Names) (pt : Ty) (sz k i3 i7 i10 i12 i13 i20 : Nat) (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 a7 a10 a12 a13 a20 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := ConvertToVecD.Node_to_vec ns pt sz sz 8 8
    locals := [(⟨0⟩, ⟨a0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨a1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨k + 2⟩, ())⟩),
      (⟨21⟩, ⟨a21, some (⟨k + 3⟩, ())⟩), (⟨26⟩, ⟨a26, some (⟨k + 4⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨k + 5⟩, ())⟩),
      (⟨34⟩, ⟨a34, some (⟨k + 6⟩, ())⟩), (⟨35⟩, ⟨a35, some (⟨k + 7⟩, ())⟩), (⟨36⟩, ⟨a36, some (⟨k + 8⟩, ())⟩),
      (⟨46⟩, ⟨a46, some (⟨k + 9⟩, ())⟩), (⟨47⟩, ⟨a47, some (⟨k + 10⟩, ())⟩), (⟨48⟩, ⟨a48, some (⟨k + 11⟩, ())⟩),
      (⟨3⟩, ⟨a3, some (⟨i3⟩, ())⟩),
      (⟨7⟩, ⟨a7, some (⟨i7⟩, ())⟩), (⟨10⟩, ⟨a10, some (⟨i10⟩, ())⟩), (⟨12⟩, ⟨a12, some (⟨i12⟩, ())⟩), (⟨13⟩, ⟨a13, some (⟨i13⟩, ())⟩), (⟨20⟩, ⟨a20, some (⟨i20⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨9⟩, next_stmt := 0, extra := () }

/-- The addresses of the locals of the first frame and of the new buffer. -/
structure CloneAddrs (cb : Nat) (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab : Int) : Prop where
  ha0 : LocalAddr a0 8 24
  ha1 : LocalAddr a1 8 16
  ha2 : LocalAddr a2 1 0
  ha3 : LocalAddr a3 8 24
  ha21 : LocalAddr a21 1 0
  ha26 : LocalAddr a26 8 8
  ha27 : LocalAddr a27 1 0
  ha34 : LocalAddr a34 8 16
  ha35 : LocalAddr a35 8 8
  ha36 : LocalAddr a36 1 1
  ha46 : LocalAddr a46 8 8
  ha47 : LocalAddr a47 1 1
  ha48 : LocalAddr a48 1 1
  hab : LocalAddr ab 8 cb

/-- The memory of `to_vec` that the loop does not change: the caller's allocations, the arguments, the new `Vec` (length 0) and
its buffer `d`. `sp`: the address of the slice `s` in the allocation `ks`. -/
structure CloneMem (pre A : List Allocation) (n cb k ks i3 kb : Nat) (sp : Int) (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab : Int) (d : Bytes) : Prop where
  hpre : ∀ i < k, A[i]? = pre[i]?
  h0 : RetSlot A k a0 24 8
  h1 : A[k + 1]? = some ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, a1, 8, .Stack, true, ()⟩
  h2 : A[k + 2]? = some ⟨#[], a2, 1, .Stack, true, ()⟩
  h21 : A[k + 3]? = some ⟨#[], a21, 1, .Stack, true, ()⟩
  h26 : RetSlot A (k + 4) a26 8 8
  h27 : A[k + 5]? = some ⟨#[], a27, 1, .Stack, true, ()⟩
  h34 : RetSlot A (k + 6) a34 16 8
  h35 : RetSlot A (k + 7) a35 8 8
  h36 : RetSlot A (k + 8) a36 1 1
  h48 : A[k + 11]? = some ⟨#[.Init 0 none], a48, 1, .Stack, true, ()⟩
  h3 : A[i3]? = some ⟨(vecHdr n (ptrBytes kb ab) 0).toArray, a3, 8, .Stack, true, ()⟩
  hd : A[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩
  hdl : d.length = cb
  hi3 : k + 11 < i3
  hkb : i3 < kb
  hkbl : kb < A.length

/-- `to_vec`'s slots in use behind `with_capacity_in`. -/
def cloneSlots (k i3 : Nat) : List Nat :=
  [k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7, k + 8, k + 9, k + 10, k + 11, i3]

/-- The machine behind `with_capacity_in`. -/
def CloneStart (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ConvertToVecD.Names) (pt : Ty) (sz n cb ks : Nat) (sp : Int)
    (pre : List Allocation) (k : Nat) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 : Int) (m : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (acc : List Access) (c : Nat) (a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 : Int) (i3 kb : Nat) (ab : Int) (d : Bytes),
    m = soloMachine prog gp fp vp A acc (cloneFrame1 ns pt sz k i3 a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 nb ub r raddr :: cf :: callers) out c ∧
    CloneAddrs cb a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab ∧
    CloneMem pre A n cb k ks i3 kb sp a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab d ∧
    RetSlot A (k + 9) a46 8 8 ∧
    A[k + 10]? = some ⟨#[.Init 0 none], a47, 1, .Stack, true, ()⟩ ∧
    NewBut k (cloneSlots k i3) [kb] A

/-- The addresses of the locals that the loop adds. -/
structure CloneAddrs2 (a7 a10 a12 a13 a20 : Int) : Prop where
  ha7 : LocalAddr a7 8 16
  ha10 : LocalAddr a10 8 16
  ha12 : LocalAddr a12 1 0
  ha13 : LocalAddr a13 8 32
  ha20 : LocalAddr a20 8 32

/-- The memory at the loop head after `j` elements: `ids` is what their clones own. -/
structure CloneLoop {α : Type} (rp : Rep α) (xs : List α) (A : List Allocation) (sz n k ks i3 kb i7 i10 i12 i13 i20 : Nat) (sp : Int)
    (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 : Int) (d : Bytes) (j t : Nat) (u : Int) (ids : List Nat) : Prop where
  h46 : A[k + 9]? = some ⟨(ptrBytes i3 a3).toArray, a46, 8, .Stack, true, ()⟩
  h47 : A[k + 10]? = some ⟨#[.Init 1 none], a47, 1, .Stack, true, ()⟩
  h7 : A[i7]? = some ⟨(ptrBytes i3 a3 ++ (u64Bytes u).toList).toArray, a7, 8, .Stack, true, ()⟩
  hu0 : 0 ≤ u
  hu1 : u < TWO_POW_63
  h10 : A[i10]? = some ⟨(ptrBytes kb ab ++ (u64Bytes n).toList).toArray, a10, 8, .Stack, true, ()⟩
  h12 : A[i12]? = some ⟨#[], a12, 1, .Stack, true, ()⟩
  h13 : ∃ w, w.size = 32 ∧ A[i13]? = some ⟨w, a13, 8, .Stack, true, ()⟩
  h20 : A[i20]? = some ⟨(ptrBytes ks (sp + (sz * j : Nat)) ++ ptrBytes ks (sp + (sz * n : Nat)) ++ (u64Bytes j).toList ++
    (u64Bytes t).toList).toArray, a20, 8, .Stack, true, ()⟩
  ht : j + t = n
  hs : Rep.seq sz rp A (xs.take j) ids (d.take (sz * j))
  hids : ∀ i ∈ ids, i20 < i ∧ i < A.length
  hnd : ids.Nodup
  h7i : kb < i7
  h10i : i7 < i10
  h12i : i10 < i12
  h13i : i12 < i13
  h20i : i13 < i20
  h20l : i20 < A.length
  hnew : NewBut k (cloneSlots k i3 ++ [i7, i10, i12, i13, i20]) (kb :: ids) A

/-- The machine at the loop head after `j` elements. -/
def CloneInv {α : Type} (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ConvertToVecD.Names) (pt : Ty) (sz n ks : Nat) (sp : Int)
    (rp : Rep α) (xs : List α) (pre : List Allocation) (k : Nat) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (i3 kb i7 i10 i12 i13 i20 : Nat) (a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 : Int)
    (j : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (acc : List Access) (c : Nat) (d : Bytes) (t : Nat) (u : Int) (ids : List Nat),
    m = soloMachine prog gp fp vp A acc (cloneFrame ns pt sz k i3 i7 i10 i12 i13 i20 a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 a7 a10 a12 a13 a20 nb ub r raddr :: cf :: callers) out c ∧
    CloneMem pre A n (sz * n) k ks i3 kb sp a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab d ∧
    CloneLoop rp xs A sz n k ks i3 kb i7 i10 i12 i13 i20 sp a0 a1 a2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 d j t u ids

/-- The exit of a function whose memory `A` keeps the caller's allocations but for the return place. -/
theorem CallExitH.of_memory {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre A : List Allocation} {k r : Nat} {raddr : Int} {al : Nat}
    {bytes : Array (AbstractByte BasicProvenance)} {ids : List Nat} {post : List Allocation → Prop}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {acc : List Access} {ch : Nat}
    (hk : pre.length = k) (hl : k ≤ A.length) (h : ∀ i < k, i ≠ r → A[i]? = pre[i]?)
    (hr : A[r]? = some ⟨bytes, raddr, al, .Stack, true, ()⟩) (hrk : r < k) (hn : NewBut k [] ids A) (hp : post A) :
    CallExitH prog gp fp vp pre r raddr al bytes ids post cf callers nb out
      (soloMachine prog gp fp vp A acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out ch) := by
  have e : A = pre.set r ⟨bytes, raddr, al, .Stack, true, ()⟩ ++ A.drop k := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · rw [List.getElem?_append_left (by simpa [hk] using hi)]
      by_cases hir : r = i
      · subst hir; rw [List.getElem?_set_self (by omega), hr]
      · rw [List.getElem?_set_ne hir, h i hi (Ne.symm hir)]
    · rw [List.getElem?_append_right (by simp [hk]; omega), List.getElem?_drop]
      congr 1; simp [hk]; omega
  refine ⟨A.drop k, acc, ch, ?_, ?_, ?_⟩
  rotate_left
  · rw [← e]; exact hp
  · rw [← e]
  rw [e] at hn
  exact NewBut.callJunk (p := pre.set r ⟨bytes, raddr, al, .Stack, true, ()⟩) (by simp) (by rw [hk]; exact hn)

/-- One more element of size `sz` written behind the first `j`. -/
theorem take_write_succ {d res : Bytes} {sz j : Nat} (hr : res.length = sz) (h : sz * j + sz ≤ d.length) :
    (d.take (sz * j) ++ (res ++ d.drop (sz * j + sz))).take (sz * (j + 1)) = d.take (sz * j) ++ res := by
  rw [← List.append_assoc, List.take_append_of_le_length (by simp [hr, Nat.mul_succ]; omega), List.take_of_length_le]
  simp [hr, Nat.mul_succ]

namespace Rules.ConvertToVecD

set_option hygiene false in
/-- For `open scoped MiniRust.Library.Rules.ConvertToVecD`: what the parts of `convert_to_vec` pass to each other through the caller's memory. -/
scoped macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | exact TypedBytes.at (by assumption) _
      | (refine SliceRef.append _ ?_
         refine SliceRef.frame (by assumption) ?_
         intro _ _ h
         cases h
         simp (disch := omega) only [List.getElem?_set_ne]
         done)
      | (refine hrA _ ?_
         intro i hi
         minirust_lookup
         done)
      | exact fun h => absurd (hidk _ h) (by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega)
      | (unfold RetSlot; minirust_lookup; (try rfl); done))

end Rules.ConvertToVecD

end MiniRust.Library
