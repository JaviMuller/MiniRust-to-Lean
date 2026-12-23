import MiniRustLean.Library.CopyShim
import MiniRustLean.Proof.VecLayout

/-!
# `ptr::copy` (`memmove`), for every element type

`count` elements move within one allocation, the two ranges may overlap: `ptr::copy` calls `minimize`'s shim (patch 12), a
byte loop upwards or downwards. `moveBytes d a b L`: the `L` bytes at `a` are copied to `b`. `Vec::insert`, `Vec::remove`
and `ptr::swap` move their elements with it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `ptr::copy::<T>`'s shim (`minimize`, patch 12): a byte loop, upwards or downwards.
minirust_generic_library CopyOverlap from "rust/vec3.json" fn 307 also 330, 341


-- `ptr::copy::<T>(src, dst, count)`.
minirust_generic_library PtrCopy from "rust/vec3.json" fn 214 also 244, 264 uses CopyOverlap


/-- `d` after `memmove` of its `L` bytes at `a` to `b`. -/
def moveBytes (d : Bytes) (a b L : Nat) : Bytes := d.take b ++ ((d.drop a).take L ++ d.drop (b + L))

theorem moveBytes_length {d : Bytes} {a b L : Nat} (ha : a + L ≤ d.length) (hb : b + L ≤ d.length) :
    (moveBytes d a b L).length = d.length := by
  simp [moveBytes]; omega

theorem moveBytes_zero (d : Bytes) (a b : Nat) : moveBytes d a b 0 = d := by simp [moveBytes]

theorem moveBytes_get {d : Bytes} {a b L i : Nat} (ha : a + L ≤ d.length) (hb : b + L ≤ d.length) :
    (moveBytes d a b L)[i]? = if b ≤ i ∧ i < b + L then d[i - b + a]? else d[i]? := by
  unfold moveBytes
  by_cases h1 : i < b
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1, if_neg (by omega)]
  · rw [List.getElem?_append_right (by simp; omega)]
    have e : (d.take b).length = b := by simp; omega
    rw [e]
    by_cases h2 : i < b + L
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        if_pos ⟨by omega, h2⟩]
      congr 1; omega
    · have e2 : ((d.drop a).take L).length = L := by simp; omega
      rw [List.getElem?_append_right (by omega), e2, List.getElem?_drop, if_neg (by omega)]
      congr 1; omega

/-- One byte more, upwards (`b ≤ a`): the byte at `a + j` has not been overwritten. -/
theorem moveBytes_up {d : Bytes} {a b j : Nat} (hab : b ≤ a) (ha : a + j < d.length) :
    (moveBytes d a b j).set (b + j) ((moveBytes d a b j)[a + j]'(by
      rw [moveBytes_length (by omega) (by omega)]; exact ha)) = moveBytes d a b (j + 1) := by
  apply List.ext_getElem?
  intro i
  have e : (moveBytes d a b j)[a + j]'(by rw [moveBytes_length (by omega) (by omega)]; exact ha) = d[a + j] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, moveBytes_get (by omega) (by omega)]
    split
    · omega
    · rfl
  rw [e, List.getElem?_set, moveBytes_length (by omega) (by omega), moveBytes_get (by omega) (by omega),
    moveBytes_get (by omega) (by omega)]
  by_cases h : b + j = i
  · subst h
    rw [if_pos rfl, if_pos (by omega), if_pos (by omega), show b + j - b + a = a + j by omega, List.getElem?_eq_getElem ha]
  · rw [if_neg h]
    by_cases h2 : b ≤ i ∧ i < b + j
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- One byte more, downwards (`a ≤ b`). -/
theorem moveBytes_down {d : Bytes} {a b j L : Nat} (hab : a ≤ b) (hj : j + 1 ≤ L) (hb : b + L ≤ d.length) :
    (moveBytes d (a + (j + 1)) (b + (j + 1)) (L - (j + 1))).set (b + j)
      ((moveBytes d (a + (j + 1)) (b + (j + 1)) (L - (j + 1)))[a + j]'(by
        rw [moveBytes_length (by omega) (by omega)]; omega)) = moveBytes d (a + j) (b + j) (L - j) := by
  apply List.ext_getElem?
  intro i
  have ha : a + j < d.length := by omega
  have e : (moveBytes d (a + (j + 1)) (b + (j + 1)) (L - (j + 1)))[a + j]'(by
      rw [moveBytes_length (by omega) (by omega)]; omega) = d[a + j] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, moveBytes_get (by omega) (by omega)]
    split
    · omega
    · rfl
  rw [e, List.getElem?_set, moveBytes_length (by omega) (by omega), moveBytes_get (by omega) (by omega),
    moveBytes_get (by omega) (by omega)]
  by_cases h : b + j = i
  · subst h
    rw [if_pos rfl, if_pos (by omega), if_pos (by omega), show b + j - (b + j) + (a + j) = a + j by omega,
      List.getElem?_eq_getElem ha]
  · rw [if_neg h]
    by_cases h2 : b + (j + 1) ≤ i ∧ i < b + (j + 1) + (L - (j + 1))
    · rw [if_pos h2, if_pos (by omega)]
      congr 1; omega
    · rw [if_neg h2, if_neg (by omega)]


/-- The frame of `ptr::copy`'s shim at the head of one of its loops (block `bl`: 8 upwards, 13 downwards), locals 4
(the byte count) and 5 (the counter) at `a4`, `a5`. -/
def copyOverlapFrame (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (k : Nat) (x0 x1 x2 x3 a4 a5 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (bl : Nat) : StackFrame BasicMemory :=
  { func := CopyOverlap.shim_Copy_i64_ ns M sz al
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 5⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨bl⟩
    next_stmt := 0
    extra := () }

/-- The state at the head of loop `bl`, the counter at `j`: allocation `kd` holds `dj`. -/
def CopyOverlapAt (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : CopyOverlap.Names) (M : Int) (sz al : Nat)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (cnt : Int)
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (a b L : Nat)
    (bl : Nat) (dj : Bytes) (j : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (acc : List Access) (c : Nat),
    m = soloMachine prog gp fp vp
      ((pre.set kd ⟨dj.toArray, ad, ald, kkd, true, ()⟩) ++
        [⟨#[], x0, 1, .Stack, true, ()⟩,
         ⟨(ptrBytes kd (ad + a)).toArray, x1, 8, .Stack, true, ()⟩,
         ⟨(ptrBytes kd (ad + b)).toArray, x2, 8, .Stack, true, ()⟩,
         ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩,
         ⟨u64Bytes L, a4, 8, .Stack, true, ()⟩,
         ⟨u64Bytes j, a5, 8, .Stack, true, ()⟩])
      acc (copyOverlapFrame ns M sz al pre.length x0 x1 x2 x3 a4 a5 nb ub r raddr bl :: cf :: callers) out c


set_option linter.unusedVariables false in
/-- One iteration of the upward loop. -/
theorem copyOverlap_up_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (hb : CopyOverlap.Body prog ns M sz al) (hp : CopyOverlap.Ptrs fp ns)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (cnt : Int)
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (a b L : Nat)
    (hL : L < 9223372036854775808) (dj : Bytes) (ha : a + L ≤ dj.length) (hb1 : b + L ≤ dj.length)
    (had : LocalAddr ad 1 dj.length) (hkd : kd < pre.length)
    (j : Nat) (hj : j < L) (m : Machine BasicMemory)
    (hm : CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 8 dj j m) :
    Reaches o (CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 8 (dj.set (b + j) (dj[a + j]'(by omega))) (j + 1))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, rfl⟩ := hm
  minirust_open hb hp
  minirust_facts
  simp only [copyOverlapFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to_block 8 0
  refine Reaches.here (M := BasicMemory) ?_
  have hv : ∀ h, (List.take 1 (List.take 1 (List.drop (a + j) dj)))[0]'h = dj[a + j]'(by omega) := by
    intro h; simp
  iterate 2 apply Exists.intro
  simp only [hv]
  rfl

set_option linter.unusedVariables false in
/-- One iteration of the downward loop. -/
theorem copyOverlap_down_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (hb : CopyOverlap.Body prog ns M sz al) (hp : CopyOverlap.Ptrs fp ns)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (cnt : Int)
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (a b L : Nat)
    (hL : L < 9223372036854775808) (dj : Bytes) (ha : a + L ≤ dj.length) (hb1 : b + L ≤ dj.length)
    (had : LocalAddr ad 1 dj.length) (hkd : kd < pre.length)
    (j : Nat) (hj : j < L) (m : Machine BasicMemory)
    (hm : CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 13 dj (j + 1) m) :
    Reaches o (CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 13 (dj.set (b + j) (dj[a + j]'(by omega))) j)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, rfl⟩ := hm
  minirust_open hb hp
  minirust_facts
  simp only [copyOverlapFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to_block 13 0
  refine Reaches.here (M := BasicMemory) ?_
  have hv : ∀ h, (List.take 1 (List.take 1 (List.drop (a + j) dj)))[0]'h = dj[a + j]'(by omega) := by
    intro h; simp
  iterate 2 apply Exists.intro
  simp only [hv]
  rfl

set_option linter.unusedVariables false in
/-- The end of the upward loop: the shim returns. -/
theorem copyOverlap_up_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (hb : CopyOverlap.Body prog ns M sz al) (hp : CopyOverlap.Ptrs fp ns)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (cnt : Int)
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (a b L : Nat)
    (hL : L < 9223372036854775808) (dj : Bytes) (ha : a + L ≤ dj.length) (hb1 : b + L ≤ dj.length)
    (had : LocalAddr ad 1 dj.length) (hkd : kd < pre.length)
    (hslot : RetSlot pre r raddr 0 1) (hrk : r ≠ kd) (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0)
    (m : Machine BasicMemory)
    (hm : CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 8 dj L m) :
    Reaches o (CallExit prog gp fp vp (pre.set kd ⟨dj.toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, rfl⟩ := hm
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [copyOverlapFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24 then minirust_exit

set_option linter.unusedVariables false in
/-- The end of the downward loop: the shim returns. -/
theorem copyOverlap_down_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (hb : CopyOverlap.Body prog ns M sz al) (hp : CopyOverlap.Ptrs fp ns)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (cnt : Int)
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (a b L : Nat)
    (hL : L < 9223372036854775808) (dj : Bytes) (ha : a + L ≤ dj.length) (hb1 : b + L ≤ dj.length)
    (had : LocalAddr ad 1 dj.length) (hkd : kd < pre.length)
    (hslot : RetSlot pre r raddr 0 1) (hrk : r ≠ kd) (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0)
    (m : Machine BasicMemory)
    (hm : CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 13 dj 0 m) :
    Reaches o (CallExit prog gp fp vp (pre.set kd ⟨dj.toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, rfl⟩ := hm
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [copyOverlapFrame, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 24 then minirust_exit

set_option linter.unusedVariables false in
/-- The upward loop, for a destination at or below the source. -/
theorem copyOverlap_up (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (hb : CopyOverlap.Body prog ns M sz al) (hp : CopyOverlap.Ptrs fp ns)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (cnt : Int)
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (a b L : Nat) (d : Bytes) (ha : a + L ≤ d.length) (hb1 : b + L ≤ d.length)
    (hL : L < 9223372036854775808) (had : LocalAddr ad 1 d.length) (hkd : kd < pre.length)
    (hslot : RetSlot pre r raddr 0 1) (hrk : r ≠ kd) (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hab : b ≤ a) (m : Machine BasicMemory) (hm : CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 8 d 0 m) :
    ReachesF o (callers.length + 2)
      (CallExit prog gp fp vp (pre.set kd ⟨(moveBytes d a b L).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  have hlen : ∀ j, j ≤ L → (moveBytes d a b j).length = d.length := fun j h => moveBytes_length (by omega) (by omega)
  refine Reaches.cycleEx (fun j m => j ≤ L ∧ CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 8 (moveBytes d a b j) j m)
    (fun j => L - j) ?_ ?_ 0 _ ⟨Nat.zero_le _, by rw [moveBytes_zero]; exact hm⟩
  · rintro j m ⟨hj, hm⟩
    have hl := hlen j hj
    by_cases h : j < L
    · refine (copyOverlap_up_step o prog gp fp vp ns M sz al hb hp pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L hL (moveBytes d a b j) (by omega) (by omega)
        (by rw [hl]; exact had) hkd j h m hm).mono (fun m' h' => .inl ⟨j + 1, ⟨by omega, ?_⟩, by omega⟩) (fun _ _ h => h)
      rw [moveBytes_up hab (by omega)] at h'
      exact h'
    · obtain rfl : j = L := by omega
      exact (copyOverlap_up_exit o prog gp fp vp ns M sz al hb hp pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b j hL (moveBytes d a b j) (by omega) (by omega)
        (by rw [hl]; exact had) hkd hslot hrk hr hx0 m hm).mono (fun _ h => .inr h) (fun _ _ h => h)
  · rintro _ _ ⟨_, _, _, rfl⟩
    simp only [minirust_depth]
    omega

set_option linter.unusedVariables false in
/-- The downward loop, for a destination at or above the source. -/
theorem copyOverlap_down (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (hb : CopyOverlap.Body prog ns M sz al) (hp : CopyOverlap.Ptrs fp ns)
    (pre : List Allocation) (x0 x1 x2 x3 a4 a5 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (cnt : Int)
    (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (a b L : Nat) (d : Bytes) (ha : a + L ≤ d.length) (hb1 : b + L ≤ d.length)
    (hL : L < 9223372036854775808) (had : LocalAddr ad 1 d.length) (hkd : kd < pre.length)
    (hslot : RetSlot pre r raddr 0 1) (hrk : r ≠ kd) (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hab : a ≤ b) (m : Machine BasicMemory) (hm : CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 13 d L m) :
    ReachesF o (callers.length + 2)
      (CallExit prog gp fp vp (pre.set kd ⟨(moveBytes d a b L).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  have hlen : ∀ j, j ≤ L → (moveBytes d (a + j) (b + j) (L - j)).length = d.length :=
    fun j h => moveBytes_length (by omega) (by omega)
  refine Reaches.cycleEx (fun j m => j ≤ L ∧ CopyOverlapAt prog gp fp vp ns M sz al pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L 13 (moveBytes d (a + j) (b + j) (L - j)) j m)
    (fun j => j) ?_ ?_ L _ ⟨Nat.le_refl _, by rw [Nat.sub_self, moveBytes_zero]; exact hm⟩
  · rintro j m ⟨hj, hm⟩
    have hl := hlen j hj
    rcases j with _ | j
    · have hl : (moveBytes d a b L).length = d.length := hl
      exact (copyOverlap_down_exit o prog gp fp vp ns M sz al hb hp pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L hL (moveBytes d a b L) (by omega) (by omega)
        (by rw [show (moveBytes d a b L).length = d.length from hl]; exact had) hkd hslot hrk hr hx0 m hm).mono
        (fun _ h => .inr h) (fun _ _ h => h)
    · refine (copyOverlap_down_step o prog gp fp vp ns M sz al hb hp pre x0 x1 x2 x3 a4 a5 cf callers nb ub r raddr out cnt kd ad ald kkd a b L hL (moveBytes d (a + (j + 1)) (b + (j + 1)) (L - (j + 1)))
        (by omega) (by omega) (by rw [hl]; exact had) hkd j (by omega) m hm).mono
        (fun m' h' => .inl ⟨j, ⟨by omega, ?_⟩, by omega⟩) (fun _ _ h => h)
      rw [moveBytes_down hab (by omega) (by omega)] at h'
      exact h'
  · rintro _ _ ⟨_, _, _, rfl⟩
    simp only [minirust_depth]
    omega

/-- **`ptr::copy::<T>`'s shim(src, dst, cnt)** within one allocation: the `L = sz * cnt` bytes at offset `a` are moved to
offset `b`; the ranges may overlap. -/
theorem copyOverlap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyOverlap.Names) (M : Int) (sz al : Nat) (hb : CopyOverlap.Body prog ns M sz al) (hp : CopyOverlap.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (cnt : Int) (hc : 0 ≤ cnt) (hc' : cnt ≤ M) (L : Nat) (hL : (L : Int) = sz * cnt)
    (hL2 : L < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (a b : Nat),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      LocalAddr ad 1 d.length →
      a + L ≤ d.length →
      b + L ≤ d.length →
      (ad + a) % al = 0 →
      (ad + b) % al = 0 →
      r ≠ kd →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(moveBytes d a b L).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + a)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + b)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc ({ func := CopyOverlap.shim_Copy_i64_ ns M sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨0⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kd ad ald kkd d a b hk hslot hr h0 h1 h2 h3 hK had ha hb1 hma hmb hrk
  subst hk
  have hb' := hb; have hp' := hp
  minirust_open hb hp
  have hcomm : cnt * (sz : Int) = L := by rw [hL]; exact Int.mul_comm _ _
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    omega
  have hal0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have hkd : kd < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  obtain ⟨had0, had1, had2⟩ := id had
  -- the alignment checks divide the addresses by `al` (`Int.tdiv`, `Int.tmod`)
  have hq1 := Int.tdiv_nonneg (a := ad + (a : Int)) (b := (al : Int)) (by omega) (by omega)
  have hq2 := Int.tdiv_le_self (a := ad + (a : Int)) (al : Int) (by omega)
  have hq3 := Int.tdiv_nonneg (a := ad + (b : Int)) (b := (al : Int)) (by omega) (by omega)
  have hq4 := Int.tdiv_le_self (a := ad + (b : Int)) (al : Int) (by omega)
  have hm1 : (ad + (a : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact hma
  have hm2 : (ad + (b : Int)).tmod al = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact hmb
  clear hL
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  by_cases hab : b < a
  · minirust_steps_to_block 8 0
    all_goals
      apply copyOverlap_up o prog gp fp vp ns M sz al hb' hp' pre x0 x1 x2 x3 _ _ cf callers nb ub r raddr out cnt kd ad ald
        kkd a b L d ha hb1 hL2 had hkd hslot hrk hr h0 (by omega)
      iterate 2 apply Exists.intro
      rw [List.set_of_getElem?_eq hK]
      first | rfl | (simp only [hcomm]; rfl) | (obtain rfl : L = 0 := by omega
                                                rfl)
  · minirust_steps_to_block 13 0
    all_goals
      apply copyOverlap_down o prog gp fp vp ns M sz al hb' hp' pre x0 x1 x2 x3 _ _ cf callers nb ub r raddr out cnt kd ad ald
        kkd a b L d ha hb1 hL2 had hkd hslot hrk hr h0 (by omega)
      iterate 2 apply Exists.intro
      rw [List.set_of_getElem?_eq hK]
      first | rfl | (simp only [hcomm]; rfl) | (obtain rfl : L = 0 := by omega
                                                rfl)

/-- **`ptr::copy::<T>(src, dst, cnt)`** within one allocation: the `L = sz * cnt` bytes at offset `a` are moved to offset
`b`; the ranges may overlap. -/
theorem ptrCopy_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PtrCopy.Names) (M : Int) (sz al : Nat) (hb : PtrCopy.Body prog ns al M sz) (hp : PtrCopy.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (cnt : Int) (hc : 0 ≤ cnt) (hc' : cnt ≤ M) (L : Nat) (hL : (L : Int) = sz * cnt)
    (hL2 : L < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (a b : Nat),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      LocalAddr ad 1 d.length →
      a + L ≤ d.length →
      b + L ≤ d.length →
      (ad + a) % al = 0 →
      (ad + b) % al = 0 →
      r ≠ kd →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(moveBytes d a b L).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + a)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + b)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc ({ func := PtrCopy.ptr_copy ns al M sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨11⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kd ad ald kkd d a b hk hslot hr h0 h1 h2 h3 hK had ha hb1 hma hmb hrk
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    have h2 : (sz : Int) * cnt = cnt * sz := Int.mul_comm _ _
    omega
  obtain ⟨had0, had1, had2⟩ := id had
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyOverlap.shim_Copy_i64_]
  minirust_call2 (copyOverlap_summary o prog gp fp vp ns.CopyOverlap M sz al h_CopyOverlap p_CopyOverlap hsz hal cnt hc hc' L hL hL2) entering 4
  simp only [soloMachine] at ⊢
  minirust_run 24 then minirust_exit

/-- `ptrCopy_summary` with the two addresses as values, and the offsets given. -/
theorem ptrCopy_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : PtrCopy.Names) (M : Int) (sz al : Nat) (hb : PtrCopy.Body prog ns al M sz) (hp : PtrCopy.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (cnt : Int) (hc : 0 ≤ cnt) (hc' : cnt ≤ M) (L : Nat) (hL : (L : Int) = sz * cnt)
    (hL2 : L < 9223372036854775808) (a b : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (d : Bytes) (pa pb : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[kd]? = some ⟨d.toArray, ad, ald, kkd, true, ()⟩ →
      pa = ad + a →
      pb = ad + b →
      LocalAddr ad 1 d.length →
      a + L ≤ d.length →
      b + L ≤ d.length →
      pa % al = 0 →
      pb % al = 0 →
      r ≠ kd →
      Reaches o (CallExit prog gp fp vp (pre.set kd ⟨(moveBytes d a b L).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd pa).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd pb).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc ({ func := PtrCopy.ptr_copy ns al M sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨11⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kd ad ald kkd d pa pb hk hslot hr h0 h1 h2 h3 hK hpa hpb had ha hb1 hma hmb hrk
  subst hpa hpb
  exact ptrCopy_summary o prog gp fp vp ns M sz al hb hp hsz hal cnt hc hc' L hL hL2 pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out
    kd ad ald kkd d a b hk hslot hr h0 h1 h2 h3 hK had ha hb1 hma hmb hrk

end MiniRust.Library
