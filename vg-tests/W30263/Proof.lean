import Problems.W30263.Problem
import Problems.W30263.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Library.Vec
import MiniRustLean.Library.PtrCopyMem
import MiniRustLean.Library.VecPush
import MiniRustLean.Library.VecTryRemove
import MiniRustLean.Library.VecRemove
import MiniRustLean.Library.PtrCopyMem1
import MiniRustLean.Library.RcWeakCounts
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Recursive
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Frontend.Elab
import MiniRustLean.Library.VecRemove1

/-! W3-0263's `Impl.Correct` for `rust/astate1.rs` (plan A8, a test of the proof tools, as `vg-tests/CL0159/Proof.lean`,
which says how to check it; 5 min, 26 GB): two mutually recursive functions that consume a `&mut Vec<Char>` with `remove(0)`.

* `charRemove_summary`: `Vec::<Char>::remove(xs, 0)`, the general function (`Library/VecRemove1.lean`) at an element type whose
  `Option` keeps `None` in the third value of the tag.
* `get`: `Some` of the first letter, which is then gone, or `None`.
* `astate1` and `astate2` together, by induction on the letters left: the result is `run`, and the `Vec` is empty.
* The entry function on the adapter's arguments, the specification half, and `correct`. -/

namespace MiniRust.VGTest.W30263
open MiniRust MiniRust.Entry MiniRust.Library Problems.W30263
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## A letter in memory -/

/-- `enum Char { Zero, One }`. -/
abbrev charTy : Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 1 1) none) [(0, (⟨.Unsigned, 1⟩, 0))]), (1, .mk (.Tuple [] (headL 1 1) none) [(0, (⟨.Unsigned, 1⟩, 1))])]
    ⟨.Signed, 8⟩ (.Branch 0 ⟨.Unsigned, 1⟩ .Invalid [((0, 1), .Known 0), ((1, 2), .Known 1)]) 1 1

def charB : char → AbstractByte BasicProvenance
  | .Zero => .Init 0 none
  | .One => .Init 1 none
def charV : char → Val BasicMemory
  | .Zero => .Variant 0 (.Tuple [])
  | .One => .Variant 1 (.Tuple [])

theorem char_bytes (c : char) : TypedBytes charTy (charV c) [charB c] := by
  cases c <;> simp only [charV, charB, headL] <;> minirust_typed_bytes

minirust_generic_library Get from "program.json" fn 4 uses VecIsEmpty, VecRemove1
minirust_generic_library AState from "program.json" fn 3 uses Get

/-- The buffer `d` in its allocation. -/
def setBuf (A : List Allocation) : Option (Nat × Int) → Bytes → List Allocation
  | none, _ => A
  | some (kb, ab), d => A.set kb ⟨d.toArray, ab, 1, .Heap, true, ()⟩

/-- The buffer after `n` removals of the first of the `n` elements. -/
def drain : Nat → Bytes → Bytes
  | 0, d => d
  | n + 1, d => drain n (moveBytes d 1 0 n)

/-- The state in which the automaton stops: whether the last letter was a `One`. -/
def run : Bool → List char → Bool
  | s, [] => s
  | _, c :: xs => run (decide (c = .One)) xs

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- `Vec::<Char>::remove`: the general function (`Library/VecRemove1.lean`) at `Char`, whose `Option` keeps `None` in the tag's third value. -/
abbrev removeF (ns : VecRemove1.Names) (M M2 : Int) : Function :=
  VecRemove1.Vec_remove ns charTy 1 2 [(0, charTy)] [] (.Known 1) 3 [((3, 256), .Invalid)] M 1 M2
abbrev RemoveBody (prog : Program) (ns : VecRemove1.Names) (M M2 : Int) : Prop :=
  VecRemove1.Body prog ns charTy 1 2 [(0, charTy)] [] (.Known 1) 3 [((3, 256), .Invalid)] M 1 M2

theorem some_bytes (c : char) : TypedBytes (tryRemoveTy 1 1 2 [(0, charTy)] [] (.Known 1) 2 3 (.Known 0) [((3, 256), .Invalid)])
    (.Variant 1 (.Tuple [charV c])) [charB c] := by
  cases c <;> simp only [charV, charB, headL, tryRemoveTy] <;> minirust_typed_bytes

theorem some_tag (c : char) : TagIs 0 ⟨.Unsigned, 1⟩ (.Known 1) [((2, 3), .Known 0), ((3, 256), .Invalid)] 1 [charB c] := by
  cases c
  · exact ⟨0, by simp only [charB]; rfl, rfl⟩
  · exact ⟨1, by simp only [charB]; rfl, rfl⟩

/-- `Vec::<Char>::remove(xs, 0)`. -/
theorem charRemove_summary (ns : VecRemove1.Names) (M M2 : Int) (hb : RemoveBody prog ns M M2) (hp : VecRemove1.Ptrs fp ns)
    (hM : 9223372036854775807 ≤ M) (hM2 : 9223372036854775807 ≤ M2) (c : char) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (kb : Nat) (ab : Int) (cap n : Nat) (d : Bytes),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(vecHdr cap (ptrBytes kb ab) (n + 1)).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 24 → kx ≠ r → kx ≠ kb →
      VecBuf 1 1 pre cap (some (kb, ab)) d → n < cap → d[0]? = some (charB c) →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(moveBytes d 1 0 n).toArray, ab, 1, .Heap, true, ()⟩).set kx
            ⟨(vecHdr cap (ptrBytes kb ab) n).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[charB c] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (removeF ns M M2) 7 k x0 x1 x2 nb ub r raddr :: cf :: callers) out ch) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub ch out kx ax kd kb ab cap n d hk hslot hr h0 h1 h2 hX hax hrk hxb hB hn hd
  have hdl := hB.length
  have hcap := hB.2.1
  have hd1 : (d.drop (1 * 0)).take 1 = [charB c] := by
    rcases d with _ | ⟨b, d⟩
    · simp at hd
    · simpa using hd
  have h := vecRemove1_summary o prog gp fp vp ns charTy M 1 M2 1 2 0 [] (.Known 1) 3 [((3, 256), .Invalid)] hb hp rfl (by decide) (by decide) (by decide)
    rfl rfl rfl (charV c) [charB c] rfl (some_tag c) pre k r raddr x0 x1 x2 acc cf callers nb ub ch out kx ax kd [] [] kb ab cap (n + 1) 0 0 d
    hk hslot hr h0 h1 h2 rfl (by rw [hd1]; exact .of_all fun A => (char_bytes c).at A) (by rw [hd1]; rfl) (.of_all fun A => (some_bytes c).at A)
    (by simpa [vecPtr] using hX) rfl (by simpa using hax) hrk hxb hB (by omega) (by omega) (by push_cast; omega) (by push_cast; omega)
  rw [hd1] at h
  have e : ((n + 1 : Nat) : Int) - 1 = n := by push_cast; omega
  simp only [e, List.length_nil, List.nil_append, List.append_nil, Nat.cast_zero, Int.add_zero, Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.sub_zero,
    Nat.add_sub_cancel, vecPtr] at h
  exact h

/-- **`get`** on an empty `Vec`: `None`. -/
theorem get_none (ns : Get.Names) (hb : Get.Body prog ns) (hp : Get.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Option (Nat × Int)) (cap : Nat),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(vecHdr cap (vecPtr 1 p) 0).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init 2 none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Get.translation_get ns) 6 k x0 x1 nb ub r raddr :: cf :: callers) out ch) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax kd p cap hk hslot hr h0 h1 hX hax hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have hE := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecIsEmpty_summary o prog gp fp vp ns.VecIsEmpty _ h_VecIsEmpty p_VecIsEmpty 1 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd [] [] p cap 0
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, ite_true] at hE
  have hc0 : (0 : Int) ≤ Get.c0 := by decide
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecIsEmpty.Vec_is_empty]
  minirust_call2 hE entering 2
  simp only [soloMachine] at ⊢
  minirust_run 24 then minirust_return_any

/-- **`get`** on a `Vec` with a first letter `c`: `Some(c)`, and the letter is gone. -/
theorem get_some (ns : Get.Names) (hb : Get.Body prog ns) (hp : Get.Ptrs fp ns) (c : char) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (kb : Nat) (ab : Int) (cap n : Nat) (d : Bytes),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(vecHdr cap (ptrBytes kb ab) (n + 1)).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 24 → kx ≠ r → kx ≠ kb →
      VecBuf 1 1 pre cap (some (kb, ab)) d → n < cap → d[0]? = some (charB c) →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(moveBytes d 1 0 n).toArray, ab, 1, .Heap, true, ()⟩).set kx
            ⟨(vecHdr cap (ptrBytes kb ab) n).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[charB c] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Get.translation_get ns) 6 k x0 x1 nb ub r raddr :: cf :: callers) out ch) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax kd kb ab cap n d hk hslot hr h0 h1 hX hax hrk hxb hB hn hd
  subst hk
  minirust_open hb hp
  delta Get.c0 Get.c1 Get.c2 Get.c3 Get.c4 Get.c5 Get.c6 Get.c7 Get.c8 Get.c9 Get.c10 Get.c11 at *
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have hc : cap ≤ 9223372036854775807 := by have := hB.2.1; omega
  have hkb : kb ≠ r := by
    rintro rfl
    have := hB.2.2.1
    rw [hR] at this; simp at this
  have hc0 : (n : Int) + 1 ≤ 9223372036854775807 := by omega
  have hE := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    vecIsEmpty_summary o prog gp fp vp ns.VecIsEmpty _ h_VecIsEmpty p_VecIsEmpty 1 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd [] [] (some (kb, ab)) cap (n + 1)
      a0 a1 a2 a3 a4 a5 a6 a7 a8 (by omega) hc0 (by omega)
  have e1 : ((n : Int) + 1 = 0) = False := by simp; omega
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, vecPtr, e1, ite_false] at hE
  clear e1 hc0
  have hM := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    charRemove_summary o prog gp fp vp ns.VecRemove1 _ _ h_VecRemove1 p_VecRemove1 (by decide) (by decide) c pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx ax kd kb ab cap n d
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecIsEmpty.Vec_is_empty]
  minirust_call2 hE entering 2
  simp only [soloMachine] at ⊢
  minirust_steps_to [VecRemove1.Vec_remove]
  minirust_call2 hM entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  cases c <;> simp only [charB] at ⊢ <;> minirust_run 24 then minirust_return_any

/-- One state's function: its result on the empty input is `s`. -/
def stateFn (ns : AState.Names) : Bool → Function
  | false => AState.translation_astate1 ns
  | true => AState.translation_astate2 ns

theorem setBuf_drain_zero {A : List Allocation} {p : Option (Nat × Int)} {cap : Nat} {d : Bytes} (h : VecBuf 1 1 A cap p d) : setBuf A p (drain 0 d) = A := by
  rcases p with _ | ⟨kb, ab⟩
  · rfl
  · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h.2.2.1
    simp only [setBuf, drain]; rw [← h2]; exact List.set_getElem_self h1

/-- The memory when the input is consumed. -/
def Final (A : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Option (Nat × Int)) (cap n : Nat) (d : Bytes) : List Allocation :=
  (setBuf A p (drain n d)).set kx ⟨(vecHdr cap (vecPtr 1 p) 0).toArray, ax, 8, kd, true, ()⟩

theorem final_zero {A : List Allocation} {kx : Nat} {ax : Int} {kd : AllocationKind} {p : Option (Nat × Int)} {cap : Nat} {d : Bytes} (h : VecBuf 1 1 A cap p d)
    (hX : A[kx]? = some ⟨(vecHdr cap (vecPtr 1 p) 0).toArray, ax, 8, kd, true, ()⟩) : Final A kx ax kd p cap 0 d = A := by
  unfold Final
  rw [setBuf_drain_zero h]
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hX
  rw [← h2]; exact List.set_getElem_self h1

theorem final_append {A L : List Allocation} {kx : Nat} {ax : Int} {kd : AllocationKind} {p : Option (Nat × Int)} {cap n : Nat} {d : Bytes}
    (hk : kx < A.length) (hp : ∀ k a, p = some (k, a) → k < A.length) : Final (A ++ L) kx ax kd p cap n d = Final A kx ax kd p cap n d ++ L := by
  rcases p with _ | ⟨kb, ab⟩
  · exact List.set_append_left _ _ hk
  · simp only [Final, setBuf]
    rw [List.set_append_left _ _ (hp _ _ rfl), List.set_append_left _ _ (by rwa [List.length_set])]

/-- The first removal, then the others. -/
theorem final_succ {A : List Allocation} {kx kb : Nat} {ax ab : Int} {kd : AllocationKind} {cap n : Nat} {d : Bytes} (hne : kx ≠ kb) :
    Final ((A.set kb ⟨(moveBytes d 1 0 n).toArray, ab, 1, .Heap, true, ()⟩).set kx ⟨(vecHdr cap (ptrBytes kb ab) n).toArray, ax, 8, kd, true, ()⟩)
      kx ax kd (some (kb, ab)) cap n (moveBytes d 1 0 n) = Final A kx ax kd (some (kb, ab)) cap (n + 1) d := by
  simp only [Final, setBuf, drain]
  rw [List.set_comm _ _ hne, List.set_set, List.set_set]

/-- `Final` keeps the other allocations. -/
theorem final_get {A : List Allocation} {kx i : Nat} {ax : Int} {kd : AllocationKind} {p : Option (Nat × Int)} {cap n : Nat} {d : Bytes}
    (hx : i ≠ kx) (hp : ∀ k a, p = some (k, a) → i ≠ k) : (Final A kx ax kd p cap n d)[i]? = A[i]? := by
  rcases p with _ | ⟨kb, ab⟩
  · exact List.getElem?_set_ne hx.symm
  · simp only [Final, setBuf]
    rw [List.getElem?_set_ne hx.symm, List.getElem?_set_ne (hp _ _ rfl).symm]
theorem final_length {A : List Allocation} {kx : Nat} {ax : Int} {kd : AllocationKind} {p : Option (Nat × Int)} {cap n : Nat} {d : Bytes} :
    (Final A kx ax kd p cap n d).length = A.length := by
  rcases p with _ | ⟨kb, ab⟩ <;> simp [Final, setBuf]

/-- The letters behind the first one, one place forward. -/
theorem move_letters {c : char} {xs : List char} {d : Bytes} (hd : d.take (xs.length + 1) = charB c :: xs.map charB) (hl : xs.length < d.length) :
    (moveBytes d 1 0 xs.length).take xs.length = xs.map charB := by
  have h : (d.drop 1).take xs.length = xs.map charB := by
    rw [List.take_drop, Nat.add_comm, hd]; rfl
  unfold moveBytes
  rw [List.take_zero, List.nil_append, h, List.take_left' (by simp)]

/-- What the state functions do (`astate1`, `astate2`): the letters are gone, the result is the state after the last one. -/
theorem astate_summary (ns : AState.Names) (hb : AState.Body prog ns) (hp : AState.Ptrs fp ns) : ∀ (xs : List char) (s : Bool),
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(vecHdr cap (vecPtr 1 p) xs.length).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) → VecBuf 1 1 pre cap p d → xs.length ≤ cap → d.take xs.length = xs.map charB →
      Reaches o (CallExit prog gp fp vp (Final pre kx ax kd p cap xs.length d) r raddr 1 #[.Init (if run s xs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (stateFn ns s) 10 k x0 x1 nb ub r raddr :: cf :: callers) out ch) := by
  minirust_open hb hp
  intro xs
  induction xs with
  | nil =>
    intro s pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax kd p cap d hk hslot hr h0 h1 hX hax hrk hxb hB hn hd
    subst hk
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    have hG := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      get_none o prog gp fp vp ns.Get h_Get p_Get pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd p cap
    rw [List.length_nil, final_zero hB hX]
    simp only [List.length_nil, Nat.cast_zero] at hX
    clear hB hd hxb
    minirust_facts
    cases s <;>
    · simp only [soloMachine, callFrame1, stateFn, run, ptrBytes, ite_true, ite_false, Bool.false_eq_true, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
      minirust_steps_to [Get.translation_get]
      minirust_call2 hG entering 2
      simp only [soloMachine] at ⊢
      minirust_run 24 then minirust_return_any
  | cons c xs ih =>
    intro s pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax kd p cap d hk hslot hr h0 h1 hX hax hrk hxb hB hn hd
    subst hk
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    rcases p with _ | ⟨kb, ab⟩
    · have := hB.1; simp only [List.length_cons] at hn; omega
    have hxb' := hxb kb ab rfl
    have hdl := hB.length
    simp only [List.length_cons] at hn hd hX
    have hd0 : d[0]? = some (charB c) := by
      have := congrArg (fun l => l[0]?) hd
      simpa using this
    have hkb : kb ≠ r := by
      rintro rfl
      have := hB.2.2.1
      rw [hR] at this; simp at this
    have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    have hml : (moveBytes d 1 0 xs.length).length = d.length := moveBytes_length (by omega) (by omega)
    obtain ⟨M, hM⟩ : ∃ M, M = (pre.set kb ⟨(moveBytes d 1 0 xs.length).toArray, ab, 1, .Heap, true, ()⟩).set kx ⟨(vecHdr cap (ptrBytes kb ab) xs.length).toArray, ax, 8, kd, true, ()⟩ := ⟨_, rfl⟩
    have hG := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      get_some o prog gp fp vp ns.Get h_Get p_Get c pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd kb ab cap xs.length d
    have hMs : ∀ L, ((pre ++ L).set kb ⟨(moveBytes d 1 0 xs.length).toArray, ab, 1, .Heap, true, ()⟩).set kx ⟨(vecHdr cap (ptrBytes kb ab) xs.length).toArray, ax, 8, kd, true, ()⟩ = M ++ L := fun L => by
      rw [hM, List.set_append_left _ _ hkbl, List.set_append_left _ _ (by rwa [List.length_set])]
    have hMl : M.length = pre.length := by rw [hM, List.length_set, List.length_set]
    have hMR : M[r]? = pre[r]? := by rw [hM, List.getElem?_set_ne hrk, List.getElem?_set_ne hkb]
    have hMX : M[kx]? = some ⟨(vecHdr cap (vecPtr 1 (some (kb, ab))) xs.length).toArray, ax, 8, kd, true, ()⟩ := by
      rw [hM, List.getElem?_set_self (by rwa [List.length_set])]; rfl
    have hMB : VecBuf 1 1 M cap (some (kb, ab)) (moveBytes d 1 0 xs.length) := by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hB
      exact ⟨a1, a2, by rw [hM, List.getElem?_set_ne hxb', List.getElem?_set_self hkbl], by rw [hml]; exact a4, by rw [hml, a5]⟩
    have hF : Final M kx ax kd (some (kb, ab)) cap xs.length (moveBytes d 1 0 xs.length) = Final pre kx ax kd (some (kb, ab)) cap (xs.length + 1) d := by
      rw [hM]; exact final_succ hxb'
    have hIL := fun L => final_append (L := L) (A := M) (kx := kx) (ax := ax) (kd := kd) (p := some (kb, ab)) (cap := cap) (n := xs.length) (d := moveBytes d 1 0 xs.length) (by omega)
      (by rintro k a h; cases h; omega)
    have hFR : (Final M kx ax kd (some (kb, ab)) cap xs.length (moveBytes d 1 0 xs.length))[r]? = pre[r]? := by
      rw [final_get hrk.symm (by rintro k a h; cases h; exact hkb.symm), hMR]
    have hFl : (Final M kx ax kd (some (kb, ab)) cap xs.length (moveBytes d 1 0 xs.length)).length = pre.length := by rw [final_length, hMl]
    have hI := fun s' pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      ih s' pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd (some (kb, ab)) cap (moveBytes d 1 0 xs.length)
    have hmv := move_letters hd (by omega)
    rw [List.length_cons, ← hF]
    generalize hFF : Final M kx ax kd (some (kb, ab)) cap xs.length (moveBytes d 1 0 xs.length) = F at *
    clear hF hM
    rw [hR] at hMR hFR
    minirust_facts
    have hrM : r < M.length := by omega
    have hkM : kx < M.length := by omega
    cases c <;> cases s <;>
    · simp only [charB] at hG
      simp only [soloMachine, callFrame1, stateFn, run, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, reduceCtorEq, decide_false, decide_true] at ⊢
      minirust_steps_to [Get.translation_get]
      minirust_call2 hG entering 2
      rw [hMs]
      simp only [soloMachine, ← hMl] at ⊢
      minirust_steps_to_rec [AState.translation_astate1, AState.translation_astate2]
      first | minirust_call2 (hI false) entering 2 | minirust_call2 (hI true) entering 2
      rw [hIL]
      have hFl' : F.length = M.length := hFl.trans hMl.symm
      simp only [soloMachine, ← hFl'] at ⊢
      clear hFl'
      minirust_tidy
      minirust_run 24 then minirust_return_any
end

/-! ## The automaton and the specification -/

theorem run_append (s : Bool) (xs : List char) (c : char) : run s (xs ++ [c]) = decide (c = .One) := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ xs ih => exact ih _

theorem mem_r0 : ∀ xs : List char, mem xs r0
  | [] => .mems1 _
  | c :: xs => by
    refine .mems2 [c] xs _ ?_ (mem_r0 xs)
    cases c
    · exact .mem_altl _ _ _ (.mem_char _)
    · exact .mem_altr _ _ _ (.mem_char _)

/-- From the first state the automaton accepts the words of `(0|1)*1`. -/
theorem run_iff (xs : List char) : run false xs = true ↔ mem xs r1 := by
  constructor
  · intro h
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, c, rfl⟩
    · cases h
    · rw [List.concat_eq_append, run_append] at h
      obtain rfl := of_decide_eq_true h
      rw [List.concat_eq_append]
      exact .mem_concat _ _ _ _ (mem_r0 ys) (.mem_char _)
  · intro h
    unfold r1 at h
    rcases h with _ | _ | _ | _ | ⟨w1, w2, _, _, -, h2⟩
    cases h2
    rw [run_append]; rfl

/-! ## The entry function -/

open VG.Rust Problems.W30263.rust

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is AState

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩

abbrev C : String := "translation::Char"
abbrev V : String := "std::vec::Vec<translation::Char>"
abbrev fe : Function := AState.translation_astate1 program.AState_names

def charR : char → RepV
  | .Zero => VariantV 1 0 [.Init 0 none] []
  | .One => VariantV 1 0 [.Init 1 none] []
def charPl : char → Pl
  | .Zero => (Pl.fields []).variant 0
  | .One => (Pl.fields []).variant 1
/-- A letter as a layout predicate. -/
def charRep : Rep char := fun A c => charR c A

theorem encs_char (c : char) (o : Ctx) : Encs types 0 o rust.char C charTy (fun A => charRep A c) (char.toV c) (charPl c) := by
  cases c
  · exact encs_enum (k := 0) (d := 0) (gs := []) (n := 0) (good_tagged (gs := []) (t := 0) (head := headL 1 1) rfl rfl rfl (by simp) (by decide +kernel))
      (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by decide +kernel) (by simp)
  · exact encs_enum (k := 1) (d := 1) (gs := []) (n := 0) (good_tagged (gs := []) (t := 1) (head := headL 1 1) rfl rfl rfl (by simp) (by decide +kernel))
      (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by decide +kernel) (by simp)

theorem decs_char (c : char) (o : Ctx) : Decs types 1 o rust.char C charTy (fun A => charRep A c) (char.toV c) := by
  cases c
  · exact decs_enum (k := 0) (d := 0) (gs := []) (n := 0) (head := headL 1 1) rfl rfl (tagOk_tagged (t := 0) (by decide) rfl rfl) (by decide +kernel)
      rfl rfl rfl rfl (by decide +kernel) (by simp)
  · exact decs_enum (k := 1) (d := 1) (gs := []) (n := 0) (head := headL 1 1) rfl rfl (tagOk_tagged (t := 1) (by decide) rfl rfl) (by decide +kernel)
      rfl rfl rfl rfl (by decide +kernel) (by simp)

theorem good_char (c : char) : GoodV (fun A => charRep A c) := by cases c <;> exact .variant (by simp)

theorem charRep_good : charRep.Good :=
  ⟨fun A A' c ids bs hk hr => (good_char c).local_ A A' ids bs hk hr, fun A c ids bs hr => (good_char c).bound A ids bs hr⟩

def vt : VecTable types V := vec_table
def ve : VecEnc vt := vec_enc

abbrev vecR (xs : List char) : RepV := fun A => Rep.vec 1 1 charRep A xs
abbrev toV (xs : List char) : VG.Val := .seq (xs.map char.toV)
abbrev pl (xs : List char) : Pl := Pl.vec charTy 1 ((EE.of char.toV charRep charPl xs).map (EE.it charTy))

theorem encs {xs : List char} (hs : xs.length ≤ 9223372036854775807) : Encs types 0 none (.vec rust.char) V vecTy (vecR xs) (toV xs) (pl xs) :=
  encs_vec_of (n := 0) ve (by decide) rfl rfl rfl (by decide) (by decide) (by show 1 * _ ≤ _; omega) fun c _ => encs_char c none

theorem decs (xs : List char) : Decs types 1 none (.vec rust.char) V vecTy (vecR xs) (toV xs) :=
  decs_vec (n := 1) (ty := V) (r := charRep) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide) fun c _ => decs_char c none

/-- `Vec<Char>`, as `&mut` points to it. -/
abbrev ptV : PointeeInfo := { layout := .Sized 24 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
abbrev tyV : Ty := .Ptr (.Ref .Mutable ptV)
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, tyV)]
theorem safeV : SafePtr (.Ref .Mutable ptV) vecTy.sizeN 8 := safePtr_ref rfl rfl

theorem facts : EntryFacts program impl.prog.types.entry fe .Bool lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide +kernel

/-- The argument, `&mut xs`. -/
abbrev es (xs : List char) (hs : xs.length ≤ 9223372036854775807) : List SliceSpec :=
  [.obj (refArg types 1 (.vec rust.char) V vecTy true (toV xs) (pl xs) (good_ref safeV sizeAlign_vecTy (by decide +kernel) (encs hs).good))]

theorem setup {xs : List char} (hs : xs.length ≤ 9223372036854775807) : SharedSetup impl xs (es xs hs) fe .Bool lts { ty := .Bool } := by
  refine EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (sizeAlign_thin safeV)) .nil, ?_, ?_, rfl, rfl, rfl⟩
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact refArg_matches rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) ((encs hs).mono (by decide))
    | k + 1 => simp at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ownedArg_fits
  · exact (Nat.zero_le _ : 0 ≤ _)

/-- What a call of the entry function leaves: the argument's cell holds the empty `Vec`. -/
def Post (b : Bool) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  v = .Bool b ∧ ∃ (A : List Allocation) (a : Int) (k : Nat) (bs : Bytes) (ids : List Nat),
    (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
    ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ vecR [] A ids bs ∧ ∀ al ∈ junk, al.live = false

/-- `Impl.Total` from the entry function's summary. -/
theorem total {xs : List char} {b : Bool} (hs : xs.length ≤ 9223372036854775807) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe .Bool lts (sliceImage (es xs hs)) (Post b)) (hok : ok (.bool b) [toV []]) : impl.Total xs ok := by
  refine total_of_summary_bool_slices impl xs ok (setup hs) (by decide +kernel) rfl (hsum.mono ?_)
  rintro ps v cells nj junk ⟨rfl, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj⟩
  refine ⟨b, fun _ => toV [], rfl, rfl, ArgsOk.of_dead (fids := fun _ => ids) ?_ hj _, hok⟩
  refine ⟨fun _ => ⟨?_, ?_⟩, trivial⟩
  · exact refArg_final (decs []) sizeAlign_vecTy (Left.of_rep hA hp hc ha hnd hids (.of_good (Rep.vec_good charRep_good) []) hrep)
  · intro q hq
    cases hq
    exact VG.Abstract.toVal_hasTy (α := List char) []

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

theorem char_rep_bytes {A : List Allocation} {c : char} {ids : List Nat} {bs : Bytes} (h : charRep A c ids bs) : ids = [] ∧ bs = [charB c] := by
  cases c <;>
  · obtain ⟨h1, h2, h3⟩ := h
    rw [List.drop_zero, List.take_of_length_le (by rw [h1]; simp)] at h2
    exact ⟨h3, h2⟩

/-- The letters of a `Vec`'s buffer. -/
theorem letters_of_seq {A : List Allocation} : ∀ {xs : List char} {ids : List Nat} {bs : Bytes}, Rep.seq 1 charRep A xs ids bs → ids = [] ∧ bs = xs.map charB
  | [], _, _, h => h
  | c :: xs, ids, bs, ⟨hl, i₁, i₂, hi, h1, h2⟩ => by
    obtain ⟨rfl, e1⟩ := char_rep_bytes h1
    obtain ⟨rfl, e2⟩ := letters_of_seq h2
    exact ⟨hi, by rw [← List.take_append_drop 1 bs, e1, e2]; rfl⟩

theorem drain_length : ∀ (n : Nat) (d : Bytes), n ≤ d.length → (drain n d).length = d.length
  | 0, _, _ => rfl
  | n + 1, d, h => by
    have := moveBytes_length (d := d) (a := 1) (b := 0) (L := n) (by omega) (by omega)
    rw [drain, drain_length n _ (by omega), this]

theorem setBuf_append {A L : List Allocation} {p : Option (Nat × Int)} {d : Bytes} (hp : ∀ k a, p = some (k, a) → k < A.length) :
    setBuf (A ++ L) p d = setBuf A p d ++ L := by
  rcases p with _ | ⟨kb, ab⟩
  · rfl
  · exact List.set_append_left _ _ (hp _ _ rfl)

/-- **The entry function on the argument's image**: the argument's cell then holds the empty `Vec`. -/
theorem entry {xs : List char} (hs : xs.length ≤ 9223372036854775807) :
    EntrySummaryH program fe .Bool lts (sliceImage (es xs hs)) (Post (run false xs)) := by
  have hS := setup hs
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 xl nb ub A hfn _ hcells hA hAl hret h0 hxs
  obtain ⟨x1, rfl, f1⟩ : ∃ x1, xl = [x1] ∧ Init.AddrFit 8 8 x1 := by
    rcases hxs with _ | ⟨h1, h⟩
    cases h
    exact ⟨_, rfl, h1⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf fe pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (es xs hs)).cells.length := hcells.length_eq.symm
  obtain ⟨N, a, bs, ids, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := celled_placed (j := 0) (encs hs).good sizeAlign_vecTy hP rfl
  have hNl : N < addrs.length := by have := (List.getElem?_eq_some_iff.mp g7).1; omega
  have h0l : 0 < addrs.length := by omega
  have hargs : (sliceImage (es xs hs)).args (cellPtrs pre.length addrs) = [.Ptr ⟨⟨addrs[0], some (⟨pre.length⟩, ())⟩, none⟩] := by
    show [(PV.ptr 0 0).toValue (cellPtrs pre.length addrs) _ _] = _
    simp only [PV.toValue, thinAt_zero, cellPtrs_getD pre.length addrs 0 _ (List.getElem?_eq_getElem h0l), Nat.add_zero]
  obtain rfl : N = 0 := by
    rw [hargs, show argIdx (es xs hs) 0 = 0 from rfl] at g1
    simp only [List.getElem?_cons_zero, PV.toValue, thinAt_zero, g2, Option.some.injEq, Value.Ptr.injEq, Pointer.mk.injEq, ThinPointer.mk.injEq, and_true] at g1
    have g1' : pre.length = pre.length + N := congrArg (fun p : AllocId × Unit => p.1.id) g1.2
    omega
  obtain rfl : addrs[0] = a := by
    rw [cellPtrs_getD pre.length addrs 0 _ (List.getElem?_eq_getElem h0l)] at g2
    simpa using g2
  rw [Nat.add_zero] at g7 g9
  rw [hargs]
  have g5 : addrs[0] + 24 < 18446744073709551616 := g5
  obtain ⟨cap, p, d, ids', hc, hB, rfl, rfl, hsq⟩ := Rep.vec_iff.mp g8
  obtain ⟨rfl, hd⟩ := letters_of_seq hsq
  rw [Nat.one_mul] at hd
  have hpl : ∀ k a, p = some (k, a) → pre.length < k ∧ k < A.length := by
    rintro k b rfl
    exact ⟨by have := (g9.2 k (by simp)).1; omega, (List.getElem?_eq_some_iff.mp hB.2.2.1).1⟩
  have hkA : pre.length < A.length := (List.getElem?_eq_some_iff.mp g7).1
  have hbody := program.AState_body
  have hsum := astate_summary o program gp fp vp program.AState_names hbody (AState.ptrs_of_fns hbody hfn) xs false
    (A ++ [⟨Array.replicate 1 .Uninit, raddr, 1, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 acc cf callers nb ub c out pre.length addrs[0] .Stack p cap d
    (by simp) (by simp [RetSlot]) (AddrFit.of_cell (ty := .Bool) hret rfl rfl) (AddrFit.of_cell (ty := .Bool) h0 rfl rfl) (AddrFit.bounds f1)
    ((List.getElem?_append_left hkA).trans g7) ⟨by exact_mod_cast g4, g3, by exact_mod_cast g5⟩ (by omega)
    (fun k b h => by have := (hpl k b h).1; omega) (hB.append _) hc hd
  have hm : argLocals lts [x1] [.Ptr ⟨⟨addrs[0], some (⟨pre.length⟩, ())⟩, none⟩] = [⟨(ptrBytes pre.length addrs[0]).toArray, x1, 8, .Stack, true, ()⟩] := by
    have e1 : tyV.encode (P := BasicProvenance) (.Ptr ⟨⟨addrs[0], some (⟨pre.length⟩, ())⟩, none⟩) = .ok (ptrBytes pre.length addrs[0]) := by
      have h1 : (0 : Int) ≤ addrs[0] := by omega
      have h2 : addrs[0] < 18446744073709551616 := by omega
      simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, LayoutStrategy.meta_kind, encode_ptr_bytes h1 h2]
    simp only [argLocals, encBytes, e1]; rfl
  rw [hm]
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨junk, acc', c', hj, rfl⟩
  rw [final_append hkA fun k b h => (hpl k b h).2]
  have hdl := hB.length
  have hdr : (drain xs.length d).length = d.length := drain_length _ _ (by omega)
  have hFB : VecBuf 1 1 (Final A pre.length addrs[0] .Stack p cap xs.length d) cap p (drain xs.length d) := by
    rcases p with _ | ⟨kb, ab⟩
    · obtain ⟨rfl, rfl⟩ := hB
      have : xs.length = 0 := by omega
      rw [this]; exact ⟨rfl, rfl⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hB
      have := hpl kb ab rfl
      exact ⟨a1, a2, by unfold Final setBuf; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self this.2], by rw [hdr]; exact a4, by rw [hdr, a5]⟩
  have hFX : (Final A pre.length addrs[0] .Stack p cap xs.length d)[pre.length]? = some ⟨(vecHdr cap (vecPtr 1 p) 0).toArray, addrs[0], 8, .Stack, true, ()⟩ := by
    have hl : (setBuf A p (drain xs.length d)).length = A.length := by rcases p with _ | ⟨kb, ab⟩ <;> simp [setBuf]
    exact List.getElem?_set_self (by rw [hl]; exact hkA)
  have hFg : ∀ i < pre.length, (Final A pre.length addrs[0] .Stack p cap xs.length d)[i]? = A[i]? := fun i hi =>
    final_get (by omega) fun k b h => by have := (hpl k b h).1; omega
  have hPl : (Final A pre.length addrs[0] .Stack p cap xs.length d).length = A.length := final_length
  generalize Final A pre.length addrs[0] .Stack p cap xs.length d = P at *
  have cellP : ∀ i (h1 : pre.length ≤ i) (h2 : i < A.length), (cellPtrs pre.length addrs)[i - pre.length]? = some ⟨addrs[i - pre.length]'(by omega), some (⟨i⟩, ())⟩ := by
    intro i h1 h2
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]
  have hIn : ∀ X : Allocation, (After.mk (cellPtrs pre.length addrs) (P.drop pre.length) (A.length + 1) junk).In (P ++ [X] ++ junk) := by
    intro X
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  have hset : ∀ Y X : Allocation, (P ++ [Y]).set A.length X = P ++ [X] := fun Y X => by
    rw [← hPl, List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [hset]
  refine ⟨.Bool (run false xs), [.Init (if run false xs then 1 else 0) none], P, junk, acc', out, c', hPl, hFg,
    ⟨rfl, _, addrs[0], pre.length, vecHdr cap (vecPtr 1 p) 0, (p.map (·.1)).toList, hIn ⟨#[], raddr, 1, .Stack, true, ()⟩, ?_, g4, ?_, ?_, ?_, ?_, fun a ha => (hj a ha).1⟩,
    by cases run false xs <;> (simp [Ty.encode]; rfl), ?_⟩
  · have := cellP pre.length (Nat.le_refl _) (by omega)
    simpa using this
  · rw [List.getElem?_drop, Nat.add_zero]; exact hFX
  · rcases p with _ | ⟨kb, ab⟩ <;> simp
  · intro i hi
    rcases p with _ | ⟨kb, ab⟩
    · cases hi
    · obtain hi : i = kb := by simpa using hi
      have := hpl kb ab rfl
      rw [hi]
      exact .inl ⟨kb - pre.length, _, by simp only [List.length_drop]; omega, cellP kb (by omega) this.2⟩
  · exact Rep.vec_iff.mpr ⟨cap, p, drain xs.length d, [], Nat.zero_le _, (hFB.append _).append _, rfl, by simp, by simp [Rep.seq]⟩
  · rw [List.append_assoc]; rfl

/-- **W3-0263**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  intro xs hpre hadm
  have hw : Val.weightL (problem.args.toVals xs) ≤ 2 ^ 47 := hadm.1 _ (List.mem_append_left _ (List.mem_append_right _ (by
    have : (impl.binding.binding.params.any fun p => !p.isScalarSlice && p.layout.holdsVec) = true := by decide
    simp only [this, ite_true]; exact List.mem_singleton_self _)))
  have hw' : Val.weightL [toV xs] ≤ 2 ^ 47 := hw
  have hl : ∀ ys : List char, ys.length ≤ Val.weightL (ys.map char.toV) := by
    intro ys
    induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      have : 1 ≤ Val.weight (char.toV y) := by cases y <;> simp [char.toV, Val.weight]
      rw [List.map_cons, Val.weightL, List.length_cons]; omega
  have := hl xs
  simp only [Val.weightL, Val.weight] at hw'
  have hs : xs.length ≤ 9223372036854775807 := by omega
  refine total hs _ (entry hs) ⟨run false xs, [], rfl, problem.args.ofVals_toVals (α := _) [], ?_, ?_⟩
  · intro k p hk hm _ _
    match k with
    | 0 => cases hk; cases hm
    | k + 1 => simp [problem] at hk
  · exact ⟨fun h => ⟨rfl, (run_iff xs).mp h⟩, fun h => (run_iff xs).mpr h.2⟩

end MiniRust.VGTest.W30263
#print axioms MiniRust.VGTest.W30263.correct
