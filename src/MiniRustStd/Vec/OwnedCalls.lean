import MiniRustStd.Vec.Basic
import MiniRustStd.Vec.Index
import MiniRustStd.Vec.InsertD
import MiniRustStd.Vec.InsertGrowD
import MiniRustStd.Vec.RemoveD
import MiniRustTools.Closures.OwnedCall

/-!
# `Vec` functions on a local `Vec` whose elements own memory

`is_empty`, `len`, `insert(0, x)`, `remove(0)` and `new` for a function that owns its values (`Own`, `MiniRustTools/Calls/Own.lean`): each statement
speaks of the `Vec` as a value (`Rep.vec sz 8 rp`) and of its 24 bytes in a local of the caller, not of its buffer, capacity or elements. The
statements name the called function by its number, its body unknown (`VecInsert0To`, …), and follow from the summaries of the bundles.
-/

namespace MiniRust.Library
open MiniRust
open MiniRust.Entry (RepV GoodV)

set_option maxRecDepth 100000

/-- `()`. -/
abbrev unitTy : Ty := .Tuple [] ⟨0, 1, none⟩ none

/-- An element type for these statements: `rp` lays out a value in `sz` bytes, valid at the type `pt` in every memory (no safe pointers in it). -/
structure ElemRep {α : Type} (pt : Ty) (sz : Nat) (rp : Rep α) : Prop where
  good : rp.Good
  len : ∀ A x ids bs, rp A x ids bs → bs.length = sz
  typed : ∀ A x ids bs, rp A x ids bs → ∃ v, TypedBytes pt v bs

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`n` is `Vec::<T>::is_empty`**. -/
def VecIsEmptyTo {α : Type} (n : FnName) (sz : Nat) (rp : Rep α) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (refFn .Bool (sharedRefTy 24 8) ls bl st) ∧
  ∀ (A : List Allocation) (xs : List α) (ids : List Nat) (b : Bytes), Rep.vec sz 8 rp A xs ids b →
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (kx : Nat) (ax : Int),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨b.toArray, ax, 8, .Stack, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 (boolBytes xs.isEmpty).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (refFn .Bool (sharedRefTy 24 8) ls bl st) st k x0 x1 nb ub r raddr :: cf :: callers) out ch)

/-- **`n` is `Vec::<T>::len`**. -/
def VecLenTo {α : Type} (n : FnName) (sz : Nat) (rp : Rep α) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (refFn (.Int ⟨.Unsigned, 8⟩) (sharedRefTy 24 8) ls bl st) ∧
  ∀ (A : List Allocation) (xs : List α) (ids : List Nat) (b : Bytes), Rep.vec sz 8 rp A xs ids b →
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (kx : Nat) (ax : Int),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨b.toArray, ax, 8, .Stack, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes xs.length) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (refFn (.Int ⟨.Unsigned, 8⟩) (sharedRefTy 24 8) ls bl st) st k x0 x1 nb ub r raddr :: cf :: callers) out ch)

/-- The buffer `d` at `ab` in `kb` behind the header `b` of a `Vec` of `m` elements. -/
def VecAt (sz : Nat) (A : List Allocation) (b : Bytes) (kb : Nat) (ab : Int) (d : Bytes) (m : Nat) : Prop :=
  ∃ cap : Nat, b = vecHdr cap (vecPtr 8 (some (kb, ab))) m ∧ m ≤ cap ∧ VecBuf sz 8 A cap (some (kb, ab)) d

/-- **`n` is `<Vec<T> as Index<usize>>::index`**, called with the index 0. -/
def VecIndex0To (n : FnName) (sz : Nat) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (fn2 (sharedRefTy sz 8) (sharedRefTy 24 8) (.Int ⟨.Unsigned, 8⟩) ls bl st) ∧
  ∀ (pre : List Allocation) (b : Bytes) (kb : Nat) (ab : Int) (d : Bytes) (m : Nat), VecAt sz pre b kb ab d m → 0 < m →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (kx : Nat) (ax : Int),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨b.toArray, ax, 8, .Stack, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb ab).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (fn2 (sharedRefTy sz 8) (sharedRefTy 24 8) (.Int ⟨.Unsigned, 8⟩) ls bl st) st k x0 x1 x2 nb ub r raddr :: cf :: callers) out ch)

/-- **`n` is `Vec::<T>::insert`**, called with the index 0: it takes the `Vec` in the caller's local `kx` and the element, and leaves the longer `Vec`
there. -/
def VecInsert0To {α : Type} (n : FnName) (pt : Ty) (sz : Nat) (rp : Rep α) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (fn3 unitTy (mutRefTy 24 8) (.Int ⟨.Unsigned, 8⟩) pt ls bl st) ∧
  ∀ (x : α) (xs : List α), sz * growCap sz xs.length (xs.length + 1) ≤ VEC_BYTES_MAX →
    ∀ (pre : List Allocation) (c : List Nat) (b eb : Bytes), Holds pre [(fun A => Rep.vec sz 8 rp A xs, b), (fun A => rp A x, eb)] c → c.Nodup →
    (∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) →
    ∀ (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (kx : Nat) (ax : Int),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 sz →
      pre[kx]? = some ⟨b.toArray, ax, 8, .Stack, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      Reaches o (CallExitL prog gp fp vp c pre kx ax r raddr 1 (fun bs b' es => bs = [] ∧ es = [(fun A => Rep.vec sz 8 rp A (x :: xs), b')]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩,
            ⟨eb.toArray, x3, 8, .Stack, true, ()⟩])
          acc (callFrame3 (fn3 unitTy (mutRefTy 24 8) (.Int ⟨.Unsigned, 8⟩) pt ls bl st) st k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out ch)

/-- **`n` is `Vec::<T>::remove`**, called with the index 0 on a `Vec` that is not empty: it returns the first element and leaves the others. -/
def VecRemove0To {α : Type} (n : FnName) (pt : Ty) (sz : Nat) (rp : Rep α) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (fn2 pt (mutRefTy 24 8) (.Int ⟨.Unsigned, 8⟩) ls bl st) ∧
  ∀ (x : α) (xs : List α),
    ∀ (pre : List Allocation) (c : List Nat) (b : Bytes), Holds pre [(fun A => Rep.vec sz 8 rp A (x :: xs), b)] c → c.Nodup →
    (∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (kx : Nat) (ax : Int),
      pre.length = k → RetSlot pre r raddr sz 8 → LocalAddr raddr 8 sz → LocalAddr x0 8 sz → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨b.toArray, ax, 8, .Stack, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      Reaches o (CallExitL prog gp fp vp c pre kx ax r raddr 8
          (fun bs b' es => es = [(fun A => rp A x, bs), (fun A => Rep.vec sz 8 rp A xs, b')]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate sz .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (fn2 pt (mutRefTy 24 8) (.Int ⟨.Unsigned, 8⟩) ls bl st) st k x0 x1 x2 nb ub r raddr :: cf :: callers) out ch)
end

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
  {vp : Map VTableName (ThinPointer BasicProvenance)}

/-- The header of a `Vec` of `n` elements of `sz` bytes. -/
theorem Rep.vec_num {α : Type} {sz : Nat} (hsz : 0 < sz) {rp : Rep α} {A : List Allocation} {xs : List α} {ids : List Nat} {b : Bytes}
    (h : Rep.vec sz 8 rp A xs ids b) : ∃ (cap : Nat) (q : Option (Nat × Int)), b = vecHdr cap (vecPtr 8 q) xs.length ∧ sz * xs.length ≤ I64_MAX ∧ xs.length < U64_MOD := by
  obtain ⟨cap, p, d, ids', h1, h2, h3, -, -⟩ := Rep.vec_iff.mp h
  have h4 := h2.le
  have h5 : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left _ h1
  have h6 : xs.length ≤ sz * xs.length := Nat.le_mul_of_pos_left _ hsz
  exact ⟨cap, p, h3, by omega, by omega⟩

/-- The bound `M` on a length that the translation assumes for elements of `sz` bytes. -/
abbrev LenBound (sz : Nat) (M : Int) : Prop := ∀ n : Nat, sz * n ≤ I64_MAX → (n : Int) ≤ M

theorem vecIsEmptyTo {α : Type} {ns : VecIsEmpty.Names} {M : Int} (hb : VecIsEmpty.Body prog ns M) (hp : VecIsEmpty.Ptrs fp ns) {sz : Nat} (hsz : 0 < sz)
    (hM : LenBound sz M) (rp : Rep α) : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty sz rp := by
  refine ⟨hp.Vec_is_empty, _, _, _, hb.Vec_is_empty, ?_⟩
  intro A xs ids b h pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax hk hs hr h0 h1 hX hax hne
  obtain ⟨cap, q, rfl, h2, h3⟩ := Rep.vec_num hsz h
  have := vecIsEmpty_summary o prog gp fp vp ns M hb hp 8 pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax .Stack [] [] q cap xs.length hk hs hr h0 h1
    (by simpa using hX) rfl (by simpa using hax) hne (by omega) (hM _ h2) (by omega)
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at this
  have e : #[(AbstractByte.Init (if (xs.length : Int) = 0 then 1 else 0) none : AbstractByte BasicProvenance)] = (boolBytes xs.isEmpty).toArray := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [ite_eq_right (by simp only [List.length_cons]; omega)]; rfl
  rw [e] at this
  exact this

theorem vecLenTo {α : Type} {ns : VecLen.Names} {M : Int} (hb : VecLen.Body prog ns M) (hp : VecLen.Ptrs fp ns) {sz : Nat} (hsz : 0 < sz)
    (hM : LenBound sz M) (rp : Rep α) : VecLenTo o prog gp fp vp ns.Vec_len sz rp := by
  refine ⟨hp.Vec_len, _, _, _, hb.Vec_len, ?_⟩
  intro A xs ids b h pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax hk hs hr h0 h1 hX hax hne
  obtain ⟨cap, q, rfl, h2, h3⟩ := Rep.vec_num hsz h
  have := vecLen_summary o prog gp fp vp ns M hb hp 8 pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax .Stack [] [] q cap xs.length hk hs hr h0 h1
    (by simpa using hX) rfl (by simpa using hax) hne (by omega) (hM _ h2) (by omega)
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at this
  exact this

theorem VecAt.append {sz : Nat} {A : List Allocation} {b : Bytes} {kb : Nat} {ab : Int} {d : Bytes} {m : Nat} (h : VecAt sz A b kb ab d m) (L : List Allocation) :
    VecAt sz (A ++ L) b kb ab d m := by
  obtain ⟨cap, h1, h2, h3⟩ := h
  exact ⟨cap, h1, h2, h3.append L⟩

/-- A `Vec` that is not empty: its buffer, and its first element in it. -/
theorem Rep.vec_head {α : Type} {sz : Nat} {rp : Rep α} {A : List Allocation} {x : α} {xs : List α} {ids : List Nat} {b : Bytes}
    (h : Rep.vec sz 8 rp A (x :: xs) ids b) : ∃ kb ab d i, VecAt sz A b kb ab d (xs.length + 1) ∧ sz * (xs.length + 1) ≤ d.length ∧ rp A x i (d.take sz) := by
  rcases h with ⟨h, -⟩ | ⟨cap, kb, ab, d, ids', h1, h2, h3, -, rfl, h4, h5, h6, h7, h8, -, i, j, -, h9, -⟩
  · cases h
  · have h10 : sz * (xs.length + 1) ≤ sz * cap := Nat.mul_le_mul_left _ h2
    refine ⟨kb, ab, d, i, ⟨cap, rfl, h2, h1, h3, h4, ⟨by exact_mod_cast h5, h6, h7⟩, h8⟩, by omega, ?_⟩
    rwa [List.take_take, Nat.min_eq_left (by rw [List.length_cons, Nat.mul_succ]; omega)] at h9

/-- The allocations of a `Vec` are on the heap if those of its elements are. -/
theorem Rep.vec_heap {α : Type} {sz : Nat} {rp : Rep α} {A : List Allocation} {xs : List α} {ids : List Nat} {b : Bytes}
    (hx : ∀ x ∈ xs, ∀ (A : List Allocation) (ids : List Nat) (bs : Bytes), rp A x ids bs → ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap)
    (h : Rep.vec sz 8 rp A xs ids b) : ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap := by
  have hseq : ∀ (xs : List α), (∀ x ∈ xs, ∀ (A : List Allocation) (ids : List Nat) (bs : Bytes), rp A x ids bs → ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap) →
      ∀ (ids : List Nat) (d : Bytes), Rep.seq sz rp A xs ids d → ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap := by
    intro xs
    induction xs with
    | nil => rintro - ids d ⟨rfl, -⟩; simp
    | cons x xs ih =>
      rintro hx ids d ⟨-, i, j, rfl, h1, h2⟩ l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hx x List.mem_cons_self _ _ _ h1 l hl
      · exact ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) _ _ h2 l hl
  rcases h with ⟨-, rfl, -⟩ | ⟨cap, kb, ab, d, ids', -, -, -, rfl, -, h, -, -, -, -, hs⟩
  · simp
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, h, rfl⟩
    · exact hseq xs hx _ _ hs i hi

theorem vecIndex0To {ns : VecIndex.Names} {pt : Ty} {sz : Nat} (hb : VecIndex.Body prog ns pt sz 8) (hp : VecIndex.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) : VecIndex0To o prog gp fp vp ns.Vec_index sz := by
  refine ⟨hp.Vec_index, _, _, _, hb.Vec_index, ?_⟩
  rintro pre b kb ab d m ⟨cap, rfl, h2, h3⟩ hm k r raddr x0 x1 x2 acc cf callers nb ub ch out kx ax hk hs hr h0 h1 hx2 hX hax hne
  have := vecIndex_summary o prog gp fp vp ns pt sz 8 hb hp hpt hsz hsa (.inr (.inr (.inr rfl))) pre k r raddr x0 x1 x2 acc cf callers nb ub ch out kx ax .Stack
    [] [] kb ab cap m 0 d hk hs hr h0 h1 hx2 (by simpa using hX) rfl (by simpa using hax) hne h3 (by omega) (by omega) (by omega)
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero, Int.mul_zero] at this
  exact this

/-! ## `insert` and `remove` at the front -/

/-- The caller's slots are not among the heap allocations `c`, which stay as they are when the slots are written. -/
theorem slots_heap {pre : List Allocation} {c : List Nat} {es : List (RepV × Bytes)} (hH : Holds pre es c) (hh : ∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap)
    {kx r : Nat} {s : Allocation} (hX : pre[kx]? = some s) (hsk : s.kind = .Stack) {raddr : Int} {rs ra : Nat} (hr : RetSlot pre r raddr rs ra) (H R : Allocation) :
    (∀ i ∈ c, kx ≠ i ∧ r ≠ i) ∧ (∀ i ∈ c, ((pre.set kx H).set r R)[i]? = pre[i]?) ∧
      (∀ i ∈ c, ∃ a, ((pre.set kx H).set r R)[i]? = some a ∧ a.kind = .Heap) ∧ ∀ i ∈ c, i < pre.length := by
  obtain ⟨data, -, -, hr⟩ := hr.elim
  have h1 : ∀ i ∈ c, kx ≠ i ∧ r ≠ i := fun i hi =>
    ⟨(by rintro rfl; have := hh _ hi _ hX; rw [hsk] at this; cases this), (by rintro rfl; have := hh _ hi _ hr; cases this)⟩
  have h2 : ∀ i ∈ c, ((pre.set kx H).set r R)[i]? = pre[i]? := fun i hi => by
    rw [List.getElem?_set_ne (h1 i hi).2, List.getElem?_set_ne (h1 i hi).1]
  exact ⟨h1, h2, fun i hi => ⟨_, (h2 i hi).trans (List.getElem?_eq_getElem (hH.lt i hi)), hh i hi _ (List.getElem?_eq_getElem (hH.lt i hi))⟩, fun i hi => hH.lt i hi⟩

theorem moveBytes_front {d : Bytes} {sz n : Nat} (hd : sz * (n + 1) ≤ d.length) :
    (moveBytes d (sz * 0 + sz) (sz * 0) (sz * (n + 1 - 0 - 1))).take (sz * n) = (d.take (sz * (n + 1))).drop sz := by
  rw [Nat.mul_succ] at hd
  simp only [moveBytes, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, List.take_zero, List.nil_append]
  rw [List.take_left' (by rw [List.length_take, List.length_drop]; omega), List.drop_take, Nat.mul_succ, Nat.add_sub_cancel]

theorem insertBytes_front {d e : Bytes} {sz n : Nat} (he : e.length = sz) (hd : sz * (n + 1) ≤ d.length) :
    (insertBytes d (sz * 0) (sz * (n - 0)) e).take (sz * (n + 1)) = e ++ d.take (sz * n) := by
  rw [Nat.mul_succ] at hd ⊢
  simp only [insertBytes, moveBytes, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, List.drop_zero, he]
  rw [List.drop_left' (by rw [List.length_take]; omega), ← List.append_assoc, List.take_left' (by rw [List.length_append, List.length_take]; omega)]

theorem insertBytes_front_length {d e : Bytes} {sz n : Nat} (he : e.length = sz) (hd : sz * (n + 1) ≤ d.length) :
    (insertBytes d (sz * 0) (sz * (n - 0)) e).length = d.length := by
  rw [Nat.mul_succ] at hd
  simp only [insertBytes, moveBytes, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, List.drop_zero, he]
  rw [List.drop_left' (by rw [List.length_take]; omega)]
  simp only [List.length_append, List.length_take, List.length_drop, he]; omega

/-- **`Vec::<T>::remove(0)`** for elements that own memory; `hopt`: the bytes of an element are also `Some` of it, `Option<T>` having a niche. -/
theorem vecRemove0To {α : Type} {ns : VecRemoveD.Names} {pt : Ty} {M : Int} {sz : Nat} {M2 : Int} {t0 : Int} {ts : List (Nat × IntType × Int)}
    {dd : Discriminator} {u0 u1 : Int} {de : Discriminator} {cs : List ((Int × Int) × Discriminator)}
    (hb : VecRemoveD.Body prog ns pt sz t0 [(0, pt)] ts dd u0 u1 de cs M sz 8 M2) (hp : VecRemoveD.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz)
    (hsz2 : sz ≤ I64_MAX) (hsa : sz % 8 = 0) (hM : LenBound sz M) (hM2 : LenBound sz M2) {rp : Rep α} (hE : ElemRep pt sz rp)
    (hopt : ∀ A x ids bs, rp A x ids bs → TagIs 0 ⟨.Unsigned, 8⟩ dd (((u0, u1), de) :: cs) 1 bs ∧
      ∃ v, TypedBytes pt v bs ∧ TypedBytes (tryRemoveTy sz 8 t0 [(0, pt)] ts dd u0 u1 de cs) (.Variant 1 (.Tuple [v])) bs) :
    VecRemove0To o prog gp fp vp ns.Vec_remove pt sz rp := by
  refine ⟨hp.Vec_remove, _, _, _, hb.Vec_remove, ?_⟩
  intro x xs pre c b hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out kx ax hk hs hr h0 h1 hx2 hX hax hne
  have hsl := fun H R => slots_heap hH hh hX rfl hs H R
  obtain ⟨ids, _, rfl, -, hv, rfl⟩ := hH
  rcases hv with ⟨h, -⟩ | ⟨cap, kb, ab, d, ids', c1, c2, c3, rfl, hbe, c4, c5, c6, c7, c8, -, i, j, rfl, hx, hxs⟩
  · cases h
  dsimp only at hbe; subst hbe
  rw [List.length_cons] at hx hxs c2
  have hcm : sz * (xs.length + 1) ≤ sz * cap := Nat.mul_le_mul_left _ c2
  have hm : sz * (xs.length + 1) = sz * xs.length + sz := Nat.mul_succ _ _
  rw [List.take_take, Nat.min_eq_left (by omega)] at hx
  obtain ⟨htag, v, t1, t2⟩ := hopt _ _ _ _ hx
  have hkb : kb ∈ kb :: (i ++ j) ++ [] := by simp
  have ez : (d.drop (sz * 0)).take sz = d.take sz := by rw [Nat.mul_zero, List.drop_zero]
  have := vecRemoveD_summary o prog gp fp vp ns pt M sz M2 sz t0 0 ts dd u0 u1 de cs hb hp hpt hsz (by omega) hsz2 hsa rfl hsa v (d.take sz)
    (by rw [List.length_take]; omega) htag pre k r raddr x0 x1 x2 acc cf callers nb ub ch out kx ax .Stack [] [] kb ab cap (xs.length + 1) 0 0 d hk hs hr h0 h1 hx2 rfl
    (.of_all fun A => by rw [ez]; exact t1.at A) (by rw [ez, List.drop_zero, List.take_take, Nat.min_self]) (.of_all fun A => t2.at A)
    (by simpa [vecPtr] using hX) rfl (by simpa using hax) hne ((hsl ⟨#[], 0, 1, .Stack, true, ()⟩ ⟨#[], 0, 1, .Stack, true, ()⟩).1 kb hkb).1 ⟨c1, c3, c4, ⟨by exact_mod_cast c5, c6, c7⟩, c8⟩ c2 (Nat.succ_pos _)
    (hM _ (by omega)) (hM2 _ (by omega))
  rw [ez] at this
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero, List.nil_append, List.append_nil] at this
  refine Reaches.mono this ?_ fun _ _ h => h
  rintro m ⟨J, acc', ch', hJ, rfl⟩
  have en : ((xs.length + 1 : Nat) : Int) - 1 = (xs.length : Nat) := by omega
  rw [en]
  obtain ⟨s1, s2, s3, s4⟩ := hsl ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) (xs.length : Nat)).toArray, ax, 8, .Stack, true, ()⟩ ⟨(d.take sz).toArray, raddr, 8, .Stack, true, ()⟩
  rw [List.set_comm _ _ (s1 kb hkb).1.symm, List.set_comm _ _ (s1 kb hkb).2.symm]
  refine ⟨d.take sz, vecHdr cap (vecPtr 8 (some (kb, ab))) (xs.length : Nat), _, _, acc', ch', rfl, ?_, rfl⟩
  have hNs := hN
  rw [List.append_nil, List.nodup_cons] at hNs
  have hK : ∀ (K : Allocation) (l : Nat), l ∈ i ++ j → ((((pre.set kx _).set r _).set kb K) ++ J)[l]? = pre[l]? := fun K l hl => by
    rw [List.getElem?_append_left (by simpa using s4 l (by simp at hl ⊢; exact .inr hl)), List.getElem?_set_ne (by rintro rfl; exact hNs.1 hl)]
    exact s2 l (by simp at hl ⊢; exact .inr hl)
  refine LeftOwn.write (p := i ++ (kb :: j ++ [])) rfl s3 hN hkb hJ ?_ ⟨i, _, rfl, .of_good hE.good _, ?_, kb :: j, [], rfl, .of_good (Rep.vec_good hE.good) _, ?_, rfl⟩
  · rw [List.append_nil, List.append_nil]; exact List.perm_middle
  · exact hE.good.local_ _ _ _ _ _ (fun l hl => hK _ l (List.mem_append_left _ hl)) hx
  · refine .inr ⟨cap, kb, ab, moveBytes d (sz * 0 + sz) (sz * 0) (sz * (xs.length + 1 - 0 - 1)), j, c1, by omega, c3, rfl, rfl, ?_, c5, c6, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa using s4 kb hkb), List.getElem?_set_self (by simpa using s4 kb hkb)]
    · rw [moveBytes_length (by rw [Nat.mul_zero, c8, show xs.length + 1 - 0 - 1 = xs.length by omega]; omega) (by rw [Nat.mul_zero, c8, show xs.length + 1 - 0 - 1 = xs.length by omega]; omega)]
      exact c7
    · rw [moveBytes_length (by rw [Nat.mul_zero, c8, show xs.length + 1 - 0 - 1 = xs.length by omega]; omega) (by rw [Nat.mul_zero, c8, show xs.length + 1 - 0 - 1 = xs.length by omega]; omega)]
      exact c8
    · rw [moveBytes_front (by omega)]
      exact (Rep.seq_good hE.good).local_ _ _ _ _ _ (fun l hl => hK _ l (List.mem_append_right _ hl)) hxs

/-- The elements after an insertion at the front. -/
theorem seq_insert_front {α : Type} {sz : Nat} {rp : Rep α} {A : List Allocation} {x : α} {xs : List α} {i j : List Nat} {d e : Bytes} (he : e.length = sz)
    (hd : sz * (xs.length + 1) ≤ d.length) (hx : rp A x i e) (hxs : Rep.seq sz rp A xs j (d.take (sz * xs.length))) :
    Rep.seq sz rp A (x :: xs) (i ++ j) ((insertBytes d (sz * 0) (sz * (xs.length - 0)) e).take (sz * (x :: xs).length)) := by
  rw [List.length_cons, insertBytes_front he hd]
  refine ⟨by rw [List.length_append]; omega, i, j, rfl, ?_, ?_⟩
  · rw [List.take_left' he]; exact hx
  · rw [List.drop_left' he]; exact hxs

/-- **`Vec::<T>::insert(0, x)`** for elements that own memory, with spare capacity or into a full buffer, which grows. -/
theorem vecInsert0To {α : Type} {ns : VecInsertD.Names} {pt : Ty} {sz : Nat} {M M2 : Int} (hb : VecInsertD.Body prog ns pt sz M sz 8 M2) (hp : VecInsertD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsz2 : sz ≤ I64_MAX) (hsa : sz % 8 = 0) (hM : LenBound sz M) (hM2 : LenBound sz M2) {rp : Rep α}
    (hE : ElemRep pt sz rp) : VecInsert0To o prog gp fp vp ns.Vec_insert pt sz rp := by
  refine ⟨hp.Vec_insert, _, _, _, hb.Vec_insert, ?_⟩
  intro x xs hgr pre c b eb hH hN hh k r raddr x0 x1 x2 x3 acc cf callers nb ub ch out kx ax hk hs hr h0 h1 hx2 h3 hX hax hne
  have hsl := fun H R => slots_heap hH hh hX rfl hs H R
  obtain ⟨ids, _, rfl, -, hv, i, _, rfl, -, hx, rfl⟩ := hH
  obtain ⟨cap, p, d, j, c1, hB, hbe, rfl, hxs⟩ := Rep.vec_iff.mp hv
  dsimp only at hbe hx; subst hbe
  rw [List.append_nil] at *
  have he := hE.len _ _ _ _ hx
  obtain ⟨v, hty⟩ := hE.typed _ _ _ _ hx
  have hdl := hB.length
  have hcm : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left _ c1
  have hcs := hB.le
  have hm : sz * (xs.length + 1) = sz * xs.length + sz := Nat.mul_succ _ _
  rcases Nat.lt_or_ge xs.length cap with hlt | hge
  · -- spare capacity
    have hcm' : sz * (xs.length + 1) ≤ sz * cap := Nat.mul_le_mul_left _ hlt
    rcases p with _ | ⟨kb, ab⟩
    · have := hB.1; omega
    have hkb : kb ∈ (Option.map (·.1) (some (kb, ab))).toList ++ j ++ i := by simp
    have := vecInsertD_summary o prog gp fp vp ns pt sz M M2 hb hp hpt hsz hsz2 v eb he hsa pre k r raddr x0 x1 x2 x3 acc cf callers nb ub ch out kx ax .Stack [] [] kb ab cap
      xs.length 0 0 d hk hs hr h0 h1 hx2 h3 rfl (.of_all fun A => hty.at A) (by simpa using hX) rfl (by simpa using hax) hne
      ((hsl ⟨#[], 0, 1, .Stack, true, ()⟩ ⟨#[], 0, 1, .Stack, true, ()⟩).1 kb hkb).1 hB hlt (Nat.zero_le _) (hM _ (by omega)) (hM2 _ (by omega))
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero, List.nil_append, List.append_nil] at this
    refine Reaches.mono this ?_ fun _ _ h => h
    rintro m ⟨J, acc', ch', hJ, rfl⟩
    obtain ⟨s1, s2, s3, s4⟩ := hsl ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) ((xs.length : Int) + 1)).toArray, ax, 8, .Stack, true, ()⟩ ⟨([] : Bytes).toArray, raddr, 1, .Stack, true, ()⟩
    rw [List.set_comm _ _ (s1 kb hkb).1.symm, List.set_comm _ _ (s1 kb hkb).2.symm]
    refine ⟨[], vecHdr cap (vecPtr 8 (some (kb, ab))) ((xs.length : Int) + 1), _, _, acc', ch', ⟨rfl, rfl⟩, ?_, rfl⟩
    have hNs : kb ∉ j ++ i := by
      have := hN; simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.nodup_cons] at this; exact this.1
    have hK : ∀ (K : Allocation) (l : Nat), l ∈ j ++ i → ((((pre.set kx _).set r _).set kb K) ++ J)[l]? = pre[l]? := fun K l hl => by
      have hl' : l ∈ (Option.map (·.1) (some (kb, ab))).toList ++ j ++ i := by simp at hl ⊢; exact .inr hl
      rw [List.getElem?_append_left (by simpa using s4 l hl'), List.getElem?_set_ne (by rintro rfl; exact hNs hl)]
      exact s2 l hl'
    refine LeftOwn.write (p := kb :: (i ++ j) ++ []) rfl s3 hN hkb hJ ?_ ⟨_, [], rfl, .of_good (Rep.vec_good hE.good) _, ?_, rfl⟩
    · simp only [List.append_nil, Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
      exact (List.perm_append_comm).cons _
    · refine .inr ⟨cap, kb, ab, insertBytes d (sz * 0) (sz * (xs.length - 0)) eb, i ++ j, by omega, hlt, hcs, rfl, by simp [vecPtr], ?_, by exact_mod_cast hB.2.2.2.1.1, hB.2.2.2.1.2.1, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simpa using s4 kb hkb), List.getElem?_set_self (by simpa using s4 kb hkb)]
      · rw [insertBytes_front_length he (by omega)]; exact hB.2.2.2.1.2.2
      · rw [insertBytes_front_length he (by omega)]; exact hdl
      · exact seq_insert_front he (by omega) (hE.good.local_ _ _ _ _ _ (fun l hl => hK _ l (List.mem_append_right _ hl)) hx)
          ((Rep.seq_good hE.good).local_ _ _ _ _ _ (fun l hl => hK _ l (List.mem_append_left _ hl)) hxs)
  · -- a full buffer
    obtain rfl : cap = xs.length := by omega
    have hq : ∀ kb ab, p = some (kb, ab) → kb ∈ (p.map (·.1)).toList ++ j ++ i := by rintro kb ab rfl; simp
    have := vecInsertD_grow_summary o prog gp fp vp ns pt sz M M2 hb hp hpt hsz hsz2 v eb he hsa pre k r raddr x0 x1 x2 x3 acc cf callers nb ub ch out kx ax .Stack [] [] p
      xs.length d 0 0 hk hs hr h0 h1 hx2 h3 rfl (.of_all fun A => hty.at A) (by simpa using hX) rfl (by simpa using hax) hne
      (fun kb ab h => ((hsl ⟨#[], 0, 1, .Stack, true, ()⟩ ⟨#[], 0, 1, .Stack, true, ()⟩).1 kb (hq kb ab h)).1) hB hgr (Nat.zero_le _) (hM _ (by omega)) (hM2 _ (by omega))
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero, List.nil_append, List.append_nil] at this
    refine Reaches.mono this ?_ fun _ _ h => h
    rintro m ⟨kn, an, hkn, ⟨a1, a2, a3, -⟩, J, acc', ch', hJ, hpost, rfl⟩
    -- the new capacity as a natural number
    obtain ⟨C, hC⟩ : ∃ C : Nat, growCap sz xs.length ((xs.length : Int) + 1) = C := ⟨_, (Int.toNat_of_nonneg (by unfold growCap; omega)).symm⟩
    have hC1 : xs.length + 1 ≤ C := by have : (xs.length : Int) + 1 ≤ growCap sz xs.length ((xs.length : Int) + 1) := by unfold growCap; omega
                                       omega
    rw [hC] at hpost hgr a3 ⊢
    have eC : ((sz : Int) * (C : Int)).toNat = sz * C := by rw [← Nat.cast_mul]; exact Int.toNat_natCast _
    rw [eC] at hpost
    rw [← Nat.cast_mul] at hgr a3
    have hCm : sz * (xs.length + 1) ≤ sz * C := Nat.mul_le_mul_left _ hC1
    generalize hD : d ++ List.replicate (sz * C - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance) = D at hpost
    have hDl : D.length = sz * C := by rw [← hD, List.length_append, List.length_replicate]; omega
    have hDt : D.take (sz * xs.length) = d.take (sz * xs.length) := by rw [← hD, List.take_append_of_le_length (by omega)]
    obtain ⟨s1, s2, s3, s4⟩ := hsl ⟨(vecHdr C (ptrBytes kn an) ((xs.length : Int) + 1)).toArray, ax, 8, .Stack, true, ()⟩ ⟨([] : Bytes).toArray, raddr, 1, .Stack, true, ()⟩
    refine ⟨[], vecHdr C (ptrBytes kn an) ((xs.length : Int) + 1), _, _, acc', ch', ⟨rfl, rfl⟩, ?_, rfl⟩
    -- the memory but for the old buffer
    have hM0 : ∀ l, (∀ kb ab, p = some (kb, ab) → l ≠ kb) →
        (((vecFree pre 8 p d).set kx ⟨(vecHdr C (ptrBytes kn an) ((xs.length : Int) + 1)).toArray, ax, 8, .Stack, true, ()⟩).set r ⟨([] : Bytes).toArray, raddr, 1, .Stack, true, ()⟩)[l]? =
        ((pre.set kx ⟨(vecHdr C (ptrBytes kn an) ((xs.length : Int) + 1)).toArray, ax, 8, .Stack, true, ()⟩).set r ⟨([] : Bytes).toArray, raddr, 1, .Stack, true, ()⟩)[l]? := by
      intro l hl
      rcases p with _ | ⟨kb, ab⟩
      · rfl
      · have hkb := hq kb ab rfl
        show (((pre.set kb _).set kx _).set r _)[l]? = _
        rw [List.set_comm _ _ (s1 kb hkb).1.symm, List.set_comm _ _ (s1 kb hkb).2.symm, List.getElem?_set_ne (hl kb ab rfl).symm]
    have hNj : ∀ l ∈ j ++ i, ∀ kb ab, p = some (kb, ab) → l ≠ kb := by
      rintro l hl kb ab rfl rfl
      have := hN; simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.nodup_cons] at this
      exact this.1 hl
    have hin : ∀ l ∈ j ++ i, l ∈ (p.map (·.1)).toList ++ j ++ i := fun l hl => by rw [List.append_assoc]; exact List.mem_append_right _ hl
    have hK : ∀ l ∈ j ++ i, (((vecFree pre 8 p d).set kx ⟨(vecHdr C (ptrBytes kn an) ((xs.length : Int) + 1)).toArray, ax, 8, .Stack, true, ()⟩).set r
        ⟨([] : Bytes).toArray, raddr, 1, .Stack, true, ()⟩ ++ J)[l]? = pre[l]? := fun l hl => by
      rw [List.getElem?_append_left (by simpa using s4 l (hin l hl)), hM0 l (hNj l hl)]
      exact s2 l (hin l hl)
    have hNi : (i ++ j).Nodup := by
      rw [List.append_assoc] at hN
      exact List.perm_append_comm.nodup_iff.mp (List.nodup_append.mp hN).2.1
    refine LeftOwn.of_parts (ks := [kn]) (p := kn :: (i ++ j) ++ []) (by simp) (fun l hl => hM0 l fun kb ab h e => hl (e ▸ hq kb ab h)) (fun l hl => ?_) (by simpa using hJ)
      (by simp) (fun l hl a ha => ?_) ?_ (fun l hl => ?_) ⟨_, [], rfl, .of_good (Rep.vec_good hE.good) _, ?_, rfl⟩
    · by_cases hlk : l ∈ j ++ i
      · obtain ⟨a, e1, e2⟩ := s3 l hl
        refine ⟨a, (hM0 l (hNj l hlk)).trans e1, e2, fun _ => ?_⟩
        simp only [List.mem_append] at hlk
        simp only [List.append_nil, List.mem_cons, List.mem_append]; tauto
      · rcases p with _ | ⟨kb, ab⟩
        · exact absurd (by simpa using hl) hlk
        · obtain rfl : l = kb := by
            simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons] at hl
            exact hl.resolve_right hlk
          refine ⟨⟨d.toArray, ab, 8, .Heap, false, ()⟩, ?_, rfl, fun h => by cases h⟩
          show (((pre.set l _).set kx _).set r _)[l]? = _
          rw [List.getElem?_set_ne (s1 l hl).2, List.getElem?_set_ne (s1 l hl).1, List.getElem?_set_self (s4 l hl)]
    · obtain rfl := List.mem_singleton.mp hl
      rw [hpost] at ha; cases ha; rfl
    · rw [List.append_nil, List.nodup_cons]
      refine ⟨fun h => ?_, hNi⟩
      have := s4 kn (hin kn (List.perm_append_comm.mem_iff.mp h)); omega
    · rw [List.append_nil, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact .inr ⟨by simp, by simpa [hk] using hkn⟩
      · exact .inl (hin l (List.perm_append_comm.mem_iff.mp hl))
    · refine .inr ⟨C, kn, an, insertBytes D (sz * 0) (sz * (xs.length - 0)) eb, i ++ j, by omega, hC1, by omega, rfl, by simp, hpost, a1, a2, ?_, ?_, ?_⟩
      · rw [insertBytes_front_length he (by omega), hDl]; exact_mod_cast a3
      · rw [insertBytes_front_length he (by omega), hDl]
      · exact seq_insert_front he (by omega) (hE.good.local_ _ _ _ _ _ (fun l hl => hK l (List.mem_append_right _ hl)) hx)
          (by rw [hDt]; exact (Rep.seq_good hE.good).local_ _ _ _ _ _ (fun l hl => hK l (List.mem_append_left _ hl)) hxs)

/-- A buffer of one element, which `box_assume_init_into_vec_unsafe` makes a `Vec`: `vec![x]`. -/
theorem Own.vecOne {α : Type} {sz : Nat} (hsz2 : sz ≤ I64_MAX) {rp : Rep α} (hg : rp.Good) {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {k : Nat}
    {a : Int} {d : Bytes} {x : α} (ha : BoxAddr a sz) (hd : d.length = sz) (h : Own c pre X ((HeapCell k a d, []) :: (fun A => rp A x, d) :: es)) :
    Own c pre X ((fun A => Rep.vec sz 8 rp A [x], vecHdr 1 (ptrBytes k a) 1) :: es) :=
  h.of_holds fun S hS => by
    obtain ⟨_, _, rfl, -, ⟨rfl, hk⟩, i, j, rfl, -, hx, hj⟩ := hS
    obtain ⟨a1, a2, a3⟩ := ha
    refine ⟨k :: (i ++ []) ++ j, by simp, k :: (i ++ []), j, rfl, .of_good (Rep.vec_good hg) _, .inr ⟨1, k, a, d, i ++ [], by omega, by simp, ?_, rfl, by simp, hk,
      a1, a2, ?_, by rw [Nat.mul_one]; exact hd, ?_⟩, hj⟩
    · simp only [Nat.mul_one]; omega
    · rw [hd]; exact a3
    · exact ⟨by simp [hd], i, [], rfl, by simpa only [List.length_singleton, Nat.mul_one, List.take_of_length_le (Nat.le_of_eq hd)] using hx, by simp [Rep.seq]⟩

end MiniRust.Library
