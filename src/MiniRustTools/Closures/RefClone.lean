import MiniRustTools.Calls.Basic
import MiniRustTools.Calls.Lookup
import MiniRustTools.Closures.RefCall
import MiniRustTools.Types.SliceRef

/-!
# `Clone::clone` of a value that owns memory

`RefCloneTo`: a function of one reference, `n`, that returns a new value with the same representation `r` (a `Rep`,
`MiniRustEntry/Layout/Basic.lean`) in new heap allocations; the memory of its caller does not change. `<T as Clone>::clone` is such a
function for a type that owns memory; `Vec<T>::clone` takes it as a hypothesis for each element and is one itself, so a
recursive type (`struct Node { c: Vec<Node> }`) is proved by induction on its value. `RefCallTo` (`MiniRustTools/Closures/RefCall.lean`) is the
version for values without memory.
-/

namespace MiniRust

/-- **The function `n`, called on a reference to a value `v` that `r` represents (`sz` bytes aligned to `al`), returns a
new representation of `v`**: bytes of the type `rt` whose footprint `ids'` consists of new allocations, each listed once;
every other allocation that the call made is dead. The memory of the caller is unchanged. -/
def RefCloneTo {α : Type} (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (rt : Ty) (sz al : Nat) (r : Rep α) (v : α) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn rt (sharedRefTy sz al) ls bl st ∧ FnIn prog n f ∧
  ∀ (pre : List Allocation) (k rr : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (dl pl dr : Bytes) (ids : List Nat),
    pre.length = k → RetSlot pre rr raddr sz al → LocalAddr raddr al sz → LocalAddr x0 al sz → LocalAddr x1 8 8 →
    pre[kx]? = some ⟨(dl ++ pl ++ dr).toArray, ax, ab, kd, true, ()⟩ → (ax + dl.length) % al = 0 →
    LocalAddr ax 1 (dl.length + pl.length + dr.length) → kx ≠ rr →
    r pre v ids pl → pl.length = sz → rr ∉ ids →
    Reaches o (fun m => ∃ (ids' : List Nat) (res : Bytes), (∀ i ∈ ids', k ≤ i) ∧ ids'.Nodup ∧ res.length = sz ∧
        CallExitH prog gp fp vp pre rr raddr al res.toArray ids' (fun A => r A v ids' res) cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate sz .Uninit, x0, al, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 f st k x0 x1 nb ub rr raddr :: cf :: callers) out c)

/-- A function without memory of its own (`RefCallTo`: `i64::clone`, …) as a `RefCloneTo`, for a representation without a
footprint. -/
theorem RefCallTo.cloneTo {α : Type} {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {rt : Ty} {sz al : Nat} {p : α → Bytes → Prop} {v : α}
    (hu : ∀ b b', p v b → p v b' → b = b') {pl : Bytes} (hv : p v pl) (hl : pl.length = sz)
    (h : RefCallTo o prog gp fp vp n sz al rt sz al pl pl) :
    RefCloneTo o prog gp fp vp n rt sz al (Rep.pure p) v := by
  obtain ⟨h1, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨h1, f, ls, bl, st, hf, hn, ?_⟩
  rintro pre k rr raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl pl' dr ids e1 e2 e3 e4 e5 e6 e7 e8 e9 ⟨rfl, hp⟩ - -
  obtain rfl := hu _ _ hv hp
  refine (H pre k rr raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr e1 e2 e3 e4 e5 e6 e7 e8 e9).mono ?_
    fun _ _ h => h
  rintro m ⟨junk, acc', ch, hj, hm⟩
  exact ⟨[], pl, by simp, .nil, hl, junk, acc', ch, .of_dead hj, ⟨rfl, hv⟩, hm⟩

namespace Rep

/-- Element `i` of a sequence: its own bytes, its footprint a part of the sequence's. -/
theorem seq_get {α : Type} {esize : Nat} {r : Rep α} {a : List Allocation} {x : α} :
    ∀ {xs : List α} {ids : List Nat} {bs : Bytes} {i : Nat}, seq esize r a xs ids bs → xs[i]? = some x →
      ∃ ids', (∀ j ∈ ids', j ∈ ids) ∧ r a x ids' ((bs.drop (esize * i)).take esize)
  | _ :: _, _, _, 0, ⟨_, i₁, i₂, rfl, hx, _⟩, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    exact ⟨i₁, fun j hj => List.mem_append_left _ hj, by simpa using hx⟩
  | _ :: xs, _, _, i + 1, ⟨_, i₁, i₂, rfl, _, hs⟩, e => by
    obtain ⟨ids', h1, h2⟩ := seq_get (i := i) hs (by simpa using e)
    refine ⟨ids', fun j hj => List.mem_append_right _ (h1 j hj), ?_⟩
    rw [List.drop_drop] at h2
    rwa [Nat.mul_succ, Nat.add_comm]
  | [], _, _, _, _, e => by simp at e

end Rep

/-! ## The memory of a function that calls such clones in a loop -/

/-- **What a call may leave in its new allocations** (indices from `k` on), but for the slots `S` that are still in use:
dead stack allocations, and heap allocations whose index is in `ids`. `CallJunk` is the case `S = []`. -/
def NewBut (k : Nat) (S ids : List Nat) (A : List Allocation) : Prop :=
  ∀ i a, k ≤ i → i ∉ S → A[i]? = some a → (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ i ∈ ids)

namespace NewBut

theorem callJunk {k : Nat} {ids : List Nat} {p J : List Allocation} (hp : p.length = k) (h : NewBut k [] ids (p ++ J)) :
    CallJunk k ids J := by
  intro j a hj
  exact h (k + j) a (by omega) List.not_mem_nil (by rw [List.getElem?_append_right (by omega)]; simpa [← hp] using hj)

theorem mono {k : Nat} {S S' ids ids' : List Nat} {A : List Allocation} (hS : ∀ i ∈ S, i ∈ S') (hi : ∀ i ∈ ids, i ∈ ids')
    (h : NewBut k S ids A) : NewBut k S' ids' A := fun i a h1 h2 h3 =>
  (h i a h1 (fun h4 => h2 (hS i h4)) h3).imp id fun h => ⟨h.1, hi i h.2⟩

/-- A slot dies. -/
theorem set_dead {k : Nat} {S ids : List Nat} {A : List Allocation} {i : Nat} {a : Allocation}
    (ha : a.live = false ∧ a.kind = .Stack) (h : NewBut k (i :: S) ids A) : NewBut k S ids (A.set i a) := by
  intro j b hj hS hb
  by_cases hij : i = j
  · subst hij
    have hl : i < A.length := by simpa using (List.getElem?_eq_some_iff.mp hb).1
    rw [List.getElem?_set_self hl] at hb
    cases hb; exact .inl ha
  · rw [List.getElem?_set_ne hij] at hb
    exact h j b hj (by simp only [List.mem_cons, not_or]; exact ⟨fun h => hij h.symm, hS⟩) hb

/-- A slot in use, or a heap allocation of `ids`, or an allocation of the caller, is written. -/
theorem set_live {k : Nat} {S ids : List Nat} {A : List Allocation} {i : Nat} {a : Allocation}
    (hi : i ∈ S ∨ i < k ∨ (a.kind = .Heap ∧ i ∈ ids)) (h : NewBut k S ids A) : NewBut k S ids (A.set i a) := by
  intro j b hj hS hb
  by_cases hij : i = j
  · subst hij
    have hl : i < A.length := by simpa using (List.getElem?_eq_some_iff.mp hb).1
    rw [List.getElem?_set_self hl] at hb
    cases hb
    rcases hi with hi | hi | hi
    · exact absurd hi hS
    · omega
    · exact .inr hi
  · rw [List.getElem?_set_ne hij] at hb
    exact h j b hj hS hb

theorem append {k : Nat} {S ids ids' : List Nat} {A J : List Allocation} (hJ : CallJunk A.length ids' J)
    (h : NewBut k S ids A) : NewBut k S (ids ++ ids') (A ++ J) := by
  intro i a h1 h2 h3
  rw [List.getElem?_append] at h3
  split at h3
  · exact (h i a h1 h2 h3).imp id fun h => ⟨h.1, List.mem_append_left _ h.2⟩
  · refine (hJ _ a h3).imp id fun h => ⟨h.1, List.mem_append_right _ ?_⟩
    rw [show i = A.length + (i - A.length) by omega]; exact h.2

theorem append_dead {k : Nat} {S ids : List Nat} {A J : List Allocation} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack)
    (h : NewBut k S ids A) : NewBut k S ids (A ++ J) := by
  simpa using h.append (ids' := []) (.of_dead hJ)

end NewBut


/-- The allocations `L` at the indices from `n` on: each is one of the slots `S` in use, dead, or a heap allocation of `ids`. -/
def NewIn (n : Nat) (S ids : List Nat) (L : List Allocation) : Prop :=
  ∀ j a, L[j]? = some a → n + j ∈ S ∨ (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ n + j ∈ ids)

namespace NewIn

theorem nil (n : Nat) (S ids : List Nat) : NewIn n S ids [] := by
  intro j a h; simp at h

theorem cons_iff {n : Nat} {S ids : List Nat} {a : Allocation} {L : List Allocation} :
    NewIn n S ids (a :: L) ↔
      (n ∈ S ∨ (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ n ∈ ids)) ∧ NewIn (n + 1) S ids L := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 a rfl, fun j b hb => ?_⟩
    have := h (j + 1) b (by simpa using hb)
    rwa [show n + (j + 1) = n + 1 + j by omega] at this
  · rintro ⟨h0, h⟩ j b hb
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; simpa using h0
    | succ j =>
      have := h j b (by simpa using hb)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

theorem append_iff {n : Nat} {S ids : List Nat} {l₁ l₂ : List Allocation} :
    NewIn n S ids (l₁ ++ l₂) ↔ NewIn n S ids l₁ ∧ NewIn (n + l₁.length) S ids l₂ := by
  constructor
  · intro h
    refine ⟨fun j a ha => h j a ?_, fun j a ha => ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha
    · have := h (l₁.length + j) a (by rw [List.getElem?_append_right (by omega)]; simpa using ha)
      rwa [← Nat.add_assoc] at this
  · rintro ⟨h₁, h₂⟩ j a ha
    by_cases hj : j < l₁.length
    · rw [List.getElem?_append_left hj] at ha; exact h₁ j a ha
    · rw [List.getElem?_append_right (by omega)] at ha
      have := h₂ (j - l₁.length) a ha
      rwa [show n + l₁.length + (j - l₁.length) = n + j by omega] at this

theorem of_dead {n : Nat} {S ids : List Nat} {L : List Allocation} (h : ∀ a ∈ L, a.live = false ∧ a.kind = .Stack) :
    NewIn n S ids L := fun _ a ha => .inr (.inl (h a (List.mem_of_getElem? ha)))

theorem of_callJunk {n m : Nat} {S ids ids' : List Nat} {L : List Allocation} (h : CallJunk n ids' L) (e : n = m)
    (hi : ∀ i ∈ ids', i ∈ ids) : NewIn m S ids L := by
  subst e; exact fun j a ha => (h j a ha).elim (fun h => .inr (.inl h)) fun h => .inr (.inr ⟨h.1, hi _ h.2⟩)

end NewIn

/-- Behind allocations that satisfy the condition. -/
theorem NewBut.append_in {k : Nat} {S ids : List Nat} {A L : List Allocation} (h : NewBut k S ids A)
    (hL : NewIn A.length S ids L) : NewBut k S ids (A ++ L) := by
  intro i a h1 h2 h3
  rw [List.getElem?_append] at h3
  split at h3
  · exact h i a h1 h2 h3
  · have h4 := hL _ a h3
    rw [show A.length + (i - A.length) = i by omega] at h4
    exact h4.resolve_left h2

/-- The caller's allocations themselves. -/
theorem NewBut.pre {k : Nat} {S ids : List Nat} {A : List Allocation} (hk : A.length = k) : NewBut k S ids A := by
  intro i a h1 _ h3
  have := (List.getElem?_eq_some_iff.mp h3).1
  omega

/-- The elements of a slice from `j` on. -/
theorem SliceRef.drop {sz al : Nat} {A : List Allocation} {n k : Nat} {a : Int} (hsa : sz % al = 0) {j : Nat} (hj : j ≤ n) :
    SliceRef sz al A n (some (k, a)) → SliceRef sz al A (n - j) (some (k, a + (sz * j : Nat))) := by
  rintro ⟨sa, als, kd, sl, S, sr, h, h1, h2, h3, h4, h5⟩
  have e : sz * (n - j) = sz * n - sz * j := Nat.mul_sub ..
  have e1 : sz * j ≤ sz * n := Nat.mul_le_mul_left _ hj
  have e2 : sz * j % al = 0 := by rw [Nat.mul_mod, hsa]; simp
  have e3 : ((sz * j : Nat) : Int) % al = 0 := by exact_mod_cast e2
  have l1 : (S.take (sz * j)).length = sz * j := by rw [List.length_take]; omega
  have l2 : (S.drop (sz * j)).length = sz * n - sz * j := by rw [List.length_drop]; omega
  refine ⟨sa, als, kd, sl ++ S.take (sz * j), S.drop (sz * j), sr, ?_, by omega, ?_, ?_, ?_, by omega⟩
  · rw [h]; simp only [List.append_assoc]; rw [← List.append_assoc (S.take _), List.take_append_drop]
  · rw [List.length_append, l1]; push_cast; omega
  · rw [Int.add_emod, h3, e3]; simp
  · obtain ⟨b1, b2, b3⟩ := h4
    refine ⟨b1, b2, ?_⟩
    rw [List.length_append, l1, l2]; push_cast; push_cast at b3; omega

namespace Rep

/-- Element `j` after the first `j`: the sequence of the first `j + 1`. -/
theorem seq_take_succ {α : Type} {esize : Nat} {r : Rep α} {a : List Allocation} {xs : List α} {x : α} {j : Nat} {i₁ i₂ : List Nat}
    {bs eb : Bytes} (hx : xs[j]? = some x) (h : seq esize r a (xs.take j) i₁ bs) (hy : r a x i₂ eb) (he : eb.length = esize) :
    seq esize r a (xs.take (j + 1)) (i₁ ++ i₂) (bs ++ eb) := by
  rw [List.take_add_one, hx]
  exact seq_append hy he h

end Rep

/-- `minirust_new_but S h`: the condition `NewBut k (S …) ids A` over the function's own writes, from `h`, the condition before them; `S` is the
definition that lists the function's slots in use. The allocations are walked from the outside in (`++`, `set`), then each of the new ones is a
slot of `S`, dead, or on the heap among `ids`. -/
macro "minirust_new_but " S:ident ppSpace h:term:max : tactic => `(tactic| (
      repeat first
        | with_reducible refine NewBut.append_in ?_ ?_
        | (with_reducible refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [$S:ident] <;> fail)))
        | (with_reducible refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_
           (on_goal 1 => (first | rfl | assumption))
           (on_goal 1 => (first | assumption | (refine List.mem_cons_of_mem _ ?_; assumption) | (simp <;> fail))))
        | (with_reducible refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (with_reducible refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (with_reducible refine NewBut.mono ?_ ?_ $h
           (on_goal 1 => (simp [$S:ident] <;> fail))
           (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi ⊢; revert hi; clear * -; tauto))))
      all_goals
        try simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
        repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [$S:ident, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [$S:ident, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)
        | (refine NewIn.of_callJunk (by assumption) ?_ ?_
           · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
           · intro i hi; simp [hi])))

namespace Rules.NewBuffer

set_option hygiene false in
/-- For `open scoped MiniRust.Rules.NewBuffer`: a callee's `Vec`, whose buffer is a new block among the allocations of the call that made it.
`hcb`, if there is such a hypothesis, gives its capacity. -/
scoped macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine ⟨by omega, by omega, ?_, (by first | assumption | (rw [hcb]; assumption) | exact ⟨by omega, by omega, by omega⟩), by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      first | done | assumption))

end Rules.NewBuffer

end MiniRust
