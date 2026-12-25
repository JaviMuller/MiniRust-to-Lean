import MiniRustEntry.Layout.Basic
import MiniRustTools.Types.ElemAlign
import MiniRustTools.Calls.Basic

/-!
# The memory of a `Vec<T>`, for every element type `T`

An element type is described by its size `sz` and its alignment `al` (`ElemAlign`), and where a value of it
is validated or moved, by its type and the bytes of the value (`TypedAt`, `MiniRustTools/Types/TypedAt.lean`). A `Vec<T>`
is its 24-byte header (`vecHdr cap pb n`: capacity, the pointer's bytes, length) and its buffer, described by
`VecBuf sz al A cap p d`: the pointer `p` is `none` for a `Vec` that never allocated (capacity 0, the dangling
pointer `al`), `some (k, a)` for the heap allocation `k` at address `a`, of `sz * cap` bytes `d`, the elements
in its first `sz * n` bytes and anything in the spare capacity.

This is the layout the entry lemma gives for a `Vec` parameter and reads for a `Vec` result (`Rep.vec`,
`MiniRustEntry/Layout/Basic.lean`), without conversion: `Rep.vec_iff`.
-/

namespace MiniRust

theorem ElemAlign.pow2 {al : Nat} (h : ElemAlign al) : Nat.isPowerOfTwoB al = true := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- The bytes of a `Vec`'s buffer pointer: dangling (the address `al`) when it never allocated. -/
def vecPtr (al : Nat) : Option (Nat × Int) → Bytes
  | none => (u64Bytes al).toList
  | some (k, a) => ptrBytes k a

/-- The address of a `Vec`'s buffer pointer. -/
def vecAddr (al : Nat) : Option (Nat × Int) → Int
  | none => al
  | some (_, a) => a

/-- The bytes of the pointer `off` bytes behind a `Vec`'s buffer pointer. -/
def vecPtrAt (al : Nat) : Option (Nat × Int) → Int → Bytes
  | none, off => (u64Bytes (al + off)).toList
  | some (k, a), off => ptrBytes k (a + off)

theorem vecPtr_length (al : Nat) : ∀ p, (vecPtr al p).length = 8
  | none => rfl
  | some _ => rfl

theorem vecHdr_length (cap n : Int) (pb : Bytes) : (vecHdr cap pb n).length = pb.length + 16 := by
  simp [vecHdr, u64Bytes]

namespace Simps.VecLayout
attribute [scoped minirust_simps] vecPtr_length vecHdr_length
end Simps.VecLayout

/-- **The buffer `d` of a `Vec` of capacity `cap`**, elements of `sz` bytes aligned to `al`, behind the pointer
`p`, in the allocations `A`. -/
def VecBuf (sz al : Nat) (A : List Allocation) (cap : Nat) : Option (Nat × Int) → Bytes → Prop
  | none, d => cap = 0 ∧ d = []
  | some (k, a), d => 0 < cap ∧ sz * cap ≤ I64_MAX ∧ A[k]? = some ⟨d.toArray, a, al, .Heap, true, ()⟩ ∧
      LocalAddr a al d.length ∧ d.length = sz * cap

theorem VecBuf.length {sz al : Nat} {A : List Allocation} {cap : Nat} :
    ∀ {p : Option (Nat × Int)} {d : Bytes}, VecBuf sz al A cap p d → d.length = sz * cap
  | none, _, h => by simp [h.1, h.2]
  | some _, _, h => h.2.2.2.2

theorem VecBuf.le {sz al : Nat} {A : List Allocation} {cap : Nat} :
    ∀ {p : Option (Nat × Int)} {d : Bytes}, VecBuf sz al A cap p d → sz * cap ≤ I64_MAX
  | none, _, h => by simp [h.1]
  | some _, _, h => h.2.1

/-- The buffer reads one allocation only. -/
theorem VecBuf.frame {sz al : Nat} {A B : List Allocation} {cap : Nat} :
    ∀ {p : Option (Nat × Int)} {d : Bytes}, VecBuf sz al A cap p d → (∀ k a, p = some (k, a) → B[k]? = A[k]?) →
      VecBuf sz al B cap p d
  | none, _, h, _ => h
  | some (k, a), _, h, hk => ⟨h.1, h.2.1, (hk k a rfl).trans h.2.2.1, h.2.2.2⟩

theorem VecBuf.append {sz al : Nat} {A : List Allocation} {cap : Nat} {p : Option (Nat × Int)} {d : Bytes}
    (h : VecBuf sz al A cap p d) (L : List Allocation) : VecBuf sz al (A ++ L) cap p d := by
  refine h.frame fun k a hp => ?_
  subst hp
  exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp h.2.2.1).1

/-- `minirust_call`'s discharger for a callee's `VecBuf` hypothesis: the caller's, in `pre ++ …`. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      repeat (first | assumption | refine VecBuf.append ?_ _)
      done))

/-- `minirust_call'` with a second round over the side conditions that were left: one that is tried before the
values it mentions are known (a `VecBuf` before the header) closes when the others have fixed them. -/
syntax "minirust_call2 " term " entering " num : tactic
macro_rules
  | `(tactic| minirust_call2 $h entering $k) => `(tactic| (
      minirust_split_allocs $k
      apply Reaches.call
      case hd => minirust_depth_le
      case summary =>
        apply $h <;> try minirust_call_side
        all_goals minirust_call_side
      intro _ hexit
      first | unfold CallExit at hexit | unfold CallExitZ at hexit
      obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
      subst hm
      have hnoheap := CallExit.junk_noHeap hjunk))

/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header unfolded to the bytes the executor wrote. -/
macro "minirust_call_vec " h:term " entering " k:num : tactic => `(tactic| (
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

/-- **The entry lemma's `Vec` (`Rep.vec`) is a header, a buffer and the elements in it.** -/
theorem Rep.vec_iff {α : Type} {sz al : Nat} {r : Rep α} {A : List Allocation} {xs : List α} {ids : List Nat}
    {bs : Bytes} : Rep.vec sz al r A xs ids bs ↔
      ∃ (cap : Nat) (p : Option (Nat × Int)) (d : Bytes) (ids' : List Nat), xs.length ≤ cap ∧
        VecBuf sz al A cap p d ∧ bs = vecHdr cap (vecPtr al p) xs.length ∧
        ids = (p.map (·.1)).toList ++ ids' ∧ Rep.seq sz r A xs ids' (d.take (sz * xs.length)) := by
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨cap, kb, ab, d, ids', h1, h2, h3, rfl, rfl, hk, h4, h5, h6, h7, hr⟩)
    · exact ⟨0, none, [], [], Nat.le_refl _, ⟨rfl, rfl⟩, rfl, rfl, rfl, by simp⟩
    · exact ⟨cap, some (kb, ab), d, ids', h2, ⟨h1, h3, hk, ⟨by exact_mod_cast h4, h5, h6⟩, h7⟩, rfl, rfl, hr⟩
  · rintro ⟨cap, p, d, ids', hle, hB, rfl, rfl, hr⟩
    rcases p with _ | ⟨kb, ab⟩
    · obtain ⟨rfl, rfl⟩ := hB
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
      exact .inl ⟨rfl, by simp [hr.1], rfl⟩
    · obtain ⟨h1, h3, hk, ⟨h4, h5, h6⟩, h7⟩ := hB
      exact .inr ⟨cap, kb, ab, d, ids', h1, hle, h3, rfl, rfl, hk, by exact_mod_cast h4, h5, h6, h7, hr⟩

end MiniRust
