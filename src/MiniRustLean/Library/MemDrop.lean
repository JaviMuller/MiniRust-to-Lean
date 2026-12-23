import MiniRustLean.Library.BundlesBox
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.PayloadLayouts
import MiniRustLean.Proof.DropGlue
import MiniRustLean.Proof.Compose

/-!
# `mem::drop::<T>`, for every `T`

The value moved in is any one whose representation is valid where the call runs (`TypedAt`, `Proof/BoxPayload.lean`), of a
type `pt` of `sz` bytes aligned to 8; what the call does is what `T`'s drop glue does to it (`DropsTo`, `Proof/DropGlue.lean`:
for a struct of links `Library/DropBox.lean`'s and `Library/DropRc.lean`'s theorems). `mem::drop` of an `Rc`, of a `Box` and of a
`RefMut` have summaries of their own. `typedAt_links2`: a struct of two `Option<Rc<RefCell<_>>>` (SV-0037's list header).
Bundle from `rust/box4.rs`.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload

-- `mem::drop::<T>(x)`, without the drop glue of `T`.
minirust_generic_library MemDrop from "rust/box4.json" fn 3 also 4 leaving 6

/-- **`mem::drop::<T>(x)`**: the drop of the value `v` (bytes `pl`) in the callee's argument (allocation `pre.length + 1`), from
the memory `pre` to `post`; `pl'` is what the glue leaves in the argument. -/
theorem memDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MemDrop.Names) (pt : Ty) (hb : MemDrop.Body prog ns pt) (hp : MemDrop.Ptrs fp ns)
    (sz : Nat) (hpt : pt.layout T = .Sized sz 8) (hs0 : 0 < sz) (h62 : sz < 4611686018427387904)
    (v : Val BasicMemory) (pl pl' : List (AbstractByte BasicProvenance)) (hl : pl.length = sz) (hl' : pl'.length = sz) :
    ∀ (pre post : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 sz →
      TypedAt pre pt v pl → post[r]? = pre[r]? →
      DropsTo o prog gp fp vp ns.ptr_drop_in_place (k + 1) x1
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨pl.toArray, x1, 8, .Stack, true, ()⟩])
        (post ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨pl'.toArray, x1, 8, .Stack, true, ()⟩]) →
      Reaches o (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨pl.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (MemDrop.mem_drop ns pt) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre m k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hT hpr hd
  subst hk; subst hl
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne' : pl' ≠ [] := List.ne_nil_of_length_pos (by omega)
  minirust_open hb hp
  simp only [T, x86_64] at hpt
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hR1 := hpr.trans hR
  have hlen1 : m.length = pre.length := by simpa using hd.length_eq
  obtain ⟨⟨p1, hp1⟩, -, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  simp only [FnIn, FnAt, Map.get?] at *
  replace hc1 := hc1 []
  simp only [List.append_nil] at hc1
  minirust_facts
  simp only [callFrame1, soloMachine] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_of_getElem?_eq hR1]
  refine ⟨_, _, _, ?_, rfl⟩
  simp
  try solve_by_elim

/-- The type of a struct of two `Option<Rc<RefCell<_>>>`. -/
def links2Ty : Ty := .Tuple [(0, optRcTy), (8, optRcTy)] ⟨16, 8, none⟩ none

theorem links2_layout : links2Ty.layout T = .Sized 16 8 := rfl

/-- A struct of two `Option<Rc<RefCell<_>>>` holds its links' bytes, in every memory. -/
theorem typedAt_links2 (pre : List Allocation) (a b : Option (Nat × Int)) (ha : ∀ p ∈ a, 0 < p.2 ∧ p.2 < 18446744073709551616)
    (hb : ∀ p ∈ b, 0 < p.2 ∧ p.2 < 18446744073709551616) :
    TypedAt pre links2Ty (.Tuple [optRcVal a, optRcVal b]) (optPtrBytes a ++ optPtrBytes b) := by
  refine TypedBytes.at ?_ pre
  rcases a with _ | ⟨ka, aa⟩ <;> rcases b with _ | ⟨kb, ab⟩
  all_goals try (obtain ⟨h0, h1⟩ := ha _ rfl; simp only at h0 h1)
  all_goals try (obtain ⟨g0, g1⟩ := hb _ rfl; simp only at g0 g1)
  all_goals minirust_typed_bytes [links2Ty, optRcTy, optRcVal]

end MiniRust.Library
