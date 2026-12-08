import Examples.Heap.Programs
import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Heap
import Mathlib.Data.Set.Insert

/-!
# `search_spec`: AV-0009 BST search on a tree of any shape

`rust/bst_search.rs` is VerificationGym's AV-0009:

```rust
pub struct Node { pub val: i64, pub left: Option<Box<Node>>, pub right: Option<Box<Node>> }
pub fn search(t: Option<&Node>, x: i64) -> bool {
    match t {
        None => false,
        Some(node) => if x == node.val { true }
            else if x < node.val { search(node.left.as_deref(), x) }
            else { search(node.right.as_deref(), x) }
    }
}
```

with a `main` that builds a 7-node tree and searches it for -1..10 (the run that `minirun` and
`interp` agree on). The theorem is about `search` itself (fn 5; `as_deref` is fn 4, which calls
`Option::as_ref` and `Option::map` with a closure), called from **any** caller on **any** tree in
memory (`TreeAt`: every node a live heap allocation of 24 bytes), for any `i64` value `x`.

`search_summary` is proved by induction on the tree: the recursive call on a subtree uses the
induction hypothesis (`minirust_call`), as `sumTo_summary` does on a number. Each node case
splits on `x = v`, `x < v`, `x > v` (rewriting the result `bstSearch` before stepping) and on
whether the child that is searched is null; the child's node facts (`TreeAt.some_node`) are in
the context before stepping, since `as_deref` validates the reference it makes. The other child
is never read: in the `x > v` case its bytes become 8 unknown bytes (`optPtrBytes_eq_bytes`), so
that the right field is at a known position. It is a total summary (`Reaches`): every run
returns, without UB, the value `bstSearch t x` (the algorithm, as a Lean function).

AV-0009's specification (`Problems/AV0009/Spec.lean`, copied below with its definitions):
`search_precond t v := is_bst t`, `search_postcond t v result _ := result = (v ∈ view t)`.
`bstSearch_iff` proves that under `is_bst t`, `bstSearch t x = true ↔ x ∈ view t`, so
`search_spec`: for every binary search tree in memory, the call returns a `result` with
`search_postcond t x result`, the tree is still in memory, and the caller's other allocations are
unchanged. The tree's values and `x` are `i64`s (the Rust signature): AV-0009's `Int` inputs that
the translation can take.
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## AV-0009's specification (verbatim from `Problems/AV0009/Spec.lean`) -/

namespace AV0009

inductive BinarySearchTree : Type
| Empty : BinarySearchTree
| Node : Int → BinarySearchTree → BinarySearchTree → BinarySearchTree

def view (t : BinarySearchTree) : Set Int :=
  match t with
  | BinarySearchTree.Empty => ∅
  | BinarySearchTree.Node v l r => view l ∪ view r ∪ {v}

def is_bst (t : BinarySearchTree) : Prop :=
  match t with
  | BinarySearchTree.Empty => True
  | BinarySearchTree.Node v l r =>
    (∀ x ∈ view l, x < v) ∧
    is_bst l ∧
    (∀ x ∈ view r, x > v) ∧
    is_bst r

-- `v` is unused in the specification itself; the definition stays verbatim.
set_option linter.unusedVariables false in
/-- AV-0009's precondition (verbatim from `Problems/AV0009/Spec.lean`). -/
@[reducible, simp]
def search_precond (t : BinarySearchTree) (v : Int) : Prop :=
  is_bst t

/-- AV-0009's postcondition (verbatim from `Problems/AV0009/Spec.lean`). -/
@[reducible, simp]
def search_postcond (t : BinarySearchTree) (v : Int) (result : Bool)
    (_ : search_precond t v) : Prop :=
  result = (v ∈ view t)

end AV0009

open AV0009

/-! ## The algorithm and the tree in memory -/

/-- `search`'s algorithm on the abstract tree. -/
def bstSearch : BinarySearchTree → Int → Bool
  | .Empty, _ => false
  | .Node v l r, x => if x = v then true else if x < v then bstSearch l x else bstSearch r x

theorem bstSearch_node_eq {v x : Int} {l r : BinarySearchTree} (h : x = v) :
    bstSearch (.Node v l r) x = true := by simp [bstSearch, h]

theorem bstSearch_node_lt {v x : Int} {l r : BinarySearchTree} (h : x < v) :
    bstSearch (.Node v l r) x = bstSearch l x := by simp [bstSearch, h, Int.ne_of_lt h]

theorem bstSearch_node_gt {v x : Int} {l r : BinarySearchTree} (h : ¬x = v) (h' : ¬x < v) :
    bstSearch (.Node v l r) x = bstSearch r x := by simp [bstSearch, h, h']

/-- On a binary search tree, the algorithm decides membership (AV-0009's postcondition). -/
theorem bstSearch_iff (x : Int) : ∀ t, is_bst t → (bstSearch t x = true ↔ x ∈ view t)
  | .Empty, _ => by simp [bstSearch, view]
  | .Node v l r, ⟨hl, hbl, hr, hbr⟩ => by
    have il := bstSearch_iff x l hbl
    have ir := bstSearch_iff x r hbr
    simp only [bstSearch, view, Set.mem_union, Set.mem_singleton_iff]
    by_cases hxv : x = v
    · simp [hxv]
    · by_cases hlt : x < v
      · simp only [hxv, hlt, ite_false, ite_true, il, or_false]
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · exact absurd (hr x h) (by omega)
      · simp only [hxv, hlt, ite_false, ir, or_false]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (hl x h) hlt
          · exact h

/-- The 24 bytes of `struct Node { val: i64, left, right: Option<Box<Node>> }`. -/
def treeNode (v : Int) (pl pr : Option (Nat × Int)) : List (AbstractByte BasicProvenance) :=
  i64Bytes v ++ optPtrBytes pl ++ optPtrBytes pr

theorem treeNode_length (v : Int) (pl pr : Option (Nat × Int)) : (treeNode v pl pr).length = 24 := by
  simp only [treeNode, List.length_append, i64Bytes_length, optPtrBytes_length]

/-- **The tree `t` is stored at `p`** in `allocs`: `p` is null and `t` empty, or `p` points to
the start of a live heap allocation holding a node with `t`'s value (an `i64`) whose children
hold `t`'s subtrees. -/
def TreeAt (allocs : List Allocation) : Option (Nat × Int) → BinarySearchTree → Prop
  | none, .Empty => True
  | some (k, a), .Node v l r => ∃ pl pr,
      allocs[k]? = some ⟨(treeNode v pl pr).toArray, a, 8, .Heap, true, ()⟩ ∧ BoxAddr a 24 ∧
      I64 v ∧ TreeAt allocs pl l ∧ TreeAt allocs pr r
  | _, _ => False

/-- Allocations pushed after the tree's do not disturb it. -/
theorem TreeAt.append {allocs : List Allocation} (L : List Allocation) :
    ∀ {p : Option (Nat × Int)} {t : BinarySearchTree}, TreeAt allocs p t → TreeAt (allocs ++ L) p t
  | none, .Empty, _ => trivial
  | some (k, a), .Node v l r, ⟨pl, pr, hn, ha, hv, hl, hr⟩ => by
    refine ⟨pl, pr, ?_, ha, hv, TreeAt.append L hl, TreeAt.append L hr⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1]; exact hn
  | none, .Node _ _ _, h => h.elim
  | some _, .Empty, h => h.elim

/-- A non-null pointer of a tree points to a node: a live heap allocation of 24 bytes at an
address where a `Box<Node>` may point (what reading or validating the pointer checks). -/
theorem TreeAt.some_node {allocs : List Allocation} {k : Nat} {a : Int} {t : BinarySearchTree}
    (h : TreeAt allocs (some (k, a)) t) :
    ∃ d : List (AbstractByte BasicProvenance), d.length = 24 ∧
      allocs[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ BoxAddr a 24 := by
  cases t with
  | Empty => exact h.elim
  | Node v l r =>
    obtain ⟨pl, pr, hn, ha, -⟩ := h
    exact ⟨_, treeNode_length v pl pr, hn, ha⟩

/-! ## The summary -/

/-- The frame of `search` (fn 5) right after the `Call` step: its return local (allocation `k`,
at `x0`) and arguments `t` and `x` (allocations `k + 1`, `k + 2`); it returns to block `nb` of
the caller, storing the result at `raddr` (allocation `r`). -/
def bsFrame (k : Nat) (x0 x1 x2 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := bstSearch0.fn_5
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨15⟩
    next_stmt := 0
    extra := () }

/-- The byte of a `bool`. -/
def boolByte (b : Bool) : AbstractByte BasicProvenance := .Init (if b then 1 else 0) none


/-- The 8 bytes of a nullable pointer, as 8 unknown bytes: for a field that is not read (the
other child), so that the fields after it are at known positions. -/
theorem optPtrBytes_eq_bytes (p : Option (Nat × Int)) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7, optPtrBytes p = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  rcases p with _ | ⟨k, a⟩ <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **Summary of `search`** (AV-0009): called from any caller with a pointer `pt` to any tree `t`
in memory (`TreeAt`) and any `i64` value `x`, every run returns `bstSearch t x` (total
correctness, no UB); the caller's allocations are unchanged but for the return place, and the
call's own allocations are dead. By induction on the tree. -/
theorem search_summary (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (p4 p5 p8 p9 p16 p49 : ThinPointer BasicProvenance)
    (hf4 : FnAt fp ⟨4⟩ p4) (hf5 : FnAt fp ⟨5⟩ p5) (hf8 : FnAt fp ⟨8⟩ p8) (hf9 : FnAt fp ⟨9⟩ p9)
    (hf16 : FnAt fp ⟨16⟩ p16) (hf49 : FnAt fp ⟨49⟩ p49) (x : Int) (hx : I64 x) :
    ∀ (t : BinarySearchTree) (pt : Option (Nat × Int)) (pre : List Allocation), TreeAt pre pt t →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 →
      0 < raddr → raddr + 1 < 18446744073709551616 →
      0 < x0 → x0 + 1 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit bstSearch0 gp fp vp pre r raddr 1 #[boolByte (bstSearch t x)] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine bstSearch0 gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(optPtrBytes pt).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes x).toArray, x2, 8, .Stack, true, ()⟩])
          acc (bsFrame k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hl4, hf4⟩ := hf4
  obtain ⟨hl5, hf5⟩ := hf5
  obtain ⟨hl8, hf8⟩ := hf8
  obtain ⟨hl9, hf9⟩ := hf9
  obtain ⟨hl16, hf16⟩ := hf16
  obtain ⟨hl49, hf49⟩ := hf49
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  intro t
  induction t with
  | Empty =>
    intro pt pre hT k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr' hr'' h0' h0'' h1 h1' h1''
      h2 h2' h2''
    subst hk
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    rcases pt with _ | ⟨kt, at_⟩
    · simp only [soloMachine, bsFrame, optPtrBytes, i64Bytes, i64LE, bstSearch, boolByte,
        List.map_cons, List.map_nil, List.replicate_succ, List.replicate_zero]
      repeat' minirust_step
      minirust_return
    · exact hT.elim
  | Node v l r' ihl ihr =>
    intro pt pre hT k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr' hr'' h0' h0'' h1 h1' h1''
      h2 h2' h2''
    subst hk
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    rcases pt with _ | ⟨kt, at_⟩
    · exact hT.elim
    obtain ⟨pl, pr, hN, ⟨ha0, ha1, ha2⟩, hv, hTl, hTr⟩ := hT
    obtain ⟨hv0, hv1⟩ := I64.bounds hv
    have hkt : kt < pre.length := (List.getElem?_eq_some_iff.mp hN).1
    simp only [soloMachine, bsFrame, optPtrBytes_some, ptrBytes, i64Bytes, i64LE,
      List.map_cons, List.map_nil]
    simp only [treeNode, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] at hN
    by_cases hxv : x = v
    · rw [bstSearch_node_eq hxv]
      simp only [boolByte, ite_true]
      have hN' : ∀ hh : kt < pre.length, pre[kt] = ⟨_, at_, 8, .Heap, true, ()⟩ :=
        fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
      repeat' minirust_step
      minirust_return
    by_cases hlt : x < v
    · rw [bstSearch_node_lt hlt]
      rcases pl with _ | ⟨kl, al⟩
      · simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero, List.cons_append,
          List.nil_append] at hN
        have hN' : ∀ hh : kt < pre.length, pre[kt] = ⟨_, at_, 8, .Heap, true, ()⟩ :=
          fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
        -- up to the recursive call `search(…as_deref(), x)` (75 steps)
        iterate 75 minirust_step
        minirust_call (ihl _ _ (hTl.append _)) entering 3
        cases hb : bstSearch l x <;> simp only [soloMachine, boolByte, Bool.false_eq_true, ite_true, ite_false]
        all_goals (repeat' minirust_step)
        all_goals minirust_return
      · obtain ⟨dl, hdl, hNl, hal0, hal1, hal2⟩ := hTl.some_node
        have hkl : kl < pre.length := (List.getElem?_eq_some_iff.mp hNl).1
        have hNl' : ∀ hh : kl < pre.length, pre[kl] = ⟨dl.toArray, al, 8, .Heap, true, ()⟩ :=
          fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hNl)
        simp only [optPtrBytes_some, ptrBytes, List.cons_append, List.nil_append] at hN
        have hN' : ∀ hh : kt < pre.length, pre[kt] = ⟨_, at_, 8, .Heap, true, ()⟩ :=
          fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
        -- up to the recursive call `search(…as_deref(), x)` (116 steps)
        iterate 116 minirust_step
        minirust_call (ihl _ _ (hTl.append _)) entering 3
        cases hb : bstSearch l x <;> simp only [soloMachine, boolByte, Bool.false_eq_true, ite_true, ite_false]
        all_goals (repeat' minirust_step)
        all_goals minirust_return
    · rw [bstSearch_node_gt hxv hlt]
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc⟩ := optPtrBytes_eq_bytes pl
      rw [hc] at hN
      rcases pr with _ | ⟨kr, ar⟩
      · simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero, List.cons_append,
          List.nil_append] at hN
        have hN' : ∀ hh : kt < pre.length, pre[kt] = ⟨_, at_, 8, .Heap, true, ()⟩ :=
          fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
        -- up to the recursive call `search(…as_deref(), x)` (75 steps)
        iterate 75 minirust_step
        minirust_call (ihr _ _ (hTr.append _)) entering 3
        cases hb : bstSearch r' x <;> simp only [soloMachine, boolByte, Bool.false_eq_true, ite_true, ite_false]
        all_goals (repeat' minirust_step)
        all_goals minirust_return
      · obtain ⟨dr, hdr, hNr, har0, har1, har2⟩ := hTr.some_node
        have hkr : kr < pre.length := (List.getElem?_eq_some_iff.mp hNr).1
        have hNr' : ∀ hh : kr < pre.length, pre[kr] = ⟨dr.toArray, ar, 8, .Heap, true, ()⟩ :=
          fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hNr)
        simp only [optPtrBytes_some, ptrBytes, List.cons_append, List.nil_append] at hN
        have hN' : ∀ hh : kt < pre.length, pre[kt] = ⟨_, at_, 8, .Heap, true, ()⟩ :=
          fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
        -- up to the recursive call `search(…as_deref(), x)` (116 steps)
        iterate 116 minirust_step
        minirust_call (ihr _ _ (hTr.append _)) entering 3
        cases hb : bstSearch r' x <;> simp only [soloMachine, boolByte, Bool.false_eq_true, ite_true, ite_false]
        all_goals (repeat' minirust_step)
        all_goals minirust_return

/-- Writing a stack allocation (the caller's return place) does not disturb a tree. -/
theorem TreeAt.set_stack {allocs : List Allocation} {j : Nat} {a : Allocation}
    (hj : allocs[j]? = some a) (hk : a.kind = .Stack) (b : Allocation) :
    ∀ {p : Option (Nat × Int)} {t : BinarySearchTree}, TreeAt allocs p t →
      TreeAt (allocs.set j b) p t
  | none, .Empty, _ => trivial
  | some (k, a'), .Node v l r, ⟨pl, pr, hn, ha, hv, hl, hr⟩ => by
    have hjk : j ≠ k := by
      rintro rfl
      rw [hn, Option.some.injEq] at hj
      subst hj
      simp at hk
    refine ⟨pl, pr, ?_, ha, hv, TreeAt.set_stack hj hk b hl, TreeAt.set_stack hj hk b hr⟩
    rw [List.getElem?_set_ne hjk]; exact hn
  | none, .Node _ _ _, h => h.elim
  | some _, .Empty, h => h.elim

/-- **AV-0009 `search` meets its specification**, for every binary search tree `t` in memory
(`search_precond t x`: `is_bst t`; any shape, any size, its nodes live heap allocations as
`Box::new` makes them), every `i64` value `x` and every caller: every run of the call returns
(total correctness, no UB), and in the caller's machine after the return (allocations `allocs`)
the return place holds a `bool` `result` with AV-0009's `search_postcond t x result`
(`result = (x ∈ view t)`); the tree is still stored at `pt`, and every other allocation of the
caller is unchanged. -/
theorem search_spec (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (p4 p5 p8 p9 p16 p49 : ThinPointer BasicProvenance)
    (hf4 : FnAt fp ⟨4⟩ p4) (hf5 : FnAt fp ⟨5⟩ p5) (hf8 : FnAt fp ⟨8⟩ p8) (hf9 : FnAt fp ⟨9⟩ p9)
    (hf16 : FnAt fp ⟨16⟩ p16) (hf49 : FnAt fp ⟨49⟩ p49)
    (t : BinarySearchTree) (x : Int) (hx : I64 x) (hpre : search_precond t x)
    (pt : Option (Nat × Int)) (pre : List Allocation) (hT : TreeAt pre pt t)
    (r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (hslot : RetSlot pre r raddr 1 1)
    (hr' : 0 < raddr) (hr'' : raddr + 1 < 18446744073709551616)
    (h0' : 0 < x0) (h0'' : x0 + 1 < 18446744073709551616)
    (h1 : x1 % 8 = 0) (h1' : 0 < x1) (h1'' : x1 + 8 < 18446744073709551616)
    (h2 : x2 % 8 = 0) (h2' : 0 < x2) (h2'' : x2 + 8 < 18446744073709551616) :
    Reaches o
      (fun m => ∃ (allocs : List Allocation) (acc' : List Access) (c' : Nat) (result : Bool),
        m = soloMachine bstSearch0 gp fp vp allocs acc'
          ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c' ∧
        allocs[r]? = some ⟨#[boolByte result], raddr, 1, .Stack, true, ()⟩ ∧
        search_postcond t x result hpre ∧
        TreeAt allocs pt t ∧
        ∀ j, j ≠ r → j < pre.length → allocs[j]? = pre[j]?)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine bstSearch0 gp fp vp
        (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                 ⟨(optPtrBytes pt).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(i64Bytes x).toArray, x2, 8, .Stack, true, ()⟩])
        acc (bsFrame pre.length x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨d, -, hrl, hd⟩ := hslot.elim
  refine (search_summary o gp fp vp p4 p5 p8 p9 p16 p49 hf4 hf5 hf8 hf9 hf16 hf49 x hx t pt pre hT
    pre.length r raddr x0 x1 x2 acc cf callers nb ub c out rfl hslot hr' hr'' h0' h0'' h1 h1' h1''
    h2 h2' h2'').mono ?_ (fun _ _ h => h)
  rintro m ⟨junk, acc', c', -, rfl⟩
  refine ⟨_, acc', c', bstSearch t x, rfl, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_self hrl]
  · exact propext (bstSearch_iff x t hpre)
  · exact (hT.set_stack hd rfl _).append _
  · intro j hjr hj
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hjr)]

end MiniRust.Examples
