import MiniRustCore.Step.Call
import MiniRustCore.Values.Pointer

/-!
# `Box` lists and trees in a symbolic memory

A function over a linked structure (`Option<Box<Node>>`) is proved by a **summary** (`MiniRustCore/Logic/Call.lean`) whose caller context is
symbolic: the caller's allocations `pre` are a variable, and a predicate says that a list (or tree) of any length (or shape) is stored there.

* `listNode v nx`: the 16 bytes of `struct Node { val: i64, next: Option<Box<Node>> }` (rustc lays out `val` at offset 0, `next` at 8).
* `ListAt allocs p xs ids`: the list `xs` is stored at `p` (`none`: the null pointer) in `allocs`, node `i` in the live heap allocation
  `ids[i]` (16 bytes, align 8, at an address where a `Box<Node>` may point). The allocations are listed so that a frame condition can say which
  allocations a function must not change (`ListAt.set`: any other allocation may change). `ListAt.append`: the allocations a callee pushes do
  not disturb it.
* `treeBytes v pl pr`, `TreeAt allocs p t ids`: the same for the binary tree `t : BinTree` of
  `struct Tree { val: i64, left: Option<Box<Tree>>, right: Option<Box<Tree>> }` (24 bytes), its nodes `ids` in preorder.
-/

namespace MiniRust

/-! ## Singly linked lists -/

/-- The 16 bytes of `struct Node { val: i64, next: Option<Box<Node>> }` with value `v` and
successor `nx`. -/
def listNode (v : Int) (nx : Option (Nat × Int)) : List (AbstractByte BasicProvenance) :=
  i64Bytes v ++ optPtrBytes nx

theorem listNode_length (v : Int) (nx : Option (Nat × Int)) : (listNode v nx).length = 16 := by
  simp only [listNode, List.length_append, i64Bytes_length, optPtrBytes_length]

/-- **The list `xs` is stored at `p`** in `allocs`: `p` is null and `xs` empty, or `p` points to
the start of the live heap allocation `k` (the first of `ids`), a node with value `xs.head` (an
`i64`) whose successor holds the rest of the list at the rest of `ids`. -/
def ListAt (allocs : List Allocation) : Option (Nat × Int) → List Int → List Nat → Prop
  | none, [], [] => True
  | some (k, a), x :: xs, k' :: ks =>
    k' = k ∧ ∃ nx, allocs[k]? = some ⟨(listNode x nx).toArray, a, 8, .Heap, true, ()⟩ ∧
      BoxAddr a 16 ∧ I64 x ∧ ListAt allocs nx xs ks
  | _, _, _ => False

theorem ListAt.nil_iff {allocs : List Allocation} {xs : List Int} {ids : List Nat} :
    ListAt allocs none xs ids ↔ xs = [] ∧ ids = [] := by
  cases xs <;> cases ids <;> simp [ListAt]

theorem ListAt.some_iff {allocs : List Allocation} {k : Nat} {a : Int} {xs : List Int}
    {ids : List Nat} :
    ListAt allocs (some (k, a)) xs ids ↔ ∃ x xs' ks, xs = x :: xs' ∧ ids = k :: ks ∧
      ∃ nx, allocs[k]? = some ⟨(listNode x nx).toArray, a, 8, .Heap, true, ()⟩ ∧
        BoxAddr a 16 ∧ I64 x ∧ ListAt allocs nx xs' ks := by
  cases xs <;> cases ids <;> simp [ListAt]

/-- Allocations other than the list's nodes may change. -/
theorem ListAt.set {allocs : List Allocation} {j : Nat} (b : Allocation) :
    ∀ {p : Option (Nat × Int)} {xs : List Int} {ids : List Nat},
      ListAt allocs p xs ids → j ∉ ids → ListAt (allocs.set j b) p xs ids
  | none, [], [], _, _ => trivial
  | some (k, a), x :: xs, k' :: ks, ⟨hk, nx, hn, ha, hx, hr⟩, hj => by
    have hjk : j ≠ k := by rintro rfl; exact hj (hk ▸ List.mem_cons_self ..)
    refine ⟨hk, nx, ?_, ha, hx, ListAt.set b hr (fun h => hj (List.mem_cons_of_mem _ h))⟩
    rw [List.getElem?_set_ne hjk]; exact hn
  | none, _ :: _, _, h, _ => h.elim
  | none, [], _ :: _, h, _ => h.elim
  | some _, [], _, h, _ => h.elim
  | some _, _ :: _, [], h, _ => h.elim

/-- Allocations pushed after the list's do not disturb it. -/
theorem ListAt.append {allocs : List Allocation} (L : List Allocation) :
    ∀ {p : Option (Nat × Int)} {xs : List Int} {ids : List Nat},
      ListAt allocs p xs ids → ListAt (allocs ++ L) p xs ids
  | none, [], [], _ => trivial
  | some (k, a), x :: xs, k' :: ks, ⟨hk, nx, hn, ha, hx, hr⟩ => by
    refine ⟨hk, nx, ?_, ha, hx, ListAt.append L hr⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1]; exact hn
  | none, _ :: _, _, h => h.elim
  | none, [], _ :: _, h => h.elim
  | some _, [], _, h => h.elim
  | some _, _ :: _, [], h => h.elim

/-- The nodes of a list are heap allocations. -/
theorem ListAt.heap {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {xs : List Int} {ids : List Nat}, ListAt allocs p xs ids →
      ∀ j ∈ ids, ∃ al, allocs[j]? = some al ∧ al.kind = .Heap
  | none, [], [], _ => by simp
  | some (k, a), x :: xs, k' :: ks, ⟨hk, nx, hn, _, _, hr⟩ => by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · subst hk; exact ⟨_, hn, rfl⟩
    · exact ListAt.heap hr j hj
  | none, _ :: _, _, h => h.elim
  | none, [], _ :: _, h => h.elim
  | some _, [], _, h => h.elim
  | some _, _ :: _, [], h => h.elim

/-! ## Binary trees -/

/-- A binary tree of `i64` values. -/
inductive BinTree where
  | empty : BinTree
  | node (v : Int) (l r : BinTree) : BinTree

/-- The 24 bytes of `struct Tree { val: i64, left: Option<Box<Tree>>, right: Option<Box<Tree>> }`
with value `v` and children `pl`, `pr` (rustc lays out `val` at offset 0, `left` at 8, `right` at
16). -/
def treeBytes (v : Int) (pl pr : Option (Nat × Int)) : List (AbstractByte BasicProvenance) :=
  i64Bytes v ++ optPtrBytes pl ++ optPtrBytes pr

theorem treeBytes_length (v : Int) (pl pr : Option (Nat × Int)) :
    (treeBytes v pl pr).length = 24 := by
  simp only [treeBytes, List.length_append, i64Bytes_length, optPtrBytes_length]

/- The lengths of the node and byte encodings, in the executor's simp set (a store or a read at
an offset past them computes) and in `minirust_length` (the side-condition rules). -/
attribute [minirust_simps] ptrBytes_length optPtrBytes_length i64Bytes_length listNode_length
  treeBytes_length List.length_replicate List.length_set
attribute [minirust_length] listNode_length treeBytes_length List.length_replicate List.length_take

/-- **The tree `t` is stored at `p`** in `allocs`, with its nodes `ids` in preorder (the node,
then the left subtree's, then the right subtree's): `p` is null and `t` empty, or `p` points to
the start of the live heap allocation `k`, a node (`treeBytes`) with value `v` (an `i64`) whose
children hold the subtrees. -/
def TreeAt (allocs : List Allocation) : Option (Nat × Int) → BinTree → List Nat → Prop
  | none, .empty, ids => ids = []
  | some (k, a), .node v l r, ids => ∃ pl pr il ir, ids = k :: (il ++ ir) ∧
      allocs[k]? = some ⟨(treeBytes v pl pr).toArray, a, 8, .Heap, true, ()⟩ ∧ BoxAddr a 24 ∧
      I64 v ∧ TreeAt allocs pl l il ∧ TreeAt allocs pr r ir
  | _, _, _ => False

/-- Allocations pushed after the tree's do not disturb it. -/
theorem TreeAt.append {allocs : List Allocation} (L : List Allocation) :
    ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
      TreeAt allocs p t ids → TreeAt (allocs ++ L) p t ids
  | none, .empty, _, h => h
  | some (k, a), .node v l r, _, ⟨pl, pr, il, ir, hids, hn, ha, hv, hl, hr⟩ => by
    refine ⟨pl, pr, il, ir, hids, ?_, ha, hv, TreeAt.append L hl, TreeAt.append L hr⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1]; exact hn
  | none, .node _ _ _, _, h => h.elim
  | some _, .empty, _, h => h.elim

/-- The nodes of a tree are allocations. -/
theorem TreeAt.lt {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
      TreeAt allocs p t ids → ∀ k ∈ ids, k < allocs.length
  | none, .empty, _, h => by subst h; simp
  | some (k, a), .node v l r, _, ⟨pl, pr, il, ir, hids, hn, _, _, hl, hr⟩ => by
    subst hids; intro j hj
    simp only [List.mem_cons, List.mem_append] at hj
    rcases hj with rfl | hj | hj
    · exact (List.getElem?_eq_some_iff.mp hn).1
    · exact TreeAt.lt hl j hj
    · exact TreeAt.lt hr j hj
  | none, .node _ _ _, _, h => h.elim
  | some _, .empty, _, h => h.elim

/-- `minirust_call`'s dischargers for heap data (`minirust_call_side_ext`): a list or a tree
carried over to `allocs ++ …` (`ListAt.append`, `TreeAt.append`), a box's address range and the
length of an `i64`'s bytes. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | (apply ListAt.append; assumption)
      | (apply TreeAt.append; assumption)
      | (simp only [BoxAddr, i64Bytes_length, List.length_nil]; omega)
      | (simp only [i64Bytes_length]; done))

end MiniRust
