import MiniRustLean.Proof.Call
import MiniRustLean.Proof.Slice
import MiniRustLean.Proof.IntRange

/-!
# Heap structures in proofs: `Box` lists and trees in a symbolic memory

A function over a linked structure (`Option<Box<Node>>`) is proved by a **summary**
(`Proof/Call.lean`) whose caller context is symbolic: the caller's allocations `pre` are a
variable, and a predicate says that a list (or tree) of any length (or shape) is stored there
(plan part C3). This file has what such a summary needs:

* `ptrBytes k a`, `optPtrBytes p`: the 8 bytes of a thin pointer to allocation `k` at address `a`
  (each byte carries the provenance), or of the null pointer (`None` of `Option<Box<T>>` and
  `Option<&T>`, whose niche is the null value), in the form symbolic execution produces;
  `i64Bytes v`: the 8 bytes of an `i64`.
* `listNode v nx`: the 16 bytes of `struct Node { val: i64, next: Option<Box<Node>> }` (rustc lays
  out `val` at offset 0, `next` at 8).
* `ListAt allocs p xs ids`: the list `xs` is stored at `p` (`none`: the null pointer) in
  `allocs`, node `i` in the live heap allocation `ids[i]` (16 bytes, align 8, at an address
  where a `Box<Node>` may point). The allocations are listed so that a frame condition can say
  which allocations a function must not change (`ListAt.set`: any other allocation may change).
  `ListAt.append`: the allocations a callee pushes do not disturb it.
* `treeBytes v pl pr`, `TreeAt allocs p t ids`: the same for the binary tree `t : BinTree` of
  `struct Tree { val: i64, left: Option<Box<Tree>>, right: Option<Box<Tree>> }` (24 bytes), its
  nodes `ids` in preorder.
* `FnAt fp n p`: function `n` is at pointer `p` in the function-pointer table `fp`, in the two
  forms in which a call step looks it up. A summary takes these facts instead of the program's
  whole table, so that it does not depend on the order or the number of functions.
* `List.set` lemmas in `minirust_simps`: a callee's store into one of its caller's allocations
  (`pre.set k a`) and the lookups of other allocations after it.
-/

namespace MiniRust

/-- Writing back what an allocation already holds changes nothing. `BasicMemory::load` writes
the allocation it reads back (with its extra state, `()`): for an allocation of the caller whose
contents a hypothesis gives (`pre[k]? = some a`), this removes the write from the machine. -/
theorem List.set_of_getElem?_eq {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    l.set i a = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · next hij => subst hij; rw [h]; simp [(List.getElem?_eq_some_iff.mp h).1]
  · rfl

-- A store into the caller's allocation `k`, then lookups of `k` and of other allocations.
attribute [minirust_simps] List.length_set List.getElem?_set_ne List.getElem_set_ne
  List.getElem_set_self List.getElem?_set_self List.set_set List.set_of_getElem?_eq

/-- The 8 bytes of a thin pointer to allocation `k` at address `a` (little endian, each byte
with the pointer's provenance and its position), in the form symbolic execution produces when it
encodes a pointer with `0 ≤ a < 2^64`. -/
def ptrBytes (k : Nat) (a : Int) : List (AbstractByte BasicProvenance) :=
  [.Init (UInt8.ofNat (a.toNat % 256)) (some ⟨(⟨k⟩, ()), 0⟩),
   .Init (UInt8.ofNat (a.toNat / 256 % 256)) (some ⟨(⟨k⟩, ()), 1⟩),
   .Init (UInt8.ofNat (a.toNat / 65536 % 256)) (some ⟨(⟨k⟩, ()), 2⟩),
   .Init (UInt8.ofNat (a.toNat / 16777216 % 256)) (some ⟨(⟨k⟩, ()), 3⟩),
   .Init (UInt8.ofNat (a.toNat / 4294967296 % 256)) (some ⟨(⟨k⟩, ()), 4⟩),
   .Init (UInt8.ofNat (a.toNat / 1099511627776 % 256)) (some ⟨(⟨k⟩, ()), 5⟩),
   .Init (UInt8.ofNat (a.toNat / 281474976710656 % 256)) (some ⟨(⟨k⟩, ()), 6⟩),
   .Init (UInt8.ofNat (a.toNat / 72057594037927936)) (some ⟨(⟨k⟩, ()), 7⟩)]

/-- A nullable pointer (`Option<Box<T>>`, `Option<&T>`): `none` is null (8 zero bytes without
provenance), `some (k, a)` a pointer to allocation `k` at address `a`. -/
def optPtrBytes : Option (Nat × Int) → List (AbstractByte BasicProvenance)
  | none => List.replicate 8 (.Init 0 none)
  | some (k, a) => ptrBytes k a

/-- The 8 bytes of an `i64` (two's complement, little endian, no provenance). -/
def i64Bytes (v : Int) : List (AbstractByte BasicProvenance) :=
  (i64LE v).map fun b => .Init b none

attribute [minirust_length] u64Bytes_toList_length List.length_set List.length_append
  List.length_cons List.length_nil

@[minirust_length] theorem ptrBytes_length (k : Nat) (a : Int) : (ptrBytes k a).length = 8 := rfl

/-- `optPtrBytes` of a known pointer: rewriting with these (not unfolding `optPtrBytes`) keeps
the fields that are not known yet folded. -/
theorem optPtrBytes_none :
    optPtrBytes none = List.replicate 8 (AbstractByte.Init 0 none) := rfl
theorem optPtrBytes_some (k : Nat) (a : Int) : optPtrBytes (some (k, a)) = ptrBytes k a := rfl

@[minirust_length] theorem optPtrBytes_length (p : Option (Nat × Int)) : (optPtrBytes p).length = 8 := by
  cases p with
  | none => rfl
  | some p => rfl

@[minirust_length] theorem i64Bytes_length (v : Int) : (i64Bytes v).length = 8 := rfl

-- The size of a node whose pointer fields are not known yet (a case split comes when a field is
-- read).
attribute [minirust_simps] optPtrBytes_length ptrBytes_length i64Bytes_length

/-- An address where a `Box` (or reference) to a value of `size` bytes and alignment 8 may
point: aligned, not null, and the value fits below `2^64`. -/
def BoxAddr (a : Int) (size : Nat) : Prop :=
  a % 8 = 0 ∧ 0 < a ∧ a + size < 18446744073709551616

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

/-! ## Function pointers -/

/-- Function `n` is at pointer `p` in the function-pointer table `fp`: both lookups a call
makes (the pointer of `n`, and the function at a pointer) give it. The second is stated with the
instance the step uses (`Memory.decEqProvenance` of `BasicMemory`), so that it rewrites. -/
def FnAt (fp : Map FnName (ThinPointer BasicProvenance)) (n : FnName)
    (p : ThinPointer BasicProvenance) : Prop :=
  List.lookup n fp = some p ∧
    List.find? (fun (x : FnName × ThinPointer (Prov (BasicMemory Unit Unit))) =>
      @decide (x.2 = p) (@instDecidableEqThinPointer (Prov (BasicMemory Unit Unit))
        Memory.decEqProvenance x.2 p)) fp = some (n, p)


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
