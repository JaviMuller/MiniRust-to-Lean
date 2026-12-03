import MiniRustLean.Mem.TreeBorrows.StateMachine

/-!
# Tree Borrows: the tree

Port of `upstream/minirust/spec/mem/tree_borrows/tree.md` (the enums at its start are in
`MiniRustLean.Mem.TreeBorrows.StateMachine`), with the `Path` type of `memory.md`.

The spec mutates nodes in place (`&mut self`); here every operation returns the new node.
When an operation ends in UB the spec may have changed part of the tree already; the Lean
operation returns only the error. The difference is not observable: UB ends the execution
(`docs/DEVIATIONS.md`). Recursion over the children is structural (mutual definitions with a
function on the list of children), so no definition is `partial`.

Representation: `Node.permissions` is an `Array` (one entry per byte of the allocation, indexed
by offset), the spec's `List`; `Node.children` stays a `List`.
-/

namespace MiniRust

/-- `type ChildId = Int;` (spec/mem/tree_borrows/memory.md): the index of a child in the list of
child nodes. -/
abbrev ChildId := Int

/-- `type Path = List<ChildId>;` (spec/mem/tree_borrows/memory.md): a path from the root of a
tree to some node inside the tree. -/
abbrev Path := List ChildId

/-- `Node` (spec/mem/tree_borrows/tree.md). -/
structure Node where
  children : List Node
  /-- State for each location. -/
  permissions : Array Permission
  /-- Whether the node is protected by a function call. Invariant: all `permissions` are `Prot`
  if `protected.yes()`, all `Unprot` otherwise. -/
  «protected» : Protected
  deriving Inhabited

mutual
/-- The text of `Repr Node`, in the shape a derived `Repr` would give. Written by hand: the derived `Repr` of a
nested inductive is a `partial` (opaque) function, which the trusted base excludes. -/
def Node.format : Node → Std.Format
  | ⟨children, permissions, «protected»⟩ =>
    "{ children := " ++ Std.Format.bracket "[" (Std.Format.joinSep (Node.formatList children) ", ") "]" ++
      ", permissions := " ++ repr permissions ++ ", protected := " ++ repr «protected» ++ " }"

/-- `Node.format` of each child. -/
def Node.formatList : List Node → List Std.Format
  | [] => []
  | c :: cs => c.format :: Node.formatList cs
end

instance : Repr Node := ⟨fun n _ => n.format⟩

/-- libspecr `List::mutate_at` with a fallible closure, on an array: replace element `i` by
`f` of it. An index out of range panics in libspecr (`Outcome.specPanic` here). -/
def mutateAt {α : Type} (a : Array α) (i : Int) (f : α → Result α) : Result (Array α) :=
  if h : 0 ≤ i ∧ i.toNat < a.size then do
    let x ← f a[i.toNat]
    pure (a.set i.toNat x)
  else specPanic "List::mutate_at: index out of range"

/-- libspecr `List::split_first`. -/
def List.split_first {α : Type} : List α → Option (α × List α)
  | [] => none
  | a :: l => some (a, l)

namespace Node

/-- `Node::transition`: the state transition on all locations `offset_in_alloc ..
offset_in_alloc + size` of `self`. `node_relation` is the accessed node's relation to `self`.
The loop runs over `List.range size` (offset `offset_in_alloc + i`), the same offsets in the
same order, which symbolic execution unfolds as a list literal. -/
def transition (self : Node) (node_relation : NodeRelation) (access_kind : AccessKind)
    (offset_in_alloc : Offset) (size : Size) : Result Node := do
  let mut permissions := self.permissions
  for i in List.range size do
    permissions ←
      mutateAt permissions (offset_in_alloc + i : Nat) (·.transition access_kind node_relation)
  pure { self with permissions }

/-- The `sub_path` of the loops over the children in `Node::access` and
`Node::release_protector`: the rest of the path if it continues to child `child_id`. -/
def subPath (path : Option Path) (child_id : Int) : Option Path :=
  match path.bind List.split_first with
  | some (head, tail) => if head == child_id then some tail else none
  | none => none

mutual
/-- `Node::access`: the state transition on `self` and all its descendants. `path` is the path
from `self` to the accessed node, `none` if the accessed node is not a descendant of `self`. -/
def access (self : Node) (path : Option Path) (access_kind : AccessKind)
    (offset_in_alloc : Offset) (size : Size) : Result Node :=
  match self with
  | ⟨children, _, _⟩ => do
    -- Indicates whether the accessed node is a local or foreign *from the perspective of `self`*.
    let node_relation := if path.isSome then NodeRelation.Local else NodeRelation.Foreign
    -- Perform state transition on `self`.
    let node ← self.transition node_relation access_kind offset_in_alloc size
    -- Then on the children, in order.
    let children ← accessChildren children 0 path access_kind offset_in_alloc size
    pure { node with children }

/-- The loop `for child_id in Int::ZERO..self.children.len()` of `Node::access`, from child
`child_id` on. -/
def accessChildren (children : List Node) (child_id : Int) (path : Option Path)
    (access_kind : AccessKind) (offset_in_alloc : Offset) (size : Size) : Result (List Node) :=
  match children with
  | [] => pure []
  | child :: rest => do
    let child ← child.access (subPath path child_id) access_kind offset_in_alloc size
    let rest ← accessChildren rest (child_id + 1) path access_kind offset_in_alloc size
    pure (child :: rest)
end

/-- `Node::is_leaf`. -/
def is_leaf (self : Node) : Bool := self.children.length == 0

/-- `Node::access_node`: apply `f` to the node at `path` (from `self`), returning `f`'s output
and the new tree. An invalid path panics. -/
def access_node {O : Type} (self : Node) (path : Path) (f : Node → Result (O × Node)) :
    Result (O × Node) :=
  match path with
  | [] => f self
  | sub_root_id :: sub_path => do
    -- If `self` is a leaf and the path keeps going, then the path is invalid.
    if self.is_leaf then specPanic "Node::access_node: invalid node path"
    -- Find the right child, and recursively search for the target node
    -- (`self.children.mutate_at(sub_root_id, …)`).
    if h : 0 ≤ sub_root_id ∧ sub_root_id.toNat < self.children.length then
      let (o, child) ← self.children[sub_root_id.toNat].access_node sub_path f
      pure (o, { self with children := self.children.set sub_root_id.toNat child })
    else specPanic "List::mutate_at: index out of range"

/-- `Node::add_node`: add `child` below the node at `parent_path`; returns the path from `self`
to the new node. -/
def add_node (self : Node) (parent_path : Path) (child : Node) : Result (Path × Node) := do
  let (child_idx, self) ← self.access_node parent_path fun node =>
    pure ((node.children.length : Int), { node with children := node.children ++ [child] })
  pure (parent_path ++ [child_idx], self)

mutual
/-- `Node::release_protector`: release the protector of the node at `path` (from `self`; `none`
if it is not a descendant of `self`) and perform the protector end `accesses` (one optional
access per offset) on all its foreign nodes. -/
def release_protector (self : Node) (path : Option Path) (accesses : List (Option AccessKind)) :
    Result Node :=
  match self with
  | ⟨children, _, _⟩ => do
    let node_relation := if path.isSome then NodeRelation.Local else NodeRelation.Foreign
    -- If `self` is the protected node, we are done: the special access does not apply to its
    -- children, and the node itself is invariant under it.
    if path.any (·.isEmpty) then
      return { self with «protected» := .No }
    let mut permissions := self.permissions
    for (access, offset) in accesses.zipIdx do
      -- `None` means we do nothing.
      let some access := access | continue
      permissions ← mutateAt permissions offset (·.transition access node_relation)
    -- Recursively visit children.
    let children ← releaseChildren children 0 path accesses
    pure { self with permissions, children }

/-- The loop over the children of `Node::release_protector`, from child `child_id` on. -/
def releaseChildren (children : List Node) (child_id : Int) (path : Option Path)
    (accesses : List (Option AccessKind)) : Result (List Node) :=
  match children with
  | [] => pure []
  | child :: rest => do
    let child ← child.release_protector (subPath path child_id) accesses
    let rest ← releaseChildren rest (child_id + 1) path accesses
    pure (child :: rest)
end

mutual
/-- `Node::contains_strong_protector_preventing_deallocation`: some node in the tree is strongly
protected and has a permission that prevents deallocation. -/
def contains_strong_protector_preventing_deallocation : Node → Bool
  | ⟨children, permissions, «protected»⟩ =>
    -- This node must have a protector which is applicable to at least one offset; even if it
    -- has no such protector, we recurse to look in the rest of the tree.
    («protected» == .Strong && permissions.any (·.prevents_deallocation)) ||
      anyChildPreventsDeallocation children

/-- `self.children.any(|child| child.contains_strong_protector_preventing_deallocation())`. -/
def anyChildPreventsDeallocation : List Node → Bool
  | [] => false
  | child :: rest =>
    child.contains_strong_protector_preventing_deallocation || anyChildPreventsDeallocation rest
end

end Node

end MiniRust
