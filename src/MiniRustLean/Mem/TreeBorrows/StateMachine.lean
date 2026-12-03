import MiniRustLean.Prelude.Main

/-!
# Tree Borrows: the state machines

Port of `upstream/minirust/spec/mem/tree_borrows/state_machine_unprotected.md`,
`state_machine_protected.md` and `state_machine.md`, in that order (each file uses the one
before). It starts with the enums `Protected`, `NodeRelation` and `AccessKind` of `tree.md`,
which the state machines use. A transition that "gets stuck" is UB (`throwUB`).
-/

namespace MiniRust

/-- `Protected` (spec/mem/tree_borrows/tree.md): whether a node is protected by a function call,
and by which kind of protector. -/
inductive Protected where
  | Strong
  | Weak
  | No
  deriving DecidableEq, Repr, Inhabited

/-- `Protected::yes` (spec/mem/tree_borrows/tree.md): either strongly or weakly protected. -/
def Protected.yes (self : Protected) : Bool := self != .No

/-- `NodeRelation` (spec/mem/tree_borrows/tree.md): the accessed node is the node itself or one
of its descendants (`Local`), or any other node (`Foreign`). -/
inductive NodeRelation where
  | Local
  | Foreign
  deriving DecidableEq, Repr, Inhabited

/-- `AccessKind` (spec/mem/tree_borrows/tree.md). -/
inductive AccessKind where
  | Read
  | Write
  deriving DecidableEq, Repr, Inhabited

/-! ## The unprotected state machine (state_machine_unprotected.md) -/

/-- `PermissionUnprot` (spec/mem/tree_borrows/state_machine_unprotected.md). -/
inductive PermissionUnprot where
  /-- A shared reference to interior mutable data. -/
  | Cell
  /-- A two-phase borrow during its reservation phase. -/
  | Reserved
  /-- An interior mutable two-phase borrow during its reservation phase. -/
  | ReservedIm
  /-- An activated (written to) mutable reference: it must actually be unique right now. -/
  | Unique
  /-- A shared (immutable) reference. -/
  | Frozen
  /-- A dead reference. -/
  | Disabled
  deriving DecidableEq, Repr, Inhabited

namespace PermissionUnprot

/-- `PermissionUnprot::local_read`. -/
def local_read : PermissionUnprot → Result PermissionUnprot
  | .Disabled => throwUB "Tree Borrows: local read of Disabled reference"
  -- All other states are kept unchanged.
  | perm => pure perm

/-- `PermissionUnprot::local_write`. -/
def local_write : PermissionUnprot → Result PermissionUnprot
  | .Frozen => throwUB "Tree Borrows: local write of Frozen reference"
  | .Disabled => throwUB "Tree Borrows: local write of Disabled reference"
  | .Cell => pure .Cell
  | _ => pure .Unique

/-- `PermissionUnprot::foreign_read`. -/
def foreign_read : PermissionUnprot → Result PermissionUnprot
  | .Reserved => pure .Reserved
  | .Unique => pure .Frozen
  -- All other states are kept unchanged.
  | perm => pure perm

/-- `PermissionUnprot::foreign_write`. -/
def foreign_write : PermissionUnprot → Result PermissionUnprot
  | .Cell => pure .Cell
  | .ReservedIm => pure .ReservedIm
  -- All other states become Disabled.
  | _ => pure .Disabled

/-- `PermissionUnprot::transition`. -/
def transition (self : PermissionUnprot) (access_kind : AccessKind)
    (node_relation : NodeRelation) : Result PermissionUnprot :=
  match node_relation, access_kind with
  | .Local, .Read => self.local_read
  | .Local, .Write => self.local_write
  | .Foreign, .Read => self.foreign_read
  | .Foreign, .Write => self.foreign_write

/-- `PermissionUnprot::prevents_deallocation`: unprotected references never do. -/
def prevents_deallocation (_self : PermissionUnprot) : Bool := false

/-- `PermissionUnprot::init_access`: everything except `Cell` gets an initial read access. -/
def init_access : PermissionUnprot → Option AccessKind
  | .Cell => none
  | _ => some .Read

end PermissionUnprot

/-! ## The protected state machine (state_machine_protected.md) -/

/-- `PermissionProt` (spec/mem/tree_borrows/state_machine_protected.md). -/
inductive PermissionProt where
  /-- A shared reference to interior mutable data. -/
  | Cell
  /-- A protected/noalias node where no writes happened yet. -/
  | Reserved (had_local_read : Bool) (had_foreign_read : Bool)
  /-- An activated (written to) mutable reference: it must actually be unique right now. -/
  | Unique
  /-- A shared (immutable) reference. -/
  | Frozen (had_local_read : Bool)
  /-- A reference that experienced a foreign write; it cannot be used locally anymore. -/
  | Disabled
  deriving DecidableEq, Repr, Inhabited

namespace PermissionProt

/-- `PermissionProt::local_read`. -/
def local_read : PermissionProt → Result PermissionProt
  | .Cell => pure .Cell
  | .Reserved _ had_foreign_read => pure (.Reserved true had_foreign_read)
  | .Unique => pure .Unique
  | .Frozen _ => pure (.Frozen true)
  | .Disabled => throwUB "Tree Borrows: local read of protected Disabled reference"

/-- `PermissionProt::local_write`. -/
def local_write : PermissionProt → Result PermissionProt
  | .Cell => pure .Cell
  | .Unique => pure .Unique
  | .Reserved _ false => pure .Unique
  | .Reserved _ true =>
    throwUB "Tree Borrows: local write to protected Reserved reference that had a foreign read"
  | .Frozen _ => throwUB "Tree Borrows: local write to protected Frozen reference"
  -- we don't know anymore if we were shared or mutable in this state
  | .Disabled => throwUB "Tree Borrows: local write to protected Disabled reference"

/-- `PermissionProt::foreign_read`. -/
def foreign_read : PermissionProt → Result PermissionProt
  | .Cell => pure .Cell
  | .Unique => throwUB "Tree Borrows: foreign read of protected Unique reference"
  | .Reserved had_local_read _ => pure (.Reserved had_local_read true)
  -- Frozen and Disabled are kept unchanged.
  | .Frozen had_local_read => pure (.Frozen had_local_read)
  | .Disabled => pure .Disabled

/-- `PermissionProt::foreign_write`. The message for `Unique` says "read", as in the spec. -/
def foreign_write : PermissionProt → Result PermissionProt
  | .Cell => pure .Cell
  | .Frozen true =>
    throwUB "Tree Borrows: foreign write of protected Frozen reference which had a local read"
  | .Reserved true _ =>
    throwUB "Tree Borrows: foreign write of protected Reserved reference which had a local read"
  | .Unique => throwUB "Tree Borrows: foreign read of protected Unique reference"
  -- not yet locally accessed states become Disabled
  | .Frozen false | .Reserved false _ => pure .Disabled
  | .Disabled => pure .Disabled

/-- `PermissionProt::transition`. -/
def transition (self : PermissionProt) (access_kind : AccessKind)
    (node_relation : NodeRelation) : Result PermissionProt :=
  match node_relation, access_kind with
  | .Local, .Read => self.local_read
  | .Local, .Write => self.local_write
  | .Foreign, .Read => self.foreign_read
  | .Foreign, .Write => self.foreign_write

/-- `PermissionProt::init_access`: everything except `Cell` gets an initial read access,
`Unique` an initial write. -/
def init_access : PermissionProt → Option AccessKind
  | .Cell => none
  | .Unique => some .Write
  | _ => some .Read

/-- `PermissionProt::unprotect`: the unprotected permission after the protector ends, and the
protector end access to perform, if any. -/
def unprotect : PermissionProt → PermissionUnprot × Option AccessKind
  | .Unique => (.Unique, some .Write)
  | .Reserved true _ => (.Reserved, some .Read)
  | .Reserved false _ => (.Reserved, none)
  | .Frozen true => (.Frozen, some .Read)
  | .Frozen false => (.Frozen, none)
  | .Disabled => (.Disabled, none)
  | .Cell => (.Cell, none)

/-- `PermissionProt::prevents_deallocation`: whether a strong protector on this permission
blocks deallocation (it was locally accessed; never for `Cell`). -/
def prevents_deallocation : PermissionProt → Bool
  | .Unique => true
  | .Reserved had_local_read _ | .Frozen had_local_read => had_local_read
  | .Disabled => false
  | .Cell => false

end PermissionProt

/-! ## The combined state machine (state_machine.md) -/

/-- `Permission` (spec/mem/tree_borrows/state_machine.md): which of the two state machines is in
use. -/
inductive Permission where
  | Unprot (p : PermissionUnprot)
  | Prot (p : PermissionProt)
  deriving DecidableEq, Repr, Inhabited

namespace Permission

/-- `Permission::transition` (the spec mutates `self`; here the new permission is returned). -/
def transition (self : Permission) (access_kind : AccessKind) (node_relation : NodeRelation) :
    Result Permission :=
  match self with
  | .Unprot p => do pure (.Unprot (← p.transition access_kind node_relation))
  | .Prot p => do pure (.Prot (← p.transition access_kind node_relation))

/-- `Permission::unprotect`: only called on protected permissions (`unreachable!` otherwise). -/
def unprotect : Permission → Result (Permission × Option AccessKind)
  | .Unprot _ => specPanic "Permission::unprotect called on an unprotected permission"
  | .Prot p =>
    let (new_perm, access) := p.unprotect
    pure (.Unprot new_perm, access)

/-- `Permission::prevents_deallocation`. -/
def prevents_deallocation : Permission → Bool
  | .Unprot p => p.prevents_deallocation
  | .Prot p => p.prevents_deallocation

/-- `Permission::matches_protector`: the node invariant (protected nodes have protected
permissions, unprotected nodes unprotected ones). -/
def matches_protector (self : Permission) («protected» : Protected) : Bool :=
  if «protected».yes then
    match self with | .Prot _ => true | .Unprot _ => false
  else
    match self with | .Unprot _ => true | .Prot _ => false

/-- `Permission::init_access`: the implicit access when a node is created. -/
def init_access : Permission → Option AccessKind
  | .Unprot p => p.init_access
  | .Prot p => p.init_access

end Permission

end MiniRust
