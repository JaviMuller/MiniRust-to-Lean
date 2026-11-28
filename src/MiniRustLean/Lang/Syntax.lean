import MiniRustLean.Lang.Types

/-!
# MiniRust abstract syntax

Port of `upstream/minirust/spec/lang/syntax.md`. Names (`FnName`, `LocalName`, …) are
`libspecr::Name`s, which `minimize` serialises as integers.

Inside inductive declarations, `Map K V` is spelled out as `List (K × V)` (the kernel does not
unfold `abbrev`s in nested occurrences).
-/

namespace MiniRust

/-- `FnName` (spec/lang/syntax.md). -/
structure FnName where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable
/-- `GlobalName` (spec/lang/syntax.md). -/
structure GlobalName where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable
/-- `VTableName` (spec/lang/syntax.md). -/
structure VTableName where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable
/-- `TraitMethodName` (spec/lang/syntax.md). -/
structure TraitMethodName where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable
/-- `LocalName` (spec/lang/syntax.md). -/
structure LocalName where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable
/-- `BbName` (spec/lang/syntax.md). -/
structure BbName where
  id : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `Relocation` (spec/lang/syntax.md): a pointer into a global allocation. -/
structure Relocation where
  name : GlobalName
  offset : Offset
  deriving DecidableEq, Repr, Inhabited

/-- `Constant` (spec/lang/syntax.md). -/
inductive Constant where
  /-- A mathematical integer, used for `i*`/`u*` types. -/
  | Int (i : Int)
  /-- A Boolean value, used for `bool`. -/
  | Bool (b : Bool)
  /-- A pointer pointing into a global allocation with a given offset. -/
  | GlobalPointer (r : Relocation)
  /-- A pointer pointing to a function. -/
  | FnPointer (f : FnName)
  /-- A pointer pointing to a vtable. -/
  | VTablePointer (v : VTableName)
  /-- A pointer with constant address, not pointing into any allocation. -/
  | PointerWithoutProvenance (addr : Address)
  deriving DecidableEq, Repr, Inhabited

/-- `IntUnOp` (spec/lang/syntax.md). -/
inductive IntUnOp where
  | Neg | BitNot | CountOnes
  deriving DecidableEq, Repr, Inhabited

/-- `CastOp` (spec/lang/syntax.md). -/
inductive CastOp where
  | IntToInt (int_type : IntType)
  | Transmute (ty : Ty)
  deriving BEq, Repr, Inhabited

/-- `UnOp` (spec/lang/syntax.md). -/
inductive UnOp where
  | Int (op : IntUnOp)
  | Cast (op : CastOp)
  | GetThinPointer
  | GetMetadata
  | ComputeSize (ty : Ty)
  | ComputeAlign (ty : Ty)
  | VTableMethodLookup (method : TraitMethodName)
  deriving BEq, Repr, Inhabited

/-- `IntBinOp` (spec/lang/syntax.md). -/
inductive IntBinOp where
  | Add | AddUnchecked | Sub | SubUnchecked | Mul | MulUnchecked | Div | DivExact | Rem
  | Shl | ShlUnchecked | Shr | ShrUnchecked | BitAnd | BitOr | BitXor
  deriving DecidableEq, Repr, Inhabited

/-- `IntBinOpWithOverflow` (spec/lang/syntax.md). -/
inductive IntBinOpWithOverflow where
  | Add | Sub | Mul
  deriving DecidableEq, Repr, Inhabited

/-- `RelOp` (spec/lang/syntax.md). -/
inductive RelOp where
  | Lt | Gt | Le | Ge | Eq | Ne | Cmp
  deriving DecidableEq, Repr, Inhabited

/-- `BinOp` (spec/lang/syntax.md). -/
inductive BinOp where
  | Int (op : IntBinOp)
  | IntWithOverflow (op : IntBinOpWithOverflow)
  | Rel (op : RelOp)
  | PtrOffset (inbounds : Bool)
  | PtrOffsetFrom (inbounds : Bool) (nonneg : Bool)
  | ConstructWidePointer (ptr_ty : PtrType)
  deriving DecidableEq, Repr, Inhabited

mutual
/-- `ValueExpr` (spec/lang/syntax.md): evaluates to a `Value`. -/
inductive ValueExpr where
  /-- Just return a constant value. -/
  | Constant (c : Constant) (ty : Ty)
  /-- An n-tuple, used for arrays, structs, tuples (including unit). -/
  | Tuple (exprs : List ValueExpr) (ty : Ty)
  /-- A `Union` value. -/
  | Union (field : Int) (expr : ValueExpr) (union_ty : Ty)
  /-- A variant of an enum type. -/
  | Variant (discriminant : Int) (data : ValueExpr) (enum_ty : Ty)
  /-- Read the discriminant of an enum type. -/
  | GetDiscriminant (place : PlaceExpr)
  /-- Load a value from memory. -/
  | Load (source : PlaceExpr)
  /-- Create a pointer (raw pointer or reference) to a place. -/
  | AddrOf (target : PlaceExpr) (ptr_ty : PtrType)
  /-- Unary operators. -/
  | UnOp (operator : UnOp) (operand : ValueExpr)
  /-- Binary operators. -/
  | BinOp (operator : BinOp) (left : ValueExpr) (right : ValueExpr)

/-- `PlaceExpr` (spec/lang/syntax.md): evaluates to a `Place`. -/
inductive PlaceExpr where
  /-- Denotes a local variable. -/
  | Local (name : LocalName)
  /-- Dereference a value (of pointer/reference type). -/
  | Deref (operand : ValueExpr) (ty : Ty)
  /-- Project to a field. -/
  | Field (root : PlaceExpr) (field : Int)
  /-- Index to an array or slice element. -/
  | Index (root : PlaceExpr) (index : ValueExpr)
  /-- Enum variant downcast. -/
  | Downcast (root : PlaceExpr) (discriminant : Int)
end

deriving instance Repr for ValueExpr, PlaceExpr
instance : Inhabited ValueExpr := ⟨.Constant (.Bool false) .Bool⟩
instance : Inhabited PlaceExpr := ⟨.Local ⟨0⟩⟩

/-- `Statement` (spec/lang/syntax.md). -/
inductive Statement where
  /-- Copy value from `source` to `destination`. -/
  | Assign (destination : PlaceExpr) (source : ValueExpr)
  /-- Evaluate a place without accessing it. -/
  | PlaceMention (place : PlaceExpr)
  /-- Set the discriminant of the variant at `destination` to `value`. -/
  | SetDiscriminant (destination : PlaceExpr) (value : Int)
  /-- Ensure that `place` contains a valid value of its type (else UB). -/
  | Validate (place : PlaceExpr) (fn_entry : Bool)
  /-- De-initialize a place. -/
  | Deinit (place : PlaceExpr)
  /-- Allocate the backing store for this local. -/
  | StorageLive (name : LocalName)
  /-- Deallocate the backing store for this local. -/
  | StorageDead (name : LocalName)
  deriving Repr, Inhabited

/-- `ArgumentExpr` (spec/lang/syntax.md). -/
inductive ArgumentExpr where
  /-- Pass a copy of this value to the function. -/
  | ByValue (value : ValueExpr)
  /-- Pass the argument value in-place. -/
  | InPlace (place : PlaceExpr)
  deriving Repr, Inhabited

/-- `CallingConvention` (spec/lang/syntax.md). -/
inductive CallingConvention where
  | Rust | C
  deriving DecidableEq, Repr, Inhabited

/-- `IntrinsicLockOp` (spec/lang/syntax.md). -/
inductive IntrinsicLockOp where
  | Acquire | Release | Create
  deriving DecidableEq, Repr, Inhabited

/-- `IntrinsicOp` (spec/lang/syntax.md). -/
inductive IntrinsicOp where
  | Abort | Assume | Exit | PrintStdout | PrintStderr | Allocate | Deallocate | Spawn | Join
  | RawEq | AtomicStore | AtomicLoad | AtomicCompareExchange
  | AtomicFetchAndOp (op : IntBinOp)
  | Lock (op : IntrinsicLockOp)
  | PointerExposeProvenance
  | PointerWithExposedProvenance
  | GetUnwindPayload
  deriving DecidableEq, Repr, Inhabited

/-- `Terminator` (spec/lang/syntax.md). -/
inductive Terminator where
  /-- Just jump to the next block. -/
  | Goto (block : BbName)
  /-- Jump to `cases[value]`, or to `fallback` if no case matches. -/
  | Switch (value : ValueExpr) (cases : Map Int BbName) (fallback : BbName)
  /-- If this is ever executed, we have UB. -/
  | Unreachable
  /-- Invoke the given intrinsic operation with the given arguments. -/
  | Intrinsic (intrinsic : IntrinsicOp) (arguments : List ValueExpr) (ret : PlaceExpr)
      (next_block : Option BbName)
  /-- Call the given function with the given arguments. -/
  | Call (callee : ValueExpr) (calling_convention : CallingConvention)
      (arguments : List ArgumentExpr) (ret : PlaceExpr) (next_block : Option BbName)
      (unwind_block : Option BbName)
  /-- Return from the current function. -/
  | Return
  /-- Starts unwinding, jump to the indicated cleanup block. -/
  | StartUnwind (unwind_payload : ValueExpr) (unwind_block : BbName)
  /-- Stops unwinding, jump to the indicated regular block. -/
  | StopUnwind (block : BbName)
  /-- Ends this function call. The unwinding continues at the caller's stack frame. -/
  | ResumeUnwind
  deriving Repr, Inhabited

/-- `BbKind` (spec/lang/syntax.md). -/
inductive BbKind where
  | Regular | Cleanup | Catch | Terminate
  deriving DecidableEq, Repr, Inhabited

/-- `BasicBlock` (spec/lang/syntax.md). -/
structure BasicBlock where
  statements : List Statement
  terminator : Terminator
  kind : BbKind
  deriving Repr, Inhabited

/-- `Function` (spec/lang/syntax.md). -/
structure Function where
  /-- The locals of this function, and their type. -/
  locals : Map LocalName Ty
  /-- A list of locals that are initially filled with the function arguments. -/
  args : List LocalName
  /-- The name of a local that holds the return value when the function returns. -/
  ret : LocalName
  /-- The call calling convention of this function. -/
  calling_convention : CallingConvention
  /-- Associate each basic block name with the associated block. -/
  blocks : Map BbName BasicBlock
  /-- The basic block where execution starts. -/
  start : BbName
  /-- Whether implicit writes are enabled for this function. -/
  implicit_writes : Bool
  deriving Repr, Inhabited

/-- `Global` (spec/lang/syntax.md). -/
structure Global where
  /-- The raw bytes of the allocation. `None` represents uninitialized bytes. -/
  bytes : List (Option UInt8)
  /-- Cross-references pointing to other global allocations. -/
  relocations : List (Offset × Relocation)
  /-- The alignment with which this global shall be allocated. -/
  align : Align
  deriving Repr, Inhabited

/-- `VTable` (spec/lang/syntax.md). -/
structure VTable where
  trait_name : TraitName
  size : Size
  align : Align
  cells : List (Offset × Size)
  methods : Map TraitMethodName FnName
  deriving Repr, Inhabited

/-- `Program` (spec/lang/syntax.md): a closed MiniRust program. -/
structure Program where
  functions : Map FnName Function
  start : FnName
  globals : Map GlobalName Global
  traits : Map TraitName (List TraitMethodName)
  vtables : Map VTableName VTable
  deriving Repr, Inhabited

end MiniRust
