import Lean.Data.Json
import MiniRustLean.Lang.Syntax

/-!
# JSON importer

Decodes the JSON that `minimize --minimize-dump=json` writes (serde's default representation of
the `minirust_rs::lang::Program` types, see `upstream/minirust/tooling/miniutil/src/json.rs`)
into the Lean AST of `MiniRustLean.Lang.Syntax`.

serde conventions mirrored here:
* structs are objects; unit enum variants are strings; other variants are one-key objects
  `{"Variant": payload}` (tuple variants carry an array, struct variants an object);
* `Option` is `null` or the value; tuples and pairs are arrays;
* libspecr `Map`s are arrays of `[key, value]` pairs, `Set`s are arrays;
* `Size`/`Align` are byte counts, names are integers.

The decoders are `partial`: the importer is not part of what `interp` or any theorem depends
on (theorems are about the `Program` term it produces). See `docs/DECISIONS.md`.
-/

namespace MiniRust.Json
open Lean (Json)

abbrev D := Except String

def fail {α : Type} (what : String) (j : Json) : D α :=
  throw s!"expected {what}, got {(j.compress.take 200)}"

def int (j : Json) : D Int :=
  match j with
  | .num n => if n.exponent == 0 then pure n.mantissa else fail "an integer" j
  | _ => fail "an integer" j

def nat (j : Json) : D Nat := do
  let i ← int j
  if i < 0 then fail "a non-negative integer" j else pure i.toNat

def bool (j : Json) : D Bool :=
  match j with
  | .bool b => pure b
  | _ => fail "a boolean" j

def arr (j : Json) : D (List Json) :=
  match j with
  | .arr a => pure a.toList
  | _ => fail "an array" j

def field (j : Json) (k : String) : D Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => fail s!"an object with field `{k}`" j

def opt {α : Type} (f : Json → D α) (j : Json) : D (Option α) :=
  match j with
  | .null => pure none
  | _ => some <$> f j

def pair {α β : Type} (f : Json → D α) (g : Json → D β) (j : Json) : D (α × β) := do
  match ← arr j with
  | [a, b] => pure (← f a, ← g b)
  | _ => fail "a pair" j

def list {α : Type} (f : Json → D α) (j : Json) : D (List α) := do
  (← arr j).mapM f

def map {K V : Type} (f : Json → D K) (g : Json → D V) (j : Json) : D (Map K V) :=
  list (pair f g) j

/-- An externally tagged enum value: its variant name and payload (`none` for unit variants). -/
def variant (j : Json) : D (String × Option Json) :=
  match j with
  | .str s => pure (s, none)
  | .obj kvs => match kvs.toArray with
    | #[⟨k, v⟩] => pure (k, some v)
    | _ => fail "an enum variant" j
  | _ => fail "an enum variant" j

def payload (j : Json) : Option Json → D Json
  | some p => pure p
  | none => fail "an enum variant with a payload" j

/-- A tuple variant's payload with `n` fields. -/
def tupleArgs (j : Json) (p : Option Json) (n : Nat) : D (List Json) := do
  let xs ← arr (← payload j p)
  if xs.length != n then fail s!"a tuple variant with {n} fields" j else pure xs

def size (j : Json) : D Size := nat j
def align (j : Json) : D Align := do
  let a ← nat j
  if Nat.isPowerOfTwoB a then pure a else fail "an alignment (power of two)" j

def signedness (j : Json) : D Signedness := do
  match ← variant j with
  | ("Signed", none) => pure .Signed
  | ("Unsigned", none) => pure .Unsigned
  | _ => fail "a Signedness" j

def intType (j : Json) : D IntType := do
  pure { signed := ← signedness (← field j "signed"), size := ← size (← field j "size") }

def traitName (j : Json) : D TraitName := TraitName.mk <$> nat j
def fnName (j : Json) : D FnName := FnName.mk <$> nat j
def globalName (j : Json) : D GlobalName := GlobalName.mk <$> nat j
def vtableName (j : Json) : D VTableName := VTableName.mk <$> nat j
def traitMethodName (j : Json) : D TraitMethodName := TraitMethodName.mk <$> nat j
def localName (j : Json) : D LocalName := LocalName.mk <$> nat j
def bbName (j : Json) : D BbName := BbName.mk <$> nat j

def tupleHeadLayout (j : Json) : D TupleHeadLayout := do
  pure { «end» := ← size (← field j "end"), align := ← align (← field j "align"),
         packed_align := ← opt align (← field j "packed_align") }

partial def layoutStrategy (j : Json) : D LayoutStrategy := do
  match ← variant j with
  | ("Sized", p) => do
    let [s, a] ← tupleArgs j p 2 | fail "Sized" j
    pure (.Sized (← size s) (← align a))
  | ("Slice", p) => do
    let [s, a] ← tupleArgs j p 2 | fail "Slice" j
    pure (.Slice (← size s) (← align a))
  | ("TraitObject", p) => .TraitObject <$> traitName (← payload j p)
  | ("Tuple", p) => do
    let o ← payload j p
    pure (.Tuple (← tupleHeadLayout (← field o "head")) (← layoutStrategy (← field o "tail")))
  | _ => fail "a LayoutStrategy" j

def cells (j : Json) : D (List (Offset × Size)) := list (pair size size) j

partial def unsafeCellStrategy (j : Json) : D UnsafeCellStrategy := do
  match ← variant j with
  | ("Sized", p) => .Sized <$> cells (← field (← payload j p) "cells")
  | ("Slice", p) => .Slice <$> cells (← field (← payload j p) "element_cells")
  | ("TraitObject", none) => pure .TraitObject
  | ("Tuple", p) => do
    let o ← payload j p
    pure (.Tuple (← cells (← field o "head_cells")) (← unsafeCellStrategy (← field o "tail_cells")))
  | _ => fail "an UnsafeCellStrategy" j

def pointeeInfo (j : Json) : D PointeeInfo := do
  pure { layout := ← layoutStrategy (← field j "layout"),
         inhabited := ← bool (← field j "inhabited"),
         unsafe_cells := ← unsafeCellStrategy (← field j "unsafe_cells"),
         freeze := ← bool (← field j "freeze"),
         unpin := ← bool (← field j "unpin") }

def pointerMetaKind (j : Json) : D PointerMetaKind := do
  match ← variant j with
  | ("None", none) => pure .None
  | ("ElementCount", none) => pure .ElementCount
  | ("VTablePointer", p) => .VTablePointer <$> traitName (← payload j p)
  | _ => fail "a PointerMetaKind" j

def mutability (j : Json) : D Mutability := do
  match ← variant j with
  | ("Mutable", none) => pure .Mutable
  | ("Immutable", none) => pure .Immutable
  | _ => fail "a Mutability" j

def ptrType (j : Json) : D PtrType := do
  match ← variant j with
  | ("Ref", p) => do
    let o ← payload j p
    pure (.Ref (← mutability (← field o "mutbl")) (← pointeeInfo (← field o "pointee")))
  | ("Box", p) => .Box <$> pointeeInfo (← field (← payload j p) "pointee")
  | ("Raw", p) => .Raw <$> pointerMetaKind (← field (← payload j p) "meta_kind")
  | ("Fn", none) => pure .Fn
  | ("VTable", p) => .VTable <$> traitName (← payload j p)
  | _ => fail "a PtrType" j

partial def discriminator (j : Json) : D Discriminator := do
  match ← variant j with
  | ("Known", p) => .Known <$> int (← payload j p)
  | ("Invalid", none) => pure .Invalid
  | ("Branch", p) => do
    let o ← payload j p
    pure (.Branch (← size (← field o "offset")) (← intType (← field o "value_type"))
      (← discriminator (← field o "fallback"))
      (← map (pair int int) discriminator (← field o "children")))
  | _ => fail "a Discriminator" j

mutual
partial def ty (j : Json) : D Ty := do
  match ← variant j with
  | ("Int", p) => .Int <$> intType (← payload j p)
  | ("Bool", none) => pure .Bool
  | ("Ptr", p) => .Ptr <$> ptrType (← payload j p)
  | ("Tuple", p) => do
    let o ← payload j p
    pure (.Tuple (← list (pair size ty) (← field o "sized_fields"))
      (← tupleHeadLayout (← field o "sized_head_layout"))
      (← opt ty (← field o "unsized_field")))
  | ("Array", p) => do
    let o ← payload j p
    pure (.Array (← ty (← field o "elem")) (← int (← field o "count")))
  | ("Slice", p) => .Slice <$> ty (← field (← payload j p) "elem")
  | ("Union", p) => do
    let o ← payload j p
    pure (.Union (← list (pair size ty) (← field o "fields")) (← cells (← field o "chunks"))
      (← size (← field o "size")) (← align (← field o "align")))
  | ("Enum", p) => do
    let o ← payload j p
    pure (.Enum (← map int variantTy (← field o "variants"))
      (← intType (← field o "discriminant_ty")) (← discriminator (← field o "discriminator"))
      (← size (← field o "size")) (← align (← field o "align")))
  | ("TraitObject", p) => .TraitObject <$> traitName (← payload j p)
  | _ => fail "a Type" j

partial def variantTy (j : Json) : D Variant := do
  pure (.mk (← ty (← field j "ty")) (← map size (pair intType int) (← field j "tagger")))
end

def relocation (j : Json) : D Relocation := do
  pure { name := ← globalName (← field j "name"), offset := ← size (← field j "offset") }

def constant (j : Json) : D Constant := do
  match ← variant j with
  | ("Int", p) => .Int <$> int (← payload j p)
  | ("Bool", p) => .Bool <$> bool (← payload j p)
  | ("GlobalPointer", p) => .GlobalPointer <$> relocation (← payload j p)
  | ("FnPointer", p) => .FnPointer <$> fnName (← payload j p)
  | ("VTablePointer", p) => .VTablePointer <$> vtableName (← payload j p)
  | ("PointerWithoutProvenance", p) => .PointerWithoutProvenance <$> int (← payload j p)
  | _ => fail "a Constant" j

def intUnOp (j : Json) : D IntUnOp := do
  match ← variant j with
  | ("Neg", none) => pure .Neg
  | ("BitNot", none) => pure .BitNot
  | ("CountOnes", none) => pure .CountOnes
  | _ => fail "an IntUnOp" j

def castOp (j : Json) : D CastOp := do
  match ← variant j with
  | ("IntToInt", p) => .IntToInt <$> intType (← payload j p)
  | ("Transmute", p) => .Transmute <$> ty (← payload j p)
  | _ => fail "a CastOp" j

def unOp (j : Json) : D UnOp := do
  match ← variant j with
  | ("Int", p) => .Int <$> intUnOp (← payload j p)
  | ("Cast", p) => .Cast <$> castOp (← payload j p)
  | ("GetThinPointer", none) => pure .GetThinPointer
  | ("GetMetadata", none) => pure .GetMetadata
  | ("ComputeSize", p) => .ComputeSize <$> ty (← payload j p)
  | ("ComputeAlign", p) => .ComputeAlign <$> ty (← payload j p)
  | ("VTableMethodLookup", p) => .VTableMethodLookup <$> traitMethodName (← payload j p)
  | _ => fail "an UnOp" j

def intBinOp (j : Json) : D IntBinOp := do
  match ← variant j with
  | ("Add", none) => pure .Add
  | ("AddUnchecked", none) => pure .AddUnchecked
  | ("Sub", none) => pure .Sub
  | ("SubUnchecked", none) => pure .SubUnchecked
  | ("Mul", none) => pure .Mul
  | ("MulUnchecked", none) => pure .MulUnchecked
  | ("Div", none) => pure .Div
  | ("DivExact", none) => pure .DivExact
  | ("Rem", none) => pure .Rem
  | ("Shl", none) => pure .Shl
  | ("ShlUnchecked", none) => pure .ShlUnchecked
  | ("Shr", none) => pure .Shr
  | ("ShrUnchecked", none) => pure .ShrUnchecked
  | ("BitAnd", none) => pure .BitAnd
  | ("BitOr", none) => pure .BitOr
  | ("BitXor", none) => pure .BitXor
  | _ => fail "an IntBinOp" j

def intBinOpWithOverflow (j : Json) : D IntBinOpWithOverflow := do
  match ← variant j with
  | ("Add", none) => pure .Add
  | ("Sub", none) => pure .Sub
  | ("Mul", none) => pure .Mul
  | _ => fail "an IntBinOpWithOverflow" j

def relOp (j : Json) : D RelOp := do
  match ← variant j with
  | ("Lt", none) => pure .Lt
  | ("Gt", none) => pure .Gt
  | ("Le", none) => pure .Le
  | ("Ge", none) => pure .Ge
  | ("Eq", none) => pure .Eq
  | ("Ne", none) => pure .Ne
  | ("Cmp", none) => pure .Cmp
  | _ => fail "a RelOp" j

def binOp (j : Json) : D BinOp := do
  match ← variant j with
  | ("Int", p) => .Int <$> intBinOp (← payload j p)
  | ("IntWithOverflow", p) => .IntWithOverflow <$> intBinOpWithOverflow (← payload j p)
  | ("Rel", p) => .Rel <$> relOp (← payload j p)
  | ("PtrOffset", p) => .PtrOffset <$> bool (← field (← payload j p) "inbounds")
  | ("PtrOffsetFrom", p) => do
    let o ← payload j p
    pure (.PtrOffsetFrom (← bool (← field o "inbounds")) (← bool (← field o "nonneg")))
  | ("ConstructWidePointer", p) => .ConstructWidePointer <$> ptrType (← payload j p)
  | _ => fail "a BinOp" j

mutual
partial def valueExpr (j : Json) : D ValueExpr := do
  match ← variant j with
  | ("Constant", p) => do
    let [c, t] ← tupleArgs j p 2 | fail "Constant" j
    pure (.Constant (← constant c) (← ty t))
  | ("Tuple", p) => do
    let [es, t] ← tupleArgs j p 2 | fail "Tuple" j
    pure (.Tuple (← list valueExpr es) (← ty t))
  | ("Union", p) => do
    let o ← payload j p
    pure (.Union (← int (← field o "field")) (← valueExpr (← field o "expr"))
      (← ty (← field o "union_ty")))
  | ("Variant", p) => do
    let o ← payload j p
    pure (.Variant (← int (← field o "discriminant")) (← valueExpr (← field o "data"))
      (← ty (← field o "enum_ty")))
  | ("GetDiscriminant", p) => .GetDiscriminant <$> placeExpr (← field (← payload j p) "place")
  | ("Load", p) => .Load <$> placeExpr (← field (← payload j p) "source")
  | ("AddrOf", p) => do
    let o ← payload j p
    pure (.AddrOf (← placeExpr (← field o "target")) (← ptrType (← field o "ptr_ty")))
  | ("UnOp", p) => do
    let o ← payload j p
    pure (.UnOp (← unOp (← field o "operator")) (← valueExpr (← field o "operand")))
  | ("BinOp", p) => do
    let o ← payload j p
    pure (.BinOp (← binOp (← field o "operator")) (← valueExpr (← field o "left"))
      (← valueExpr (← field o "right")))
  | _ => fail "a ValueExpr" j

partial def placeExpr (j : Json) : D PlaceExpr := do
  match ← variant j with
  | ("Local", p) => .Local <$> localName (← payload j p)
  | ("Deref", p) => do
    let o ← payload j p
    pure (.Deref (← valueExpr (← field o "operand")) (← ty (← field o "ty")))
  | ("Field", p) => do
    let o ← payload j p
    pure (.Field (← placeExpr (← field o "root")) (← int (← field o "field")))
  | ("Index", p) => do
    let o ← payload j p
    pure (.Index (← placeExpr (← field o "root")) (← valueExpr (← field o "index")))
  | ("Downcast", p) => do
    let o ← payload j p
    pure (.Downcast (← placeExpr (← field o "root")) (← int (← field o "discriminant")))
  | _ => fail "a PlaceExpr" j
end

def statement (j : Json) : D Statement := do
  match ← variant j with
  | ("Assign", p) => do
    let o ← payload j p
    pure (.Assign (← placeExpr (← field o "destination")) (← valueExpr (← field o "source")))
  | ("PlaceMention", p) => .PlaceMention <$> placeExpr (← payload j p)
  | ("SetDiscriminant", p) => do
    let o ← payload j p
    pure (.SetDiscriminant (← placeExpr (← field o "destination")) (← int (← field o "value")))
  | ("Validate", p) => do
    let o ← payload j p
    pure (.Validate (← placeExpr (← field o "place")) (← bool (← field o "fn_entry")))
  | ("Deinit", p) => .Deinit <$> placeExpr (← field (← payload j p) "place")
  | ("StorageLive", p) => .StorageLive <$> localName (← payload j p)
  | ("StorageDead", p) => .StorageDead <$> localName (← payload j p)
  | _ => fail "a Statement" j

def argumentExpr (j : Json) : D ArgumentExpr := do
  match ← variant j with
  | ("ByValue", p) => .ByValue <$> valueExpr (← payload j p)
  | ("InPlace", p) => .InPlace <$> placeExpr (← payload j p)
  | _ => fail "an ArgumentExpr" j

def callingConvention (j : Json) : D CallingConvention := do
  match ← variant j with
  | ("Rust", none) => pure .Rust
  | ("C", none) => pure .C
  | _ => fail "a CallingConvention" j

def intrinsicOp (j : Json) : D IntrinsicOp := do
  match ← variant j with
  | ("Abort", none) => pure .Abort
  | ("Assume", none) => pure .Assume
  | ("Exit", none) => pure .Exit
  | ("PrintStdout", none) => pure .PrintStdout
  | ("PrintStderr", none) => pure .PrintStderr
  | ("Allocate", none) => pure .Allocate
  | ("Deallocate", none) => pure .Deallocate
  | ("Spawn", none) => pure .Spawn
  | ("Join", none) => pure .Join
  | ("RawEq", none) => pure .RawEq
  | ("AtomicStore", none) => pure .AtomicStore
  | ("AtomicLoad", none) => pure .AtomicLoad
  | ("AtomicCompareExchange", none) => pure .AtomicCompareExchange
  | ("AtomicFetchAndOp", p) => .AtomicFetchAndOp <$> intBinOp (← payload j p)
  | ("Lock", p) => do
    match ← variant (← payload j p) with
    | ("Acquire", none) => pure (.Lock .Acquire)
    | ("Release", none) => pure (.Lock .Release)
    | ("Create", none) => pure (.Lock .Create)
    | _ => fail "an IntrinsicLockOp" j
  | ("PointerExposeProvenance", none) => pure .PointerExposeProvenance
  | ("PointerWithExposedProvenance", none) => pure .PointerWithExposedProvenance
  | ("GetUnwindPayload", none) => pure .GetUnwindPayload
  | _ => fail "an IntrinsicOp" j

def terminator (j : Json) : D Terminator := do
  match ← variant j with
  | ("Goto", p) => .Goto <$> bbName (← payload j p)
  | ("Switch", p) => do
    let o ← payload j p
    pure (.Switch (← valueExpr (← field o "value")) (← map int bbName (← field o "cases"))
      (← bbName (← field o "fallback")))
  | ("Unreachable", none) => pure .Unreachable
  | ("Intrinsic", p) => do
    let o ← payload j p
    pure (.Intrinsic (← intrinsicOp (← field o "intrinsic"))
      (← list valueExpr (← field o "arguments")) (← placeExpr (← field o "ret"))
      (← opt bbName (← field o "next_block")))
  | ("Call", p) => do
    let o ← payload j p
    pure (.Call (← valueExpr (← field o "callee"))
      (← callingConvention (← field o "calling_convention"))
      (← list argumentExpr (← field o "arguments")) (← placeExpr (← field o "ret"))
      (← opt bbName (← field o "next_block")) (← opt bbName (← field o "unwind_block")))
  | ("Return", none) => pure .Return
  | ("StartUnwind", p) => do
    let o ← payload j p
    pure (.StartUnwind (← valueExpr (← field o "unwind_payload"))
      (← bbName (← field o "unwind_block")))
  | ("StopUnwind", p) => .StopUnwind <$> bbName (← payload j p)
  | ("ResumeUnwind", none) => pure .ResumeUnwind
  | _ => fail "a Terminator" j

def bbKind (j : Json) : D BbKind := do
  match ← variant j with
  | ("Regular", none) => pure .Regular
  | ("Cleanup", none) => pure .Cleanup
  | ("Catch", none) => pure .Catch
  | ("Terminate", none) => pure .Terminate
  | _ => fail "a BbKind" j

def basicBlock (j : Json) : D BasicBlock := do
  pure { statements := ← list statement (← field j "statements"),
         terminator := ← terminator (← field j "terminator"),
         kind := ← bbKind (← field j "kind") }

def function (j : Json) : D Function := do
  pure { locals := ← map localName ty (← field j "locals"),
         args := ← list localName (← field j "args"),
         ret := ← localName (← field j "ret"),
         calling_convention := ← callingConvention (← field j "calling_convention"),
         blocks := ← map bbName basicBlock (← field j "blocks"),
         start := ← bbName (← field j "start"),
         implicit_writes := ← bool (← field j "implicit_writes") }

def byte (j : Json) : D UInt8 := do
  let n ← nat j
  if n < 256 then pure (UInt8.ofNat n) else fail "a byte" j

def global (j : Json) : D Global := do
  pure { bytes := ← list (opt byte) (← field j "bytes"),
         relocations := ← list (pair size relocation) (← field j "relocations"),
         align := ← align (← field j "align") }

def vtable (j : Json) : D VTable := do
  pure { trait_name := ← traitName (← field j "trait_name"),
         size := ← size (← field j "size"),
         align := ← align (← field j "align"),
         cells := ← cells (← field j "cells"),
         methods := ← map traitMethodName fnName (← field j "methods") }

/-- Check that the keys of a map are unique (libspecr maps have unique keys). -/
def uniqueKeys {K V : Type} [BEq K] (what : String) (m : Map K V) : D Unit :=
  let ks := m.map Prod.fst
  if ks.eraseDups.length == ks.length then pure () else throw s!"duplicate keys in {what}"

/-- Decode a whole program. -/
def program (j : Json) : D Program := do
  let p : Program :=
    { functions := ← map fnName function (← field j "functions"),
      start := ← fnName (← field j "start"),
      globals := ← map globalName global (← field j "globals"),
      traits := ← map traitName (list traitMethodName) (← field j "traits"),
      vtables := ← map vtableName vtable (← field j "vtables") }
  uniqueKeys "functions" p.functions
  uniqueKeys "globals" p.globals
  uniqueKeys "vtables" p.vtables
  for (_, f) in p.functions do
    uniqueKeys "locals" f.locals
    uniqueKeys "blocks" f.blocks
  pure p

/-- Parse and decode a program from JSON text. -/
def parseProgram (s : String) : D Program := do
  let j ← Json.parse s
  program j

end MiniRust.Json
