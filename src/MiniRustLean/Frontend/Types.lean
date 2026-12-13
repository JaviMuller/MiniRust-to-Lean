import MiniRustLean.Frontend.Json

/-!
# The entry function's types (`minimize` patch 20)

With `MINIMIZE_TYPES=<file>` and `MINIMIZE_ENTRY=<function>`, the patched `minimize` writes the
types of that function's signature and every type they reach
(`patches/minimize/20-C6-type-dump.patch`). Each type is named as rustc prints it, with full
paths. Its MiniRust `Ty` comes with what a `Ty` leaves out: the names of the fields and variants,
the type a pointer points to, and an ADT's generic arguments. `Entry.call`'s users (the
VerificationGym Rust adapter) lay the arguments out with it, and read the results back.

Like the program importer, the decoder is not part of what `interp` or any theorem depends on.
-/

namespace MiniRust
open Lean (Json)

/-- One type of the dump. `variants` are an ADT's variants in variant-index order, each with
its fields `(name, type)` in declaration order, which is the order of the fields of its MiniRust
type; `args` are an ADT's generic type arguments; `pointee` is the target type of a reference, a
raw pointer or a `Box`; `elem` the element type of an array or a slice; `fields` a tuple's field
types; `base` the base type of a pattern type (`NonNull`'s `(*const T) is !null`). -/
structure TypeInfo where
  ty : Ty
  variants : List (String × List (String × String)) := []
  /-- The discriminant of each variant of an enum (the key of its MiniRust variant), in the order
  of `variants`. -/
  discrs : List Int := []
  args : List String := []
  pointee : Option String := none
  elem : Option String := none
  fields : List String := []
  base : Option String := none
  deriving Inhabited

/-- The dump: the entry function, its argument and return types, and every type they reach. -/
structure TypeTable where
  entry : FnName
  args : List String
  ret : String
  types : List (String × TypeInfo)
  deriving Inhabited

/-- The type named `n`. -/
def TypeTable.get? (t : TypeTable) (n : String) : Option TypeInfo := t.types.lookup n

namespace Json

def str (j : Json) : D String :=
  match j with
  | .str s => pure s
  | _ => fail "a string" j

/-- An optional field holding a type name. -/
def optStr (j : Json) (k : String) : D (Option String) :=
  match j.getObjVal? k with
  | .ok v => some <$> str v
  | .error _ => pure none

/-- One type of the dump. -/
def typeInfo (j : Json) : D TypeInfo := do
  let variants ← match j.getObjVal? "variants" with
    | .ok vs => list (fun v => do
        pure (← str (← field v "name"),
          ← list (fun f => do pure (← str (← field f "name"), ← str (← field f "ty")))
            (← field v "fields"))) vs
    | .error _ => pure []
  let strs (k : String) : D (List String) := match j.getObjVal? k with
    | .ok v => list str v
    | .error _ => pure []
  let discrs ← match j.getObjVal? "variants" with
    | .ok vs => (← arr vs).filterMapM fun v => match v.getObjVal? "discr" with
        | .ok d => some <$> int d
        | .error _ => pure none
    | .error _ => pure []
  pure { ty := ← ty (← field j "ty"), variants, discrs, args := ← strs "args",
         pointee := ← optStr j "pointee", elem := ← optStr j "elem",
         fields := ← strs "fields", base := ← optStr j "base" }

/-- The whole dump. -/
def typeTable (j : Json) : D TypeTable := do
  let types ← match ← field j "types" with
    | .obj kvs => kvs.toList.mapM fun (k, v) => do pure (k, ← typeInfo v)
    | v => fail "an object of types" v
  pure { entry := ← fnName (← field j "entry"), args := ← list str (← field j "args"),
         ret := ← str (← field j "ret"), types }

/-- Parse and decode a type dump from JSON text. -/
def parseTypeTable (s : String) : D TypeTable := do
  typeTable (← Json.parse s)

end Json
end MiniRust
