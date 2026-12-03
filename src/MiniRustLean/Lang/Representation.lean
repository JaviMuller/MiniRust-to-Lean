import MiniRustLean.Lang.Machine

/-!
# MiniRust representation relation

Port of `upstream/minirust/spec/lang/representation.md`: `decode`, `encode`, the discriminant
helpers, `check_value` (well-formed values), typed memory accesses and `transmute`.

The spec's `decode` returns `Option<Value>` and `encode` returns a byte list; both can also
`panic!` on spec bugs, so here they return `Result (Option Value)` and `Result (List Byte)`.

Wide pointers: the spec decodes/encodes them by recursing on `PtrType::as_wide_pair` (a tuple
of a thin pointer at offset 0 and the metadata at offset `PTR_SIZE`). That type is not a
subterm of the pointer type, so here the recursion is unfolded by hand into exactly the two
field decodes/encodes the spec performs (`decodeWidePtr`, `encodeWidePtr`).

The generic properties (last section of the spec file) are not part of the semantics; proving
them is future work.
-/

namespace MiniRust
variable {M : Type} [Memory M]

/-! ## List helpers (libspecr `List`) -/

/-- libspecr `List::subslice_with_length`. -/
def subsliceWithLength {α : Type} (l : List α) (start len : Nat) : List α :=
  (l.drop start).take len

/-- libspecr `List::write_subslice_at_index`. -/
def writeSubsliceAtIndex {α : Type} (l : List α) (start : Nat) (src : List α) : List α :=
  l.take start ++ src ++ l.drop (start + src.length)

variable {P : Type} [DecidableEq P]

/-! ## Rust's `{:?}` of types

The UB message of `typed_load` prints the type with Rust's `{:?}`: the `Debug` derived for the
spec's types (`Name { field: value, .. }` for struct-like variants, `Name(value)` for tuple-like
ones, `Name` for unit variants), plus libspecr's own `Debug` impls: `Size(n bytes)`,
`Align(n bytes)`, `Int` as a number, `List([a, b])`, `Map({k: v})`, `Name(n)`. libspecr's `Map`
is an `im::HashMap`, whose `Debug` (with the `specialization` that `minirun`'s nightly build
enables) prints the entries sorted by key (`Ord`). -/

/-- Rust `{:?}` of a `Size` (libspecr: `Size(n bytes)`). -/
def Size.debug (s : Size) : String := s!"Size({s} bytes)"

/-- Rust `{:?}` of an `Align` (libspecr: `Align(n bytes)`). -/
def Align.debug (a : Align) : String := s!"Align({a} bytes)"

/-- Rust `{:?}` of a `bool`. -/
def debugBool (b : Bool) : String := if b then "true" else "false"

/-- Rust `{:?}` of an `Option`, given the `{:?}` of its content. -/
def debugOption {α : Type} (f : α → String) : Option α → String
  | none => "None"
  | some a => s!"Some({f a})"

/-- libspecr `List`'s `{:?}`, given the `{:?}` of each element. -/
def debugList (elems : List String) : String := "List([" ++ ", ".intercalate elems ++ "])"

/-- libspecr `Map`'s `{:?}`: entries sorted by key (`le` is Rust's `Ord` on the keys), given
the `{:?}` of each key and value. -/
def debugMap {K : Type} (le : K → K → Bool) (key : K → String) (entries : List (K × String)) :
    String :=
  let sorted := entries.mergeSort (fun a b => le a.1 b.1)
  "Map({" ++ ", ".intercalate (sorted.map fun (k, v) => key k ++ ": " ++ v) ++ "})"

/-- Rust `{:?}` of an `IntType`. -/
def IntType.debug (it : IntType) : String :=
  let sg := match it.signed with | .Signed => "Signed" | .Unsigned => "Unsigned"
  s!"IntType \{ signed: {sg}, size: {Size.debug it.size} }"

/-- Rust `{:?}` of a `TraitName` (a newtype around libspecr's `Name`). -/
def TraitName.debug (n : TraitName) : String := s!"TraitName(Name({n.id}))"

/-- Rust `{:?}` of a `TupleHeadLayout`. -/
def TupleHeadLayout.debug (h : TupleHeadLayout) : String :=
  s!"TupleHeadLayout \{ end: {Size.debug h.end}, align: {Align.debug h.align}, \
    packed_align: {debugOption Align.debug h.packed_align} }"

/-- Rust `{:?}` of a `LayoutStrategy`. -/
def LayoutStrategy.debug : LayoutStrategy → String
  | .Sized s a => s!"Sized({Size.debug s}, {Align.debug a})"
  | .Slice s a => s!"Slice({Size.debug s}, {Align.debug a})"
  | .TraitObject n => s!"TraitObject({n.debug})"
  | .Tuple head tail => s!"Tuple \{ head: {head.debug}, tail: {tail.debug} }"

/-- Rust `{:?}` of a list of `(Offset, Size)` pairs (unsafe cells, union chunks). -/
def debugCells (cells : List (Offset × Size)) : String :=
  debugList (cells.map fun (o, s) => s!"({Size.debug o}, {Size.debug s})")

/-- Rust `{:?}` of an `UnsafeCellStrategy`. -/
def UnsafeCellStrategy.debug : UnsafeCellStrategy → String
  | .Sized cells => s!"Sized \{ cells: {debugCells cells} }"
  | .Slice cells => s!"Slice \{ element_cells: {debugCells cells} }"
  | .TraitObject => "TraitObject"
  | .Tuple head tail => s!"Tuple \{ head_cells: {debugCells head}, tail_cells: {tail.debug} }"

/-- Rust `{:?}` of a `PointeeInfo`. -/
def PointeeInfo.debug (p : PointeeInfo) : String :=
  s!"PointeeInfo \{ layout: {p.layout.debug}, inhabited: {debugBool p.inhabited}, \
    unsafe_cells: {p.unsafe_cells.debug}, freeze: {debugBool p.freeze}, unpin: {debugBool p.unpin} }"

/-- Rust `{:?}` of a `PointerMetaKind`. -/
def PointerMetaKind.debug : PointerMetaKind → String
  | .None => "None"
  | .ElementCount => "ElementCount"
  | .VTablePointer n => s!"VTablePointer({n.debug})"

/-- Rust `{:?}` of a `PtrType`. -/
def PtrType.debug : PtrType → String
  | .Ref m p =>
    let m := match m with | .Mutable => "Mutable" | .Immutable => "Immutable"
    s!"Ref \{ mutbl: {m}, pointee: {p.debug} }"
  | .Box p => s!"Box \{ pointee: {p.debug} }"
  | .Raw k => s!"Raw \{ meta_kind: {k.debug} }"
  | .Fn => "Fn"
  | .VTable n => s!"VTable({n.debug})"

/-- Rust's `Ord` on `(Int, Int)` (lexicographic), as `≤`. -/
def intPairLe (a b : Int × Int) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

mutual
/-- Rust `{:?}` of a `Discriminator`. -/
def Discriminator.debug : Discriminator → String
  | .Known d => s!"Known({d})"
  | .Invalid => "Invalid"
  | .Branch o vt fb children =>
    s!"Branch \{ offset: {Size.debug o}, value_type: {vt.debug}, fallback: {fb.debug}, \
      children: {debugMap intPairLe (fun (a, b) => s!"({a}, {b})") (Discriminator.childrenDebug children)} }"
termination_by structural d => d

/-- The children of a `Branch`, each with its `{:?}` (unsorted). -/
def Discriminator.childrenDebug :
    List ((Int × Int) × Discriminator) → List ((Int × Int) × String)
  | [] => []
  | (r, d) :: rest => (r, d.debug) :: Discriminator.childrenDebug rest
termination_by structural l => l
end

mutual
/-- Rust `{:?}` of a `Type`, as in the UB message of `typed_load` (`minirun` prints
`format!("load at type {ty:?} …")`). -/
def Ty.debug : Ty → String
  | .Int it => s!"Int({it.debug})"
  | .Bool => "Bool"
  | .Ptr p => s!"Ptr({p.debug})"
  | .Tuple fields head unsized =>
    s!"Tuple \{ sized_fields: {debugList (Ty.fieldsDebug fields)}, sized_head_layout: {head.debug}, \
      unsized_field: {Ty.optDebug unsized} }"
  | .Array elem count => s!"Array \{ elem: {elem.debug}, count: {count} }"
  | .Slice elem => s!"Slice \{ elem: {elem.debug} }"
  | .Union fields chunks size align =>
    s!"Union \{ fields: {debugList (Ty.fieldsDebug fields)}, chunks: {debugCells chunks}, \
      size: {Size.debug size}, align: {Align.debug align} }"
  | .Enum variants dty discr size align =>
    s!"Enum \{ variants: {debugMap (· ≤ ·) toString (Ty.variantsDebug variants)}, \
      discriminant_ty: {dty.debug}, discriminator: {discr.debug}, size: {Size.debug size}, \
      align: {Align.debug align} }"
  | .TraitObject n => s!"TraitObject({n.debug})"
termination_by structural t => t

/-- The `(offset, type)` pairs of `Fields`, each as `{:?}`. -/
def Ty.fieldsDebug : List (Offset × Ty) → List String
  | [] => []
  | (o, t) :: rest => s!"({Size.debug o}, {t.debug})" :: Ty.fieldsDebug rest
termination_by structural l => l

/-- An optional (unsized) field. -/
def Ty.optDebug : Option Ty → String
  | none => "None"
  | some t => s!"Some({t.debug})"
termination_by structural o => o

/-- The variants of an enum, each with its `{:?}` (unsorted). -/
def Ty.variantsDebug : List (Int × Variant) → List (Int × String)
  | [] => []
  | (k, v) :: rest => (k, Variant.debug v) :: Ty.variantsDebug rest
termination_by structural l => l

/-- Rust `{:?}` of a `Variant`. -/
def Variant.debug : Variant → String
  | .mk ty tagger =>
    s!"Variant \{ ty: {ty.debug}, tagger: {debugMap (· ≤ ·) Size.debug
      (tagger.map fun (o, it, v) => (o, s!"({it.debug}, {v})"))} }"
termination_by structural v => v
end

/-! ## Integers and thin pointers -/

/-- `Type::decode` for `Type::Int`. -/
def decodeInt (it : IntType) (bytes : List (AbstractByte P)) : Result (Option (Value P)) := do
  if bytes.length != it.size then specPanic "decode of Type::Int with invalid length"
  -- Fails if any byte is `Uninit`.
  pure ((bytes.mapM AbstractByte.data).map fun data => .Int (T.ENDIANNESS.decode it.signed data))

/-- `Type::decode` for `Type::Bool` (spec/lang/representation.md). A separate function so that
`Ty.decode .Bool bytes` has one unconditional equation; inlined, Lean's equation generator splits
the inner `match bytes` into one equation per byte pattern, which `simp` cannot use when `bytes`
is not a literal list. -/
def decodeBool (bytes : List (AbstractByte P)) : Result (Option (Value P)) := do
  if bytes.length != 1 then specPanic "decode of Type::Bool with invalid length"
  pure (match bytes with
    | [.Init 0 _] => some (.Bool false)
    | [.Init 1 _] => some (.Bool true)
    | _ => none)

/-- `Type::encode` for `Type::Int`. -/
def encodeInt (it : IntType) (i : Int) : Result (List (AbstractByte P)) := do
  -- `Endianness::encode` will do the integer's bound check.
  let data ← unwrapOr "encode of Type::Int: value out of bounds"
    (T.ENDIANNESS.encode it.signed it.size i)
  pure (data.map (AbstractByte.Init · none))

/-- `decode_ptr` (spec/lang/representation.md). -/
def decode_ptr (bytes : List (AbstractByte P)) : Result (Option (ThinPointer P)) := do
  if bytes.length != T.PTR_SIZE then specPanic "decode of thin pointer with invalid length"
  -- Convert into list of bytes; fail if any byte is uninitialized.
  let some bytes_data := bytes.mapM AbstractByte.data | pure none
  let addr := T.ENDIANNESS.decode .Unsigned bytes_data
  -- Get the provenance. Must be the same for all bytes, else we use `None`.
  let first := (bytes.head?.bind AbstractByte.provenance_frag).map (·.provenance)
  let provenance := bytes.zipIdx.foldl (fun acc (byte, idx) =>
    match byte.provenance_frag with
    | some frag => if frag.position == (idx : Int) && some frag.provenance == acc then acc else none
    | none => none) first
  pure (some { addr, provenance })

/-- `encode_ptr` (spec/lang/representation.md). -/
def encode_ptr (ptr : ThinPointer P) : Result (List (AbstractByte P)) := do
  let bytes_data ← unwrapOr "encode_ptr: address out of bounds"
    (T.ENDIANNESS.encode .Unsigned T.PTR_SIZE ptr.addr)
  pure (bytes_data.zipIdx.map fun (b, i) =>
    .Init b (ptr.provenance.map fun provenance => { provenance, position := (i : Int) }))

/-- `PointerMetaKind::decode_value` (spec/lang/representation.md). -/
def PointerMetaKind.decode_value : PointerMetaKind → Value P → Result (Option (PointerMeta P))
  | .None, .Tuple [] => pure none
  | .ElementCount, .Int count => pure (some (.ElementCount count))
  | .VTablePointer _, .Ptr ⟨ptr, none⟩ => pure (some (.VTablePointer ptr))
  | _, _ => specPanic "PointerMeta::decode_value called with invalid value"

/-- `PointerMetaKind::encode_as_value` (spec/lang/representation.md). -/
def PointerMetaKind.encode_as_value : PointerMetaKind → Option (PointerMeta P) → Result (Value P)
  | .None, none => pure unit_value
  | .ElementCount, some (.ElementCount count) => pure (.Int count)
  | .VTablePointer _, some (.VTablePointer ptr) => pure (.Ptr (ptr.widen none))
  | _, _ => specPanic "PointerMeta::encode_as_value called with invalid value"

/-- `Type::decode` of the metadata field of `as_wide_pair` (its type is `meta_kind.ty()`:
`usize` or a thin vtable pointer). -/
def decodeMetaField (k : PointerMetaKind) (bytes : List (AbstractByte P)) :
    Result (Option (Value P)) :=
  match k with
  | .ElementCount => decodeInt (IntType.usize_ty T) bytes
  | .VTablePointer _ => do
    let some p ← decode_ptr bytes | pure none
    pure (some (.Ptr (p.widen none)))
  | .None => specPanic "as_wide_pair of a thin pointer"

/-- `Type::decode` for `Type::Ptr` (spec/lang/representation.md). -/
def decodePtr (ptr_type : PtrType) (bytes : List (AbstractByte P)) : Result (Option (Value P)) :=
  match ptr_type.as_wide_pair T with
  | some (.Tuple _ h _) => do
    -- Decoding the pair type `(*const (), meta_ty)`: the tuple decode, unfolded.
    let (size, _) := h.head_size_and_align
    if bytes.length != size then specPanic "decode of Type::Tuple with invalid length"
    let some thin ← decode_ptr (subsliceWithLength bytes 0 T.PTR_SIZE) | pure none
    let some meta_val ← decodeMetaField ptr_type.meta_kind
        (subsliceWithLength bytes T.PTR_SIZE T.PTR_SIZE) | pure none
    -- This metadata might not be well-formed, but we are allowed to return ill-formed pointers.
    let md ← ptr_type.meta_kind.decode_value meta_val
    if md.isNone then specPanic "as_wide_pair always returns a suitable metadata type"
    pure (some (.Ptr (thin.widen md)))
  | some _ => specPanic "as_wide_pair always returns a tuple type"
  | none => do
    -- Handle thin pointers.
    let some ptr ← decode_ptr bytes | pure none
    pure (some (.Ptr (ptr.widen none)))

/-- `Type::encode` for `Type::Ptr` (spec/lang/representation.md). -/
def encodePtr (ptr_type : PtrType) (ptr : Pointer P) : Result (List (AbstractByte P)) :=
  match ptr_type.as_wide_pair T with
  | some (.Tuple _ h _) => do
    let meta_value ← ptr_type.meta_kind.encode_as_value ptr.metadata
    -- Encoding the pair type: the tuple encode, unfolded.
    let (size, _) := h.head_size_and_align
    let thin_bytes ← encode_ptr ptr.thin_pointer
    let meta_bytes ← match ptr_type.meta_kind, meta_value with
      | .ElementCount, .Int c => encodeInt (IntType.usize_ty T) c
      | .VTablePointer _, .Ptr ⟨q, none⟩ => encode_ptr q
      | _, _ => specPanic "encode: metadata value does not match its type"
    let bytes := List.replicate size (AbstractByte.Uninit)
    let bytes := writeSubsliceAtIndex bytes 0 thin_bytes
    pure (writeSubsliceAtIndex bytes T.PTR_SIZE meta_bytes)
  | some _ => specPanic "as_wide_pair always returns a tuple type"
  | none => do
    if ptr.metadata.isSome then specPanic "ptr_type and value have mismatching metadata"
    encode_ptr ptr.thin_pointer

/-! ## Enum discriminants -/

/-- Find the child of a `Discriminator::Branch` whose range contains `val`, with a proof that
it is one of the children (for termination). -/
def findChild (children : List ((Int × Int) × Discriminator)) (val : Int) :
    Option { d : Discriminator // ∃ r, (r, d) ∈ children } :=
  match children.attach.find? (fun ⟨((s, e), _), _⟩ => s ≤ val && val < e) with
  | some ⟨(r, d), h⟩ => some ⟨d, r, h⟩
  | none => none

/-- `decode_discriminant` (spec/lang/representation.md). -/
def decode_discriminant {m : Type → Type} [Monad m] [MonadExceptOf Outcome m]
    (accessor : Offset → Size → m (List (AbstractByte P))) : Discriminator → m (Option Int)
  | .Known val => pure (some val)
  | .Invalid => pure none
  | .Branch offset value_type fallback children => do
    let bytes ← accessor offset value_type.size
    let some (.Int val) ← liftResult (decodeInt value_type bytes) | pure none
    match findChild children val with
    | some ⟨child, _⟩ => decode_discriminant accessor child
    | none => decode_discriminant accessor fallback
termination_by d => sizeOf d
decreasing_by
  all_goals simp_wf
  · rename_i h
    obtain ⟨r, hr⟩ := h
    have := List.sizeOf_lt_of_mem hr
    simp at this
    omega
  · omega

/-- `encode_discriminant` (spec/lang/representation.md). -/
def encode_discriminant {m : Type → Type} [Monad m] [MonadExceptOf Outcome m]
    (accessor : Offset → List (AbstractByte P) → m Unit)
    (tagger : Map Offset (IntType × Int)) : m Unit := do
  for (offset, (value_type, value)) in tagger do
    let bytes ← liftResult (encodeInt value_type value)
    accessor offset bytes

/-- Look up a variant by discriminant, with a membership proof (for termination). -/
def findVariant (variants : List (Int × Variant)) (d : Int) :
    Option { v : Variant // (d, v) ∈ variants } :=
  match variants.attach.find? (fun ⟨(k, _), _⟩ => k == d) with
  | some ⟨(k, v), h⟩ => if hk : k = d then some ⟨v, hk ▸ h⟩ else none
  | none => none

theorem sizeOf_variant_ty_lt {variants : List (Int × Variant)} {d : Int} {ty : Ty}
    {tagger : List (Offset × (IntType × Int))} (h : (d, Variant.mk ty tagger) ∈ variants) :
    sizeOf ty < sizeOf variants := by
  have := List.sizeOf_lt_of_mem h
  simp at this
  omega

theorem sizeOf_field_lt {fields : List (Offset × Ty)} {o : Offset} {ty : Ty}
    (h : (o, ty) ∈ fields) : sizeOf ty < sizeOf fields := by
  have := List.sizeOf_lt_of_mem h
  simp at this
  omega

/-! ## Type-directed encode/decode -/

/-- `Type::decode` (spec/lang/representation.md): decode a list of bytes into a value, or
`none` if the bytes are not a valid encoding. -/
def Ty.decode : Ty → List (AbstractByte P) → Result (Option (Value P))
  | .Bool, bytes => decodeBool bytes
  | .Int it, bytes => decodeInt it bytes
  | .Ptr ptr_type, bytes => decodePtr ptr_type bytes
  | .Tuple sized_fields sized_head_layout unsized_field, bytes => do
    if unsized_field.isSome then specPanic "decode of Type::Tuple with unsized field"
    let (size, _) := sized_head_layout.head_size_and_align
    if bytes.length != size then specPanic "decode of Type::Tuple with invalid length"
    let vals ← sized_fields.attach.mapM fun ⟨(offset, ty), _⟩ => do
      let sz ← ty.expectSize "WF ensures all sized tuple fields are sized"
      ty.decode (subsliceWithLength bytes offset sz)
    pure ((vals.mapM id).map .Tuple)
  | .Array elem count, bytes => do
    let elem_size ← elem.expectSize "WF ensures array element is sized"
    let full_size := elem_size * count.toNat
    if bytes.length != full_size then specPanic "decode of Type::Array with invalid length"
    let vals ← (List.range count.toNat).mapM fun i =>
      elem.decode (subsliceWithLength bytes (i * elem_size) elem_size)
    pure ((vals.mapM id).map .Tuple)
  | .Union _ chunks size _, bytes => do
    if bytes.length != size then specPanic "decode of Type::Union with invalid length"
    pure (some (.Union (chunks.map fun (offset, sz) => subsliceWithLength bytes offset sz)))
  | .Enum variants _ discriminator size _, bytes => do
    if bytes.length != size then specPanic "decode of Type::Enum with invalid length"
    let some discriminant ← decode_discriminant (m := Result)
        (fun offset sz => pure (subsliceWithLength bytes offset sz)) discriminator
      | pure none
    match findVariant variants discriminant with
    | some ⟨.mk ty _, _⟩ => do
      let some value ← ty.decode bytes | pure none
      pure (some (.Variant discriminant value))
    | none => specPanic "decode of Type::Enum: invalid discriminant"
  | .Slice _, _ => specPanic "decode of Type::Slice"
  | .TraitObject _, _ => specPanic "decode of Type::TraitObject"
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_field_lt (by assumption); omega)
    | (have := sizeOf_variant_ty_lt (by assumption); omega)
    | (have := sizeOf_field_lt (List.of_mem_zip (by assumption)).1; omega)

/-- `Type::encode` (spec/lang/representation.md). -/
def Ty.encode : Ty → Value P → Result (List (AbstractByte P))
  | .Bool, .Bool b => pure [.Init (if b then 1 else 0) none]
  | .Int it, .Int i => encodeInt it i
  | .Ptr ptr_type, .Ptr ptr => encodePtr ptr_type ptr
  | .Tuple sized_fields sized_head_layout unsized_field, .Tuple values => do
    if unsized_field.isSome then specPanic "encode of Type::Tuple with unsized field"
    let (size, _) := sized_head_layout.head_size_and_align
    if values.length != sized_fields.length then specPanic "encode of Type::Tuple: wrong arity"
    (sized_fields.attach.zip values).foldlM (fun bytes (⟨(offset, ty), _⟩, value) => do
      pure (writeSubsliceAtIndex bytes offset (← ty.encode value)))
      (List.replicate size .Uninit)
  | .Array elem count, .Tuple values => do
    if (values.length : _root_.Int) != count then specPanic "encode of Type::Array: wrong length"
    let elem_size ← elem.expectSize "WF ensures array element is sized"
    let chunks ← values.mapM fun value => do
      let bytes ← elem.encode value
      if bytes.length != elem_size then specPanic "encode of Type::Array: wrong element size"
      pure bytes
    pure chunks.flatten
  | .Union _ chunks size _, .Union chunk_data => do
    if chunk_data.length != chunks.length then specPanic "encode of Type::Union: wrong chunks"
    (chunks.zip chunk_data).foldlM (fun bytes ((offset, sz), data) => do
      if sz != data.length then specPanic "encode of Type::Union: wrong chunk size"
      pure (writeSubsliceAtIndex bytes offset data))
      (List.replicate size .Uninit)
  | .Enum variants _ _ _ _, .Variant discriminant data => do
    match findVariant variants discriminant with
    | some ⟨.mk variant tagger, _⟩ => do
      let bytes ← variant.encode data
      -- Write tag into the bytes around the data.
      let (_, bytes) ← (encode_discriminant (m := StateT (List (AbstractByte P)) Result)
        (fun offset value_bytes => modify fun bytes => writeSubsliceAtIndex bytes offset value_bytes)
        tagger).run bytes
      pure bytes
    | none => specPanic "encode of Type::Enum: invalid discriminant"
  | _, _ => specPanic "encode: value does not match type"
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_field_lt (by assumption); omega)
    | (have := sizeOf_variant_ty_lt (by assumption); omega)
    | (have := sizeOf_field_lt (List.of_mem_zip (by assumption)).1; omega)

/-! ## Well-formed values -/

namespace Machine

/-- `Machine::check_ptr_metadata` (spec/lang/representation.md). -/
def check_ptr_metadata (m : Machine M) (md : Option (PointerMeta (Prov M))) (kind : PointerMetaKind) :
    Result Unit :=
  match md, kind with
  | none, .None => pure ()
  | some (.ElementCount num), .ElementCount =>
    -- `self.check_value(Value::Int(num), Type::Int(usize))`
    ensureElseUB ((IntType.usize_ty T).can_represent num) "Value::Int: invalid integer value"
  | some (.VTablePointer ptr), .VTablePointer trait_name => do
    -- `self.check_ptr(ptr.widen(None), PtrType::VTable(trait_name))`
    ensureElseUB (Int.inBounds ptr.addr .Unsigned T.PTR_SIZE) "Value::Ptr: pointer out-of-bounds"
    let vtable ← m.vtable_from_ptr ptr
    ensureElseUB (vtable.trait_name == trait_name) "Value::Ptr: invalid vtable in metadata"
  | _, _ => throwUB "Value::Ptr: invalid metadata"

/-- `Machine::check_ptr` (spec/lang/representation.md). -/
def check_ptr (m : Machine M) (ptr : Ptr M) (ptr_ty : PtrType) : Result Unit := do
  ensureElseUB (Int.inBounds ptr.thin_pointer.addr .Unsigned T.PTR_SIZE)
    "Value::Ptr: pointer out-of-bounds"
  -- This has to be checked first, to ensure we can e.g. compute size/align below.
  m.check_ptr_metadata ptr.metadata ptr_ty.meta_kind
  match ptr_ty with
  | .Ref _ pointee | .Box pointee =>
    let size ← m.compute_size pointee.layout ptr.metadata
    let align ← m.compute_align pointee.layout ptr.metadata
    ensureElseUB (Int.inBounds size .Signed T.PTR_SIZE) "Value::Ptr: total size exeeds isize::MAX"
    ensureElseUB (ptr.thin_pointer.addr != 0) "Value::Ptr: null safe pointer"
    ensureElseUB (Align.isAligned align ptr.thin_pointer.addr) "Value::Ptr: unaligned safe pointer"
    ensureElseUB pointee.inhabited "Value::Ptr: safe pointer to uninhabited type"
    ensureElseUB (match m.mem.dereferenceable ptr.thin_pointer size with
        | .ok _ => true | .error _ => false)
      "Value::Ptr: non-dereferenceable safe pointer"
  | .VTable trait_name =>
    let vtable ← m.vtable_from_ptr ptr.thin_pointer
    ensureElseUB (vtable.trait_name == trait_name) "Value::Ptr: invalid vtable in metadata"
  | .Fn =>
    ensureElseUB (ptr.thin_pointer.addr != 0) "Value::Ptr: null function pointer"
  | .Raw _ => pure ()

/-- `Machine::check_value` (spec/lang/representation.md). -/
def check_value (m : Machine M) : (Val M) → Ty → Result Unit
  | .Int i, .Int int_ty => ensureElseUB (int_ty.can_represent i) "Value::Int: invalid integer value"
  | .Bool _, .Bool => pure ()
  | .Ptr ptr, .Ptr ptr_ty => m.check_ptr ptr ptr_ty
  | .Tuple vals, .Tuple sized_fields _ unsized_field => do
    if unsized_field.isSome then specPanic "Value: unsized structs cannot be represented as values"
    ensureElseUB (vals.length == sized_fields.length) "Value::Tuple: invalid number of fields"
    for (val, ⟨(_, ty), _⟩) in vals.zip sized_fields.attach do
      m.check_value val ty
  | .Tuple vals, .Array elem count => do
    ensureElseUB ((vals.length : Int) == count) "Value::Tuple: invalid number of elements"
    for val in vals do
      m.check_value val elem
  | .Union chunk_data, .Union _ chunks _ _ => do
    ensureElseUB (chunk_data.length == chunks.length) "Value::Union: invalid chunk size"
    for (data, (_, size)) in chunk_data.zip chunks do
      ensureElseUB (data.length == size) "Value::Union: invalid chunk data"
  | .Variant discriminant data, .Enum variants _ _ _ _ =>
    match findVariant variants discriminant with
    | some ⟨.mk ty _, _⟩ => m.check_value data ty
    | none => throwUB "Value::Variant: invalid discrimant"
  | _, .Slice _ => specPanic "Value: slices cannot be represented as values"
  | _, .TraitObject _ => specPanic "Value: trait objects cannot be represented as values"
  | _, _ => specPanic "Value: value does not match type"
termination_by _ ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_field_lt (by assumption); omega)
    | (have := sizeOf_variant_ty_lt (by assumption); omega)
    | (have := sizeOf_field_lt (List.of_mem_zip (by assumption)).1; omega)

/-! ## Typed memory accesses -/

/-- `Machine::typed_store` (spec/lang/representation.md). -/
def typed_store (ptr : TPtr M) (val : Val M) (ty : Ty) (align : Align) (atomicity : Atomicity) :
    MachineM M Unit := do
  -- All values floating around in MiniRust must be well-formed.
  match (← get).check_value val ty with
  | .ok _ => pure ()
  | .error _ => specPanic "trying to store a value which is ill-formed for its type"
  let bytes ← liftResult (ty.encode val)
  memStore ptr bytes align atomicity

/-- `Machine::typed_load` (spec/lang/representation.md). -/
def typed_load (ptr : TPtr M) (ty : Ty) (align : Align) (atomicity : Atomicity) : MachineM M (Val M) := do
  let size ← liftResult (ty.expectSize "the callers ensure `ty` is sized")
  let bytes ← memLoad ptr size align atomicity
  match ← liftResult (ty.decode bytes) with
  | some val =>
    -- Ensures we only produce well-formed values.
    liftResult ((← get).check_value val ty)
    pure val
  | none =>
    throwUB s!"load at type {ty.debug} but the data in memory violates the language invariant"

/-- `Machine::transmute` (spec/lang/representation.md). -/
def transmute (m : Machine M) (val : Val M) (type1 type2 : Ty) : Result (Val M) := do
  let s1 ← type1.expectSize "WF ensures sized operands"
  let s2 ← type2.expectSize "WF ensures sized operands"
  if s1 != s2 then specPanic "transmute: sizes differ"
  let bytes ← type1.encode val
  match ← type2.decode bytes with
  | some raw_value =>
    m.check_value raw_value type2
    pure raw_value
  | none => throwUB "transmuted value is not valid at new type"

end Machine

end MiniRust
