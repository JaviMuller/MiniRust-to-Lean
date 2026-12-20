import MiniRustLean.Proof.EntryBox

/-!
# The cells the adapter places for arguments

`CellSpec`: the allocations VerificationGym's Rust adapter places before `Entry.call` (a slice's
integers, an integer or `bool` behind a reference, a node of an `Option<Box<N>>` tree, an
`Option<Box<N>>` behind a reference), and `ImageOk.slices`: `ImageOk` of an image of such cells and
arguments that are integers, `bool`s, references to cells, or `Option<Box<N>>` trees passed by
value (`SliceArg`). A node's contents point to other cells (`cellChild`); its children must be
nodes of the same size (`KidsIn`). `nodeBytes_val`: the bytes of a placed node (`NodeBytes`, so
`Rep.otree`'s description of trees applies).
-/

namespace MiniRust
namespace Entry
open Init (AddrFit startFrame)

/-- A cell the adapter places for an argument: the integers of a slice (on the heap), an integer
or `bool` behind a reference (on the stack), a node of an `Option<Box<N>>` tree (on the heap, or on
the stack when behind a reference: payload integers `xs`, children `cs` as cell indices, `none` null), or an `Option<Box<N>>` behind
a reference (on the stack, the root's cell). -/
inductive CellSpec where
  | ints (it : IntType) (xs : List Int)
  | int (it : IntType) (x : Int)
  | bool (b : Bool)
  | node (kind : AllocationKind) (spec : NodeSpec) (sz : Nat) (xs : List Int) (cs : List (Option Nat))
  | box (sz : Nat) (root : Option Nat)
  /-- A cell of any type `ty`, holding the value `f ps` when the cells are at `ps` (`EntryOwned`:
  structs, enums, buffers of `Vec`s, …). -/
  | any (kind : AllocationKind) (ty : Ty) (f : List (ThinPointer BasicProvenance) → Val BasicMemory)

/-- The cell's type and kind. -/
def CellSpec.cell : CellSpec → Ty × AllocationKind
  | .ints it xs => (.Array (.Int it) xs.length, .Heap)
  | .int it _ => (.Int it, .Stack)
  | .bool _ => (.Bool, .Stack)
  | .node kind spec sz _ _ => (nodeTy spec sz, kind)
  | .box sz _ => (optBoxTy sz 8, .Stack)
  | .any kind ty _ => (ty, kind)

/-- The pointer to child cell `c` (`none`: null), the cells being at `ps`. -/
def cellChild (ps : List (ThinPointer BasicProvenance)) (c : Option Nat) : Option (ThinPointer BasicProvenance) :=
  c.map (ps.getD · default)

/-- The value of a node's field in slot `s` (`slots`): a payload integer or a child. -/
def nodeSlot (ps : List (ThinPointer BasicProvenance)) (xs : List Int) (cs : List (Option Nat)) :
    Sum Nat Nat → Val BasicMemory
  | .inl i => .Int (xs.getD i 0)
  | .inr i => optBoxVal (cellChild ps (cs.getD i none))

/-- The cell's contents, the cells being at `ps`. -/
def CellSpec.val (ps : List (ThinPointer BasicProvenance)) : CellSpec → Val BasicMemory
  | .ints _ xs => .Tuple (xs.map .Int)
  | .int _ x => .Int x
  | .bool b => .Bool b
  | .node _ spec _ xs cs => .Tuple ((slots spec).map (nodeSlot ps xs cs))
  | .box _ r => optBoxVal (cellChild ps r)
  | .any _ _ f => f ps

/-- The cells' addresses fit the cells, which do not overlap. -/
structure AddrsOk (ss : List CellSpec) (addrs : List Int) : Prop where
  len : addrs.length = ss.length
  fit : ∀ (c : Nat) (s : CellSpec) (a : Int), ss[c]? = some s → addrs[c]? = some a →
    AddrFit (cellSize s.cell.1) (cellAlign s.cell.1) a
  /-- No two cells overlap. -/
  apart : ∀ (c d : Nat) (s t : CellSpec) (a b : Int), c < d → ss[c]? = some s → ss[d]? = some t →
    addrs[c]? = some a → addrs[d]? = some b →
    (a + (cellSize s.cell.1 : Int) ≤ b ∨ b + (cellSize t.cell.1 : Int) ≤ a) ∧ a ≠ b

/-- In `M`, allocation `n + c` is live at cell `c`'s address, with at least its size. -/
def CellsIn (M : Machine BasicMemory) (n : Nat) (ss : List CellSpec) (addrs : List Int) : Prop :=
  ∀ (c : Nat) (s : CellSpec) (a : Int), ss[c]? = some s → addrs[c]? = some a → ∃ al, M.mem.memory.allocations.arr[n + c]? = some al ∧
    al.live = true ∧ al.addr = a ∧ cellSize s.cell.1 ≤ al.size

/-- A node's payload integers `xs` fit their fields of `spec`, and `cs` has one child per child
field. -/
def NodeFits {β : Type} : NodeSpec → List Int → List β → Prop
  | [], [], [] => True
  | (_, some it) :: fs, x :: xs, cs => 0 < it.size ∧ it.can_represent x = true ∧ NodeFits fs xs cs
  | (_, none) :: fs, xs, _ :: cs => NodeFits fs xs cs
  | _, _, _ => False

/-- A node layout: `sz` a multiple of 8 below `2^63`, its fields within `sz` bytes and pairwise
disjoint (per problem: `decide`). -/
def NodeLayoutOk (spec : NodeSpec) (sz : Nat) : Prop :=
  sz % 8 = 0 ∧ sz < 9223372036854775808 ∧ (spec.map fun f => (f.1, nodeFieldTy sz f.2)).Pairwise Disj ∧
    ∀ f ∈ spec, f.1 + (nodeFieldTy sz f.2).sizeN ≤ sz

/-- The cell can be placed: its integers representable, of a valid size. -/
def CellSpec.Ok : CellSpec → Prop
  | .ints it xs => (∀ i ∈ xs, it.can_represent i = true) ∧ 0 < it.size ∧
      T.valid_size (it.size * xs.length) = true
  | .int it x => it.can_represent x = true ∧ T.valid_size it.size = true
  | .bool _ => True
  | .node _ spec sz xs cs => NodeLayoutOk spec sz ∧ NodeFits spec xs cs
  | .box sz _ => sz % 8 = 0 ∧ sz < 9223372036854775808
  | .any _ ty _ => ∃ sz a, sizeAlign ty = .ok (sz, a) ∧ T.valid_size sz = true

/-- `c` is null or the index of a node cell of `sz` bytes. -/
def KidRef (ss : List CellSpec) (sz : Nat) : Option Nat → Prop
  | none => True
  | some c => ∃ kind spec xs cs, ss[c]? = some (.node kind spec sz xs cs)

/-- The value `f` (of the cells' pointers) of type `ty` is placeable among the cells `ss`, wherever
they are: it encodes to its size, and is well-formed in a machine holding the cells. -/
def ValOk (ss : List CellSpec) (ty : Ty) (f : List (ThinPointer BasicProvenance) → Val BasicMemory) : Prop :=
  ∀ (n : Nat) (addrs : List Int), AddrsOk ss addrs →
    (∃ bs, ty.encode (P := BasicProvenance) (f (cellPtrs n addrs)) = .ok bs ∧ bs.length = cellSize ty) ∧
    ∀ M : Machine BasicMemory, CellsIn M n ss addrs → M.check_value (f (cellPtrs n addrs)) ty = .ok ()

/-- The cells a cell points to are nodes of the size its type says. -/
def CellSpec.KidsIn (ss : List CellSpec) : CellSpec → Prop
  | .node _ _ sz _ cs => ∀ k ∈ cs, KidRef ss sz k
  | .box sz r => KidRef ss sz r
  | .any _ ty f => ValOk ss ty f
  | _ => True

theorem valid_size_of_lt {n : Nat} (h : n < 9223372036854775808) : T.valid_size n = true := by
  simp only [Target.valid_size, Int.inBounds_eq_fast, Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64,
    Size.bits]
  simp only [Nat.reduceMul, Int.reducePow, Int.reduceDiv, Nat.succ_ne_zero, ite_false, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

theorem cellSize_nodeTy (spec : NodeSpec) {sz : Nat} (h : sz % 8 = 0) : cellSize (nodeTy spec sz) = sz := by
  simp [cellSize, sizeAlign_nodeTy spec h]

theorem cellAlign_nodeTy (spec : NodeSpec) {sz : Nat} (h : sz % 8 = 0) : cellAlign (nodeTy spec sz) = 8 := by
  simp [cellAlign, sizeAlign_nodeTy spec h]

theorem CellSpec.sized (s : CellSpec) (h : s.Ok) :
    ∃ sz a, sizeAlign s.cell.1 = .ok (sz, a) ∧ T.valid_size sz = true := by
  cases s with
  | ints it xs => exact ⟨_, _, sizeAlign_intArray _ _, h.2.2⟩
  | int it x =>
    refine ⟨it.size, it.align T, ?_, h.2⟩
    simp [CellSpec.cell, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
      LayoutStrategy.align?, unwrapOr]; rfl
  | bool b => exact ⟨1, 1, rfl, by decide⟩
  | node kind spec sz xs cs => exact ⟨sz, 8, sizeAlign_nodeTy spec h.1.1, valid_size_of_lt h.1.2.1⟩
  | box sz r => exact ⟨8, _, sizeAlign_optPtrTy _, by decide⟩
  | any kind ty f => exact h

/-! ## Children: where a node's pointers lead -/

/-- A child cell as `Rep.otree`'s nullable pointer: allocation `n + c` at its address. -/
def kidOf (n : Nat) (addrs : List Int) (k : Option Nat) : Option (Nat × Int) :=
  k.bind fun c => addrs[c]?.map fun a => (n + c, a)

theorem kidRef_lt {ss : List CellSpec} {addrs : List Int} (ha : AddrsOk ss addrs) {sz : Nat} {k : Option Nat}
    (h : KidRef ss sz k) : ∀ c, k = some c → c < addrs.length := by
  rintro c rfl
  obtain ⟨_, _, _, _, hc⟩ := h
  rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1

theorem cellChild_cellPtrs (n : Nat) (addrs : List Int) (k : Option Nat)
    (h : ∀ c, k = some c → c < addrs.length) :
    cellChild (cellPtrs n addrs) k = childPtr (kidOf n addrs k) := by
  match k with
  | none => rfl
  | some c =>
    have hc := h c rfl
    simp only [cellChild, Option.map_some]
    rw [cellPtrs_getD n addrs c _ (List.getElem?_eq_getElem hc)]
    simp [kidOf, List.getElem?_eq_getElem hc, childPtr]

theorem getD_map_none {α β : Type} (f : Option α → Option β) (hf : f none = none) (cs : List (Option α)) (i : Nat) :
    (cs.map f).getD i none = f (cs.getD i none) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[i]? <;> simp [hf]

theorem getD_mem_or_none {α : Type} (cs : List (Option α)) (i : Nat) :
    cs.getD i none = none ∨ cs.getD i none ∈ cs := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : cs[i]? with
  | none => simp
  | some x => exact Or.inr (by simpa using List.mem_of_getElem? h)

theorem nodeSlot_cellPtrs (n : Nat) (addrs : List Int) (xs : List Int) (cs : List (Option Nat))
    (h : ∀ k ∈ cs, ∀ c, k = some c → c < addrs.length) (s : Sum Nat Nat) :
    nodeSlot (cellPtrs n addrs) xs cs s = slotVal xs (cs.map (kidOf n addrs)) s := by
  cases s with
  | inl i => rfl
  | inr i =>
    simp only [nodeSlot, slotVal]
    rw [cellChild_cellPtrs n addrs _ ?_, getD_map_none _ rfl]
    rcases getD_mem_or_none cs i with h0 | h0
    · rw [h0]; simp
    · exact h _ h0

theorem nodeVals_slotsFrom_fits :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))) (X : List Int)
      (C : List (Option (Nat × Int))), NodeFits spec xs cs →
      nodeVals spec xs cs = (slotsFrom spec X.length C.length).map (slotVal (X ++ xs) (C ++ cs))
  | [], [], [], _, _, _ => rfl
  | (o, some it) :: fs, x :: xs, cs, X, C, ⟨_, _, hr⟩ => by
    have := nodeVals_slotsFrom_fits fs xs cs (X ++ [x]) C hr
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
    simp only [nodeVals, slotsFrom, List.map_cons, slotVal, this, List.cons.injEq, and_true]
    simp
  | (o, none) :: fs, xs, c :: cs, X, C, hr => by
    have := nodeVals_slotsFrom_fits fs xs cs X (C ++ [c]) hr
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
    simp only [nodeVals, slotsFrom, List.map_cons, slotVal, this, List.cons.injEq, and_true]
    simp

theorem nodeFits_map {β γ : Type} (f : β → γ) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List β), NodeFits spec xs cs → NodeFits spec xs (cs.map f)
  | [], [], [], _ => trivial
  | (_, some _) :: fs, _ :: xs, cs, ⟨h1, h2, hr⟩ => ⟨h1, h2, nodeFits_map f fs xs cs hr⟩
  | (_, none) :: fs, xs, _ :: cs, hr => nodeFits_map f fs xs cs hr

/-- **A placed node's contents** at the cells' pointers: `nodeVals` of its children's allocations. -/
theorem node_val_cellPtrs (n : Nat) (addrs : List Int) (kind : AllocationKind) (spec : NodeSpec) (sz : Nat) (xs : List Int)
    (cs : List (Option Nat)) (hf : NodeFits spec xs cs) (h : ∀ k ∈ cs, ∀ c, k = some c → c < addrs.length) :
    (CellSpec.node kind spec sz xs cs).val (cellPtrs n addrs) = .Tuple (nodeVals spec xs (cs.map (kidOf n addrs))) := by
  simp only [CellSpec.val, List.map_congr_left (fun s _ => nodeSlot_cellPtrs n addrs xs cs h s)]
  rw [nodeVals_slotsFrom_fits spec xs _ [] [] (nodeFits_map _ spec xs cs hf)]
  rfl

theorem isAligned8 {a : Int} : Align.isAligned 8 a = true ↔ a % 8 = 0 := by
  simp [Align.isAligned]

theorem addrFit_lt {s al : Nat} {a : Int} (h : AddrFit s al a) : 0 < a ∧ a + s < 18446744073709551616 := by
  obtain ⟨h0, -, hb⟩ := h
  rw [Int.inBounds_eq_fast] at hb
  simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64, Size.bits, Nat.reduceMul, Int.reducePow,
    Bool.and_eq_true, decide_eq_true_eq] at hb
  omega

theorem kidOf_crange {ss : List CellSpec} {addrs : List Int} (n : Nat) (ha : AddrsOk ss addrs) {sz : Nat}
    {k : Option Nat} (h : KidRef ss sz k) : CRange (kidOf n addrs k) := by
  match k, h with
  | none, _ => trivial
  | some c, ⟨_, spec, xs, cs, hc⟩ =>
    have hl : c < addrs.length := by rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1
    have hfit := ha.2 c _ addrs[c] hc (List.getElem?_eq_getElem hl)
    have := addrFit_lt hfit
    simp only [kidOf, Option.bind_some, List.getElem?_eq_getElem hl, Option.map_some, CRange]
    omega

theorem kidOf_childOk {M : Machine BasicMemory} {n : Nat} {ss : List CellSpec} {addrs : List Int}
    (ha : AddrsOk ss addrs) (hin : CellsIn M n ss addrs) {sz : Nat} (hsz8 : sz % 8 = 0) {k : Option Nat}
    (h : KidRef ss sz k) : ChildOk M sz (kidOf n addrs k) := by
  match k, h with
  | none, _ => trivial
  | some c, ⟨_, spec, xs, cs, hc⟩ =>
    have hl : c < addrs.length := by rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1
    have hga := List.getElem?_eq_getElem hl
    have hfit := ha.2 c _ addrs[c] hc hga
    obtain ⟨al, hal, hlive, haddr, hsize⟩ := hin c _ addrs[c] hc hga
    simp only [CellSpec.cell, cellSize_nodeTy spec hsz8, cellAlign_nodeTy spec hsz8] at hfit hsize
    have h2 := addrFit_lt hfit
    have h3 := isAligned8.mp hfit.2.1
    simp only [kidOf, Option.bind_some, hga, Option.map_some]
    exact ⟨al, hal, hlive, haddr, hsize, ⟨h3, h2.1, by omega⟩⟩

/-! ## Encoding and well-formedness of the cells' contents -/

theorem encode_child {p : PtrType} (hp : p.meta_kind = .None) (c : Option (Nat × Int)) (hc : CRange c) :
    (optPtrTy p).encode (optBoxVal (childPtr c)) = .ok (optPtrBytes c) := by
  match c, hc with
  | none, _ => exact optPtr_encode_none p
  | some (k, a), ⟨h0, h1⟩ => exact optPtr_encode_some hp h0 h1

theorem check_child (M : Machine BasicMemory) {p : PtrType} {sz : Nat} (hp : SafePtr p sz 8) (c : Option (Nat × Int))
    (hc : ChildOk M sz c) (hsz : sz < 9223372036854775808) :
    M.check_value (optBoxVal (childPtr c)) (optPtrTy p) = .ok () := by
  match c, hc with
  | none, _ => exact check_optPtr_none M p
  | some (k, a), ⟨al, hk, hlive, haddr, hle, ha⟩ =>
    simp only [BoxAddr] at ha
    exact check_optPtr_some M hp k a al hk hlive haddr hle (by simp [Align.isAligned]; omega) (by omega)
      (by omega) hsz

/-- A node's fields: sized, each encodes to its size. -/
theorem nodeVals_enc (sz : Nat) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))), NodeFits spec xs cs →
    (∀ c ∈ cs, CRange c) →
    (nodeVals spec xs cs).length = spec.length ∧
    ∀ p ∈ (spec.map fun f => (f.1, nodeFieldTy sz f.2)).zip (nodeVals spec xs cs),
      (p.1.2.layout T).size? = some p.1.2.sizeN ∧ ∃ e, p.1.2.encode p.2 = .ok e ∧ e.length = p.1.2.sizeN
  | [], [], [], _, _ => ⟨rfl, by simp⟩
  | (o, some it) :: fs, x :: xs, cs, ⟨_, hr, hf⟩, hc => by
    obtain ⟨hl, hall⟩ := nodeVals_enc sz fs xs cs hf hc
    refine ⟨by simp [nodeVals, hl], ?_⟩
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨-, bs, he, hbl⟩ := valueOk_int default it x hr
    exact ⟨⟨rfl, bs, he, by rw [hbl, cellSize_int]; rfl⟩, hall⟩
  | (o, none) :: fs, xs, c :: cs, hf, hc => by
    obtain ⟨hl, hall⟩ := nodeVals_enc sz fs xs cs hf (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))
    refine ⟨by simp [nodeVals, hl], ?_⟩
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨rfl, _, encode_child (p := boxPtrTy sz 8) rfl c (hc c List.mem_cons_self), ?_⟩, hall⟩
    match c with
    | none => rfl
    | some (k, a) => rfl

/-- A node's fields are well-formed where its children are. -/
theorem nodeVals_check (M : Machine BasicMemory) (sz : Nat) (hsz : sz < 9223372036854775808) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))), NodeFits spec xs cs →
    (∀ c ∈ cs, ChildOk M sz c) →
    ∀ p ∈ (spec.map fun f => (f.1, nodeFieldTy sz f.2)).zip (nodeVals spec xs cs),
      M.check_value p.2 p.1.2 = .ok ()
  | [], [], [], _, _ => by simp
  | (o, some it) :: fs, x :: xs, cs, ⟨_, hr, hf⟩, hc => by
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(valueOk_int M it x hr).1, nodeVals_check M sz hsz fs xs cs hf hc⟩
  | (o, none) :: fs, xs, c :: cs, hf, hc => by
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨check_child M (safePtr_box sz 8) c (hc c List.mem_cons_self) hsz,
      nodeVals_check M sz hsz fs xs cs hf (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))⟩

/-- **Encoding a tuple field by field**: when every field encodes to its size within the head and
the fields are disjoint, the tuple encodes, each field's bytes at its offset. -/
theorem encode_tuple_ok (fields : List (Offset × Ty)) (head : TupleHeadLayout) (values : List (Val BasicMemory))
    (hlen : values.length = fields.length)
    (hf : ∀ p ∈ fields.zip values, p.1.1 + p.1.2.sizeN ≤ head.head_size_and_align.1 ∧
      ∃ e, p.1.2.encode p.2 = .ok e ∧ e.length = p.1.2.sizeN)
    (hd : fields.Pairwise Disj) :
    ∃ bs, (Ty.Tuple fields head none).encode (.Tuple values) = .ok bs ∧ bs.length = head.head_size_and_align.1 ∧
      ∀ p ∈ fields.zip values, ∃ e, p.1.2.encode p.2 = .ok e ∧ subsliceWithLength bs p.1.1 p.1.2.sizeN = e := by
  obtain ⟨out, ho⟩ := tuple_fold_ok (fields.zip values) (List.replicate head.head_size_and_align.1 .Uninit)
    (fun z hz => let ⟨e, he, _⟩ := (hf z hz).2; ⟨e, he⟩)
  obtain ⟨hbl, hall⟩ := tuple_fold _ (fields.zip values) [] _ out
    (fun z hz => ⟨(hf z hz).1, fun e he => by
      obtain ⟨e', he', hl⟩ := (hf z hz).2; rw [he] at he'; cases he'; exact hl⟩)
    (by rw [List.nil_append, List.map_fst_zip (by omega)]; exact hd) (by simp) (by simp) ho
  refine ⟨out, ?_, hbl, by simpa using hall⟩
  simp only [Ty.encode, Option.isSome_none, Bool.false_eq_true, ite_false, hlen, bne_self_eq_false]
  rw [foldlM_attach_zip _ _ _ _ (fun bytes (z : (Offset × Ty) × Val BasicMemory) => do
    pure (writeSubsliceAtIndex bytes z.1.1 (← z.1.2.encode z.2))) (fun _ _ _ => rfl)]
  exact ho

theorem cellSize_optPtrTy (p : PtrType) : cellSize (optPtrTy p) = 8 := by
  simp [cellSize, sizeAlign_optPtrTy]

theorem nodeFields_fit {spec : NodeSpec} {sz : Nat} (hl : NodeLayoutOk spec sz) (values : List (Val BasicMemory)) :
    ∀ p ∈ (spec.map fun f => (f.1, nodeFieldTy sz f.2)).zip values, p.1.1 + p.1.2.sizeN ≤ sz := by
  intro p hp
  obtain ⟨f, hf, he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  rw [← he]; exact hl.2.2.2 f hf

/-- **A cell's contents encode to its size** (the cells at addresses that fit them). -/
theorem CellSpec.encodeOk (n : Nat) {ss : List CellSpec} {addrs : List Int} (ha : AddrsOk ss addrs)
    (s : CellSpec) (h : s.Ok) (hk : s.KidsIn ss) :
    ∃ bs, s.cell.1.encode (P := BasicProvenance) (s.val (cellPtrs n addrs)) = .ok bs ∧ bs.length = cellSize s.cell.1 := by
  cases s with
  | ints it xs => exact (valueOk_intArray default it xs h.1).2
  | int it x => exact (valueOk_int default it x h.1).2
  | bool b => exact (valueOk_bool default b).2
  | node kind spec sz xs cs =>
    obtain ⟨hlay, hfits⟩ := h
    have hlt : ∀ k ∈ cs, ∀ c, k = some c → c < addrs.length := fun k hk' => kidRef_lt ha (hk k hk')
    have hcr : ∀ c ∈ cs.map (kidOf n addrs), CRange c := by
      intro c hc
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hc
      exact kidOf_crange n ha (hk k hk')
    obtain ⟨hlen, hall⟩ := nodeVals_enc sz spec xs _ (nodeFits_map _ spec xs cs hfits) hcr
    simp only [CellSpec.cell]
    rw [node_val_cellPtrs n addrs _ spec sz xs cs hfits hlt]
    obtain ⟨bs, he, hbl, -⟩ := encode_tuple_ok _ (headL sz 8) _ (by simp [hlen])
      (fun p hp => ⟨by rw [headL_sz8 hlay.1]; exact nodeFields_fit hlay _ p hp, (hall p hp).2⟩) hlay.2.2.1
    exact ⟨bs, he, by rw [hbl, headL_sz8 hlay.1, cellSize_nodeTy spec hlay.1]⟩
  | box sz r =>
    simp only [CellSpec.cell, CellSpec.val]
    rw [cellChild_cellPtrs n addrs r (kidRef_lt ha hk), encode_child (p := boxPtrTy sz 8) rfl _ (kidOf_crange n ha hk),
      cellSize_optPtrTy]
    exact ⟨_, rfl, optPtrBytes_length _⟩
  | any kind ty f => exact (hk n addrs ha).1

/-- **A cell's contents are well-formed** in a machine holding the cells. -/
theorem CellSpec.checkOk (M : Machine BasicMemory) (n : Nat) {ss : List CellSpec} {addrs : List Int}
    (ha : AddrsOk ss addrs) (hin : CellsIn M n ss addrs) (s : CellSpec) (h : s.Ok) (hk : s.KidsIn ss) :
    M.check_value (s.val (cellPtrs n addrs)) s.cell.1 = .ok () := by
  cases s with
  | ints it xs => exact (valueOk_intArray M it xs h.1).1
  | int it x => exact (valueOk_int M it x h.1).1
  | bool b => exact (valueOk_bool M b).1
  | node kind spec sz xs cs =>
    obtain ⟨hlay, hfits⟩ := h
    have hlt : ∀ k ∈ cs, ∀ c, k = some c → c < addrs.length := fun k hk' => kidRef_lt ha (hk k hk')
    have hcr : ∀ c ∈ cs.map (kidOf n addrs), CRange c := by
      intro c hc
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hc
      exact kidOf_crange n ha (hk k hk')
    obtain ⟨hlen, -⟩ := nodeVals_enc sz spec xs _ (nodeFits_map _ spec xs cs hfits) hcr
    simp only [CellSpec.cell]
    rw [node_val_cellPtrs n addrs _ spec sz xs cs hfits hlt]
    exact check_tuple_of M _ _ _ (by simp [hlen])
      (nodeVals_check M sz hlay.2.1 spec xs _ (nodeFits_map _ spec xs cs hfits) (fun c hc => by
        obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hc
        exact kidOf_childOk ha hin hlay.1 (hk k hk')))
  | box sz r =>
    simp only [CellSpec.cell, CellSpec.val]
    rw [cellChild_cellPtrs n addrs r (kidRef_lt ha hk)]
    exact check_child M (safePtr_box sz 8) _ (kidOf_childOk ha hin h.1 hk) h.2
  | any kind ty f => exact (hk n addrs ha).2 M hin

/-- The image's cells for the cells `ss`. -/
def sliceCells (ss : List CellSpec) : List (Ty × AllocationKind) := ss.map CellSpec.cell

/-- The cells' contents, the cells being at `ps`. -/
def sliceContents (ss : List CellSpec) (ps : List (ThinPointer BasicProvenance)) : List (Val BasicMemory) :=
  ss.map (CellSpec.val ps)

/-- An argument of type `ty` that an image of cells `ss` (at the pointers `ps`) can pass: an
integer or `bool`, a reference to the whole slice in cell `c`, a reference to cell `c`, an
`Option<Box<N>>` or `Option<&N>` (by value) whose node is a cell (or null), or any value placeable
among the cells (`ValOk`). -/
def SliceArg (ss : List CellSpec) (ps : List (ThinPointer BasicProvenance)) (ty : Ty)
    (v : Val BasicMemory) : Prop :=
  ScalarArg ty v ∨
  (∃ (c : Nat) (it : IntType) (xs : List Int) (mu : Mutability) (pt : PointeeInfo),
    ss[c]? = some (.ints it xs) ∧ ty = .Ptr (.Ref mu pt) ∧ pt.layout = .Slice it.size (it.align T) ∧
    pt.inhabited = true ∧ v = .Ptr ⟨ps.getD c default, some (.ElementCount xs.length)⟩) ∨
  (∃ (c : Nat) (s : CellSpec) (mu : Mutability) (pt : PointeeInfo),
    ss[c]? = some s ∧ ty = .Ptr (.Ref mu pt) ∧ pt.layout = .Sized (cellSize s.cell.1) (cellAlign s.cell.1) ∧
    pt.inhabited = true ∧ v = .Ptr ⟨ps.getD c default, none⟩) ∨
  (∃ (p : PtrType) (sz : Nat) (root : Option Nat), ty = optPtrTy p ∧ SafePtr p sz 8 ∧ sz % 8 = 0 ∧ sz < 9223372036854775808 ∧
    KidRef ss sz root ∧ v = optBoxVal (cellChild ps root)) ∨
  (∃ f, ValOk ss ty f ∧ v = f ps)

theorem cellAllocs_getElem? : ∀ (cells : List (Ty × AllocationKind)) (addrs : List Int) (c : Nat) (ty : Ty)
    (kind : AllocationKind) (a : Int), cells[c]? = some (ty, kind) → addrs[c]? = some a →
    (cellAllocs cells addrs)[c]? = some ⟨Array.replicate (cellSize ty) .Uninit, a, cellAlign ty, kind, true, ()⟩
  | (ty', kind') :: cs, a' :: addrs, 0, ty, kind, a, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1; subst h2; rfl
  | _ :: cs, _ :: addrs, c + 1, ty, kind, a, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simp only [cellAllocs, List.getElem?_cons_succ]
    exact cellAllocs_getElem? cs addrs c ty kind a h1 h2
  | [], _, _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, _, _, h2 => by simp at h2

theorem soloMachine_arr (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (L : List Allocation) (acc : List Access) (st : List (StackFrame BasicMemory)) (out : String) (ch i : Nat) :
    (soloMachine prog gp fp vp L acc st out ch).mem.memory.allocations.arr[i]? = L[i]? := by
  simp [soloMachine, AllocList.ofArray]

theorem addrsOk_of (ss : List CellSpec) (addrs : List Int)
    (hC : CellsFit (sliceCells ss) addrs) :
    AddrsOk ss addrs := by
  obtain ⟨hF, hA⟩ := hC
  rw [sliceCells, List.forall₂_map_left_iff] at hF
  have hl := hF.length_eq
  refine ⟨hl.symm, ?_, fun c d s t a b hcd hs ht ha hb => ?_⟩
  rotate_left
  · obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.mp ht
    obtain ⟨hc', rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hd', rfl⟩ := List.getElem?_eq_some_iff.mp hb
    simpa [sliceCells] using List.pairwise_iff_getElem.mp hA c d (by simp [sliceCells]; omega)
      (by simp [sliceCells]; omega) hcd
  clear hA hl
  intro c s a hs ha
  induction hF generalizing c with
  | nil => simp at hs
  | cons h _ ih =>
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ha
      subst hs ha; exact h
    | succ c => exact ih c (by simpa using hs) (by simpa using ha)

/-- `ImageOk` of an image of cells `ss` (slices of integers, integers and `bool`s behind
references, nodes of `Option<Box<N>>` trees, `Option<Box<N>>`s behind references) and arguments
that are integers, `bool`s, references to those cells or trees by value: every cell placeable
(`CellSpec.Ok`), its pointers to nodes of the right size (`KidsIn`). -/
theorem ImageOk.slices {prog : Program} {rty : Ty} {lts : List (LocalName × Ty)}
    (ss : List CellSpec) (img : Image BasicMemory) (hcells : img.cells = sliceCells ss)
    (hcont : ∀ ps, img.contents ps = sliceContents ss ps)
    (hss : ∀ s ∈ ss, s.Ok) (hkids : ∀ s ∈ ss, s.KidsIn ss)
    (hargs : ∀ ps, List.Forall₂ (fun q v => SliceArg ss ps q.2 v) lts (img.args ps)) :
    ImageOk prog rty lts img where
  sized := by
    intro c hc
    rw [hcells] at hc
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    exact s.sized (hss s hs)
  args := fun ps => (hargs ps).length_eq.symm
  contents := by
    intro fs gp fp vp allocs acc p c hat addrs hl hF
    rw [hcells] at hF hl ⊢
    rw [hcont]
    have ha := addrsOk_of ss addrs hF
    have hin : CellsIn (soloMachine prog gp fp vp (allocs ++ cellAllocs (sliceCells ss) addrs) acc
        [startFrame fs p] "" (c + (sliceCells ss).length)) allocs.length ss addrs := by
      intro cc s a hs ha'
      refine ⟨_, by rw [soloMachine_arr, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        cellAllocs_getElem? _ _ cc s.cell.1 s.cell.2 a (by simp [sliceCells, hs]) ha'], rfl, rfl, ?_⟩
      simp [Allocation.size]
    simp only [ValuesOk, sliceCells, sliceContents, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro s hs
    exact ⟨s.checkOk _ _ ha hin (hss s hs) (hkids s hs), s.encodeOk _ ha (hss s hs) (hkids s hs)⟩
  stores := by
    intro fs gp fp vp allocs acc p c hat addrs ra addrs' hl hF hra hF'
    simp only [ValuesOk, List.forall₂_map_left_iff]
    refine (hargs _).imp ?_
    intro q v h
    have ha : AddrsOk ss addrs := addrsOk_of ss addrs (hcells ▸ hF)
    -- cell `cc` (spec `s`) in the machine `begin` stores the arguments in
    have hcell : ∀ cc s, ss[cc]? = some s → ∃ ha : cc < addrs.length,
        AddrFit (cellSize s.cell.1) (cellAlign s.cell.1) addrs[cc] ∧
        (soloMachine prog gp fp vp
          (allocs ++ (placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))).map
            filledAlloc ++ cellAllocs [(rty, .Stack)] [ra] ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog (placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))))
          [startFrame fs p] "" (c + img.cells.length + 1 + (lts.length + 1))).mem.memory.allocations.arr[allocs.length + cc]? =
          some (filledAlloc ⟨s.cell.1, s.cell.2, allocs.length + cc, addrs[cc], s.val (cellPtrs allocs.length addrs),
            encBytes s.cell.1 (s.val (cellPtrs allocs.length addrs))⟩) ∧
        (cellPtrs allocs.length addrs).getD cc default = ⟨addrs[cc], some (⟨allocs.length + cc⟩, ())⟩ := by
      intro cc s hcc
      have hcl : cc < ss.length := (List.getElem?_eq_some_iff.mp hcc).1
      have hlen : addrs.length = ss.length := by rw [hl, hcells]; simp [sliceCells]
      have ha : addrs[cc]? = some addrs[cc] := List.getElem?_eq_getElem (by omega)
      have hsc : ∀ h : cc < ss.length, ss[cc] = s := fun h => by
        rw [List.getElem?_eq_getElem h] at hcc; exact Option.some.inj hcc
      refine ⟨by omega, ?_, ?_, cellPtrs_getD _ _ _ _ ha⟩
      · rw [hcells] at hF
        have := hF.fit.get (i := cc) (by simp [sliceCells]; omega) (by omega)
        simpa only [List.get_eq_getElem, sliceCells, List.getElem_map, hsc] using this
      · have hP := placedCells_getElem? allocs.length img.cells addrs
          (img.contents (cellPtrs allocs.length addrs)) cc s.cell.1 s.cell.2 addrs[cc]
          (s.val (cellPtrs allocs.length addrs))
          (by rw [hcells]; simp [sliceCells, hcc]) ha
          (by rw [hcont]; simp [sliceContents, hcc])
        simp only [soloMachine, AllocList.ofArray, List.getElem?_toArray, List.append_assoc]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hP).1),
          List.getElem?_map, hP]
        rfl
    have hin : CellsIn (soloMachine prog gp fp vp
          (allocs ++ (placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))).map
            filledAlloc ++ cellAllocs [(rty, .Stack)] [ra] ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog (placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))))
          [startFrame fs p] "" (c + img.cells.length + 1 + (lts.length + 1))) allocs.length ss addrs := by
      intro cc s a hs ha'
      obtain ⟨hca, -, hk, -⟩ := hcell cc s hs
      have hae : addrs[cc] = a := by rw [List.getElem?_eq_getElem hca] at ha'; exact Option.some.inj ha'
      obtain ⟨bs, he, hbl⟩ := s.encodeOk allocs.length ha (hss s (List.mem_of_getElem? hs))
        (hkids s (List.mem_of_getElem? hs))
      refine ⟨_, hk, rfl, hae, ?_⟩
      simp [filledAlloc, Allocation.size, encBytes, he, hbl]
    rcases h with (⟨it, i, hty, rfl, hr⟩ | ⟨hty, b, rfl⟩) | ⟨cc, it, xs, mu, pt, hcc, hty, hlay, hinh, rfl⟩ |
      ⟨cc, s, mu, pt, hcc, hty, hlay, hinh, rfl⟩ | ⟨p, sz, root, hty, hp, hsz8, hsz, hkr, rfl⟩ | ⟨f, hf, rfl⟩
    · simp only [hty]; exact valueOk_int _ it i hr
    · simp only [hty]; exact valueOk_bool _ b
    · simp only [hty]
      obtain ⟨hrep, hpos, hvs⟩ := hss _ (List.mem_of_getElem? hcc)
      obtain ⟨hca, hfit, hk, hpd⟩ := hcell cc _ hcc
      rw [hpd]
      simp only [CellSpec.cell] at hfit hk
      rw [cellSize_intArray, cellAlign_intArray] at hfit
      obtain ⟨-, bs, he, hbl⟩ := valueOk_intArray default it xs hrep
      rw [cellSize_intArray] at hbl
      have hdata : encBytes (.Array (.Int it) xs.length) ((CellSpec.ints it xs).val (cellPtrs allocs.length addrs)) = bs := by
        simp only [encBytes, CellSpec.val, he]
      have hle := Nat.le_mul_of_pos_left xs.length hpos
      have hvs' := hvs
      simp only [Target.valid_size, Int.inBounds_eq_fast, Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64,
        Size.bits] at hvs'
      have hn : (IntType.usize_ty T).can_represent xs.length = true := by
        simp only [IntType.can_represent, IntType.usize_ty, Int.inBounds_eq_fast, Int.inBoundsFast,
          Size.pow2Bits_eq, T, x86_64, Size.bits] at hvs' ⊢
        simp only [Nat.reduceMul, Int.reducePow, Int.reduceDiv, Nat.succ_ne_zero, ite_false,
          Bool.and_eq_true, decide_eq_true_eq] at hvs' ⊢
        omega
      exact valueOk_slicePtr _ mu pt it.size (it.align T) hlay hinh _ _ hk rfl xs.length
        (by simp [filledAlloc, hdata, hbl]) (by simpa [filledAlloc] using hfit)
        (by simpa [Target.valid_size] using hvs) hn
    · simp only [hty]
      have hok := hss _ (List.mem_of_getElem? hcc)
      obtain ⟨hca, hfit, hk, hpd⟩ := hcell cc _ hcc
      rw [hpd]
      obtain ⟨bs, he, hbl⟩ := s.encodeOk allocs.length ha hok (hkids s (List.mem_of_getElem? hcc))
      obtain ⟨sz, al, hsa, hvs⟩ := s.sized hok
      have hcs : cellSize s.cell.1 = sz := by simp [cellSize, hsa]
      have hdata : encBytes s.cell.1 (s.val (cellPtrs allocs.length addrs)) = bs := by simp only [encBytes, he]
      exact valueOk_thinPtr _ mu pt _ _ hlay hinh _ _ hk rfl (by simp [filledAlloc, hdata, hbl])
        (by simpa [filledAlloc] using hfit) (by rw [hcs]; simpa [Target.valid_size] using hvs)
    · simp only [hty]
      rw [cellChild_cellPtrs _ addrs root (kidRef_lt ha hkr)]
      refine ⟨check_child _ hp _ (kidOf_childOk ha hin hsz8 hkr) hsz, _, encode_child hp.meta_kind _ (kidOf_crange _ ha hkr),
        by rw [cellSize_optPtrTy]; exact optPtrBytes_length _⟩
    · exact ⟨(hf _ addrs ha).2 _ hin, (hf _ addrs ha).1⟩

/-- Bytes encoding a node's fields (each at its offset) are its `NodeBytes`. -/
theorem nodeBytes_of_enc (d : List (AbstractByte BasicProvenance)) (sz : Nat) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))), NodeFits spec xs cs →
    (∀ f ∈ spec, f.1 + (nodeFieldTy sz f.2).sizeN ≤ d.length) →
    (∀ p ∈ (spec.map fun f => (f.1, nodeFieldTy sz f.2)).zip (nodeVals spec xs cs),
      ∃ e, p.1.2.encode p.2 = .ok e ∧ subsliceWithLength d p.1.1 p.1.2.sizeN = e) →
    (∀ c ∈ cs, CRange c) → NodeBytes d spec xs cs
  | [], [], [], _, _, _, _ => trivial
  | (o, some it) :: fs, x :: xs, cs, ⟨hpos, _, hf⟩, hl, he, hc => by
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at he
    obtain ⟨⟨e, he1, he2⟩, hr⟩ := he
    refine ⟨by simpa [nodeFieldTy, sizeN_int] using hl _ List.mem_cons_self, hpos, ?_,
      nodeBytes_of_enc d sz fs xs cs hf (fun f h => hl f (List.mem_cons_of_mem _ h)) hr hc⟩
    simp only [nodeFieldTy, Ty.encode, sizeN_int, subsliceWithLength] at he1 he2
    rw [he1, he2]
  | (o, none) :: fs, xs, c :: cs, hf, hl, he, hc => by
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at he
    obtain ⟨⟨e, he1, he2⟩, hr⟩ := he
    refine ⟨by simpa [nodeFieldTy, sizeN_optPtrTy] using hl _ List.mem_cons_self, ?_,
      nodeBytes_of_enc d sz fs xs cs hf (fun f h => hl f (List.mem_cons_of_mem _ h)) hr
        (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))⟩
    simp only [nodeFieldTy, sizeN_optPtrTy, subsliceWithLength] at he1 he2
    rw [encode_child (p := boxPtrTy sz 8) rfl c (hc c List.mem_cons_self)] at he1
    cases he1; exact he2

/-- A node's bytes: its payload integers at the payload offsets, its children at the child
offsets (the converse of `nodeBytes_of`). -/
theorem nodeBytes_split (d : List (AbstractByte BasicProvenance)) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))), NodeBytes d spec xs cs →
      IntsAtOffs d (intFields spec) xs ∧ ChildrenAt d (childOffs spec) cs
  | [], [], [], _ => ⟨trivial, trivial⟩
  | (o, some it) :: fs, x :: xs, cs, ⟨h1, h2, h3, hr⟩ => by
    obtain ⟨hi, hc⟩ := nodeBytes_split d fs xs cs hr
    exact ⟨⟨h1, h2, h3, hi⟩, by simpa [childOffs] using hc⟩
  | (o, none) :: fs, xs, c :: cs, ⟨h1, h2, hr⟩ => by
    obtain ⟨hi, hc⟩ := nodeBytes_split d fs xs cs hr
    exact ⟨by simpa [intFields] using hi, by simp only [childOffs, List.filterMap_cons, Option.isNone_none, ite_true]; exact ⟨h1, h2, hc⟩⟩
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [NodeBytes] at h
  | (_, some _) :: _, [], _, h => by simp [NodeBytes] at h
  | (_, none) :: _, _, [], h => by simp [NodeBytes] at h

/-- **A placed node's bytes** (`nodeBytes_val`): the encoding of a node cell's contents holds its
payload integers and its children's pointers (`Rep.otree`'s node). -/
theorem nodeBytes_val (n : Nat) {ss : List CellSpec} {addrs : List Int} (ha : AddrsOk ss addrs)
    {kind : AllocationKind} (spec : NodeSpec) (sz : Nat) (xs : List Int) (cs : List (Option Nat))
    (h : (CellSpec.node kind spec sz xs cs).Ok) (hk : (CellSpec.node kind spec sz xs cs).KidsIn ss) :
    (encBytes (nodeTy spec sz) ((CellSpec.node kind spec sz xs cs).val (cellPtrs n addrs))).length = sz ∧
    IntsAtOffs (encBytes (nodeTy spec sz) ((CellSpec.node kind spec sz xs cs).val (cellPtrs n addrs)))
      (intFields spec) xs ∧
    ChildrenAt (encBytes (nodeTy spec sz) ((CellSpec.node kind spec sz xs cs).val (cellPtrs n addrs)))
      (childOffs spec) (cs.map (kidOf n addrs)) := by
  obtain ⟨hlay, hfits⟩ := h
  have hlt : ∀ k ∈ cs, ∀ c, k = some c → c < addrs.length := fun k hk' => kidRef_lt ha (hk k hk')
  have hcr : ∀ c ∈ cs.map (kidOf n addrs), CRange c := by
    intro c hc
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hc
    exact kidOf_crange n ha (hk k hk')
  obtain ⟨hlen, hall⟩ := nodeVals_enc sz spec xs _ (nodeFits_map _ spec xs cs hfits) hcr
  rw [node_val_cellPtrs n addrs _ spec sz xs cs hfits hlt]
  obtain ⟨bs, he, hbl, hfs⟩ := encode_tuple_ok _ (headL sz 8) _ (by simp [hlen])
    (fun p hp => ⟨by rw [headL_sz8 hlay.1]; exact nodeFields_fit hlay _ p hp, (hall p hp).2⟩) hlay.2.2.1
  have hd : encBytes (nodeTy spec sz) (.Tuple (nodeVals spec xs (cs.map (kidOf n addrs)))) = bs := by
    simp only [encBytes, nodeTy, he]
  rw [hd, headL_sz8 hlay.1] at *
  refine ⟨hbl, nodeBytes_split bs spec xs _ (nodeBytes_of_enc bs sz spec xs _ (nodeFits_map _ spec xs cs hfits)
    (fun f hf => by rw [hbl]; exact hlay.2.2.2 f hf) hfs hcr)⟩

/-- **The cells on the entry machine**: allocation `pre.length + k` holds cell `k` of an image of
cells `ss`, filled with its contents. -/
theorem entryMachine_cells (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (out : String) (c : Nat) (fe : Function) (rty : Ty)
    (lts : List (LocalName × Ty)) (img : Image BasicMemory) (addrs : List Int) (raddr : Int)
    (laddrs : List Int) (nb : BbName) (ub : Option BbName) (ss : List CellSpec)
    (hcells : img.cells = sliceCells ss) (hcont : ∀ ps, img.contents ps = sliceContents ss ps)
    (k : Nat) (s : CellSpec) (a : Int) (hs : ss[k]? = some s) (ha : addrs[k]? = some a) :
    (entryMachine prog gp fp vp pre acc cf callers out c fe rty lts img addrs raddr laddrs nb ub
      ).mem.memory.allocations.arr.toList[pre.length + k]? =
      some ⟨(encBytes s.cell.1 (s.val (cellPtrs pre.length addrs))).toArray, a, cellAlign s.cell.1, s.cell.2,
        true, ()⟩ := by
  have hp := placedCells_getElem? pre.length img.cells addrs (img.contents (cellPtrs pre.length addrs)) k
    s.cell.1 s.cell.2 a (s.val (cellPtrs pre.length addrs)) (by simp [hcells, sliceCells, hs]) ha
    (by simp [hcont, sliceContents, hs])
  have hk : k < (placedCells pre.length img.cells addrs (img.contents (cellPtrs pre.length addrs))).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  simp only [entryMachine, Array.getElem?_toList, soloMachine_arr]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
    List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
    List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, hp]
  rfl

end Entry
end MiniRust
