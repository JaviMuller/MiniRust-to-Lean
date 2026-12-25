import MiniRustEntry.Values.OptPtr

/-!
# Entry summaries with `Option<Box<T>>` values

`EntryExitH.read_of_encode`: the result of an `EntryExitH` without `check_value` (which a safe pointer owes to the final machine).

Nodes of `Option<Box<N>>` trees: `decode_tuple_of`/`check_tuple_of` (a tuple field by field);
`NodeSpec` (a node struct's fields: integers and children), `nodeTy`, `read_node` (a node read from
its heap allocation); `slots` (where each field's value comes from); `otree_node`, the bridge from
`Rep.otree`'s node bytes to the node `read` gives. The pointers' encodings are in `OptPtr.lean`.
-/

namespace MiniRust
namespace Entry

/-- **`EntryExitH.read_of_roundtrip` without `check_value`**: the machine's shape, the cells, the
returned value `v` and its encoding `bs`; `read` gives the value `w` once `bs` decodes to it and `w` is
well-formed in the final machine (a safe pointer's well-formedness depends on that machine: the
postcondition's allocations give it). -/
theorem EntryExitH.read_of_encode {prog : Program} {rty : Ty}
    {post : List (ThinPointer BasicProvenance) → Val BasicMemory → List Allocation → Nat → List Allocation → Prop}
    {r : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance} {m : Machine BasicMemory}
    (h : EntryExitH prog rty post r m) (s : Nat) (hsa : sizeAlign rty = .ok (s, cellAlign rty)) (o : Oracle) :
    ∃ (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)) (pre cells junk : List Allocation)
      (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
      (vp : Map VTableName (ThinPointer BasicProvenance)) (acc : List Access)
      (cf : StackFrame BasicMemory) (nb : BbName) (out : String) (c : Nat) (raddr : Int),
      post r.1 v cells (pre.length + cells.length + 1) junk ∧ CellsAt m r.1 cells ∧ rty.encode v = .ok bs ∧
      (∀ w, bs.length = s → rty.decode bs = .ok (some w) → m.check_value w rty = .ok () → read m o r.2 rty = .ok w) ∧
      r.2 = ⟨raddr, some (⟨(pre ++ cells).length⟩, ())⟩ ∧
      m = entryReturned prog gp fp vp pre cells rty bs raddr junk acc cf [] nb out c := by
  obtain ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, addrs, hp, he, hfit, hr, hal,
    hps, rfl⟩ := h
  refine ⟨v, bs, pre, cells, junk, gp, fp, vp, acc, cf, nb, out, ch, raddr, hp,
    by rw [hps]; exact cellsAt_entryReturned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal, he, fun w hl hdec hcv => ?_, hr, rfl⟩
  rw [hr]
  exact read_of_decode _ o (pre ++ cells).length ⟨bs.toArray, raddr, cellAlign rty, .Stack, true, ()⟩ rty s
    (cellAlign rty) w bs hsa (by simp [entryReturned, soloMachine, AllocList.ofArray]) rfl hfit.2.1 rfl hl hdec hcv

/-- **Decoding a tuple field by field**: each field's bytes decode to its value. -/
theorem decode_tuple_of (fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (bs : List (AbstractByte BasicProvenance)) (values : List (Val BasicMemory))
    (hbl : bs.length = head.head_size_and_align.1) (hlen : values.length = fields.length)
    (hf : ∀ p ∈ fields.zip values, (p.1.2.layout T).size? = some p.1.2.sizeN ∧
      p.1.2.decode (subsliceWithLength bs p.1.1 p.1.2.sizeN) = .ok (some p.2)) :
    (Ty.Tuple fields head none).decode bs = .ok (some (.Tuple values)) := by
  simp only [Ty.decode, Option.isSome_none, Bool.false_eq_true, ite_false, hbl, bne_self_eq_false]
  rw [mapM_attach_eq fields _ (fun p : Offset × Ty => do
      let sz ← p.2.expectSize "WF ensures all sized tuple fields are sized"
      p.2.decode (subsliceWithLength bs p.1 sz)), mapM_zip_ok _ fields values hlen.symm ?_]
  · show (Except.ok (values.map some) >>= _ : Result _) = _
    simp only [bind, Except.bind, mapM_id_map_some]; rfl
  rotate_left
  · intro x; rfl
  · intro p hp
    have hsz : p.1.2.expectSize "WF ensures all sized tuple fields are sized" = .ok p.1.2.sizeN := by
      simp only [Ty.expectSize, (hf p hp).1, unwrapOr]; rfl
    simp only [hsz, bind, Except.bind, (hf p hp).2]

/-- **A tuple is well-formed when each field is.** -/
theorem check_tuple_of (M : Machine BasicMemory) (fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (values : List (Val BasicMemory)) (hlen : values.length = fields.length)
    (hf : ∀ p ∈ fields.zip values, M.check_value p.2 p.1.2 = .ok ()) :
    M.check_value (.Tuple values) (.Tuple fields head none) = .ok () := by
  simp only [Machine.check_value, Option.isSome_none, Bool.false_eq_true, ite_false]
  have hens : ensureElseUB (values.length == fields.length) "Value::Tuple: invalid number of fields" =
      (.ok () : Result Unit) := by simp [hlen, ensureElseUB]; rfl
  rw [hens]
  simp only [bind, Except.bind]
  rw [forIn_ok]
  · rfl
  · intro x hx
    obtain ⟨v, ⟨p, hpf⟩⟩ := x
    have hp : (p, v) ∈ fields.zip values := mem_zip_of_mem_zip_attach hx
    simp only [hf _ hp]; rfl

/-! ## Nodes of `Option<Box<N>>` trees -/

/-- A node struct's fields in the type table's order: an integer (`some it`, the payload) or a
child `Option<Box<N>>` (`none`), at its offset. -/
abbrev NodeSpec := List (Offset × Option IntType)

/-- The MiniRust type of a node field (`sz`: the node's size). -/
def nodeFieldTy (sz : Nat) : Option IntType → Ty
  | some it => .Int it
  | none => optBoxTy sz 8

/-- **A node struct's MiniRust type**: a tuple of `sz` bytes aligned to 8. -/
def nodeTy (spec : NodeSpec) (sz : Nat) : Ty :=
  .Tuple (spec.map fun f => (f.1, nodeFieldTy sz f.2)) (headL sz 8) none

/-- A child pointer (`Rep.otree`'s `Option (Nat × Int)`: allocation and address) as a pointer. -/
def childPtr : Option (Nat × Int) → Option (ThinPointer BasicProvenance)
  | none => none
  | some (k, a) => some ⟨a, some (⟨k⟩, ())⟩

/-- A node's field values: the payload integers `xs` and the children `cs`, merged in the
order of `spec`. -/
def nodeVals : NodeSpec → List Int → List (Option (Nat × Int)) → List (Val BasicMemory)
  | (_, some _) :: fs, x :: xs, cs => .Int x :: nodeVals fs xs cs
  | (_, none) :: fs, xs, c :: cs => optBoxVal (childPtr c) :: nodeVals fs xs cs
  | _, _, _ => []

/-- A child is well-formed in `M`: null, or a live allocation of at least `sz` bytes at its
address (aligned to 8, not null). -/
def ChildOk (M : Machine BasicMemory) (sz : Nat) : Option (Nat × Int) → Prop
  | none => True
  | some (k, a) => ∃ al, M.mem.memory.allocations.arr[k]? = some al ∧ al.live = true ∧ al.addr = a ∧
      sz ≤ al.size ∧ BoxAddr a 0

/-- **A node's bytes** `d`: integer `x` (fitting) at each payload offset, the child's pointer bytes
at each child offset, in the order of `spec`. -/
def NodeBytes (d : List (AbstractByte BasicProvenance)) :
    NodeSpec → List Int → List (Option (Nat × Int)) → Prop
  | [], [], [] => True
  | (o, some it) :: fs, x :: xs, cs => o + it.size ≤ d.length ∧ 0 < it.size ∧
      encodeInt it x = .ok ((d.drop o).take it.size) ∧ NodeBytes d fs xs cs
  | (o, none) :: fs, xs, c :: cs => o + 8 ≤ d.length ∧ (d.drop o).take 8 = optPtrBytes c ∧
      NodeBytes d fs xs cs
  | _, _, _ => False

theorem layout_size_optPtrTy (p : PtrType) : ((optPtrTy p).layout T).size? = some (optPtrTy p).sizeN := rfl
theorem sizeN_optPtrTy (p : PtrType) : (optPtrTy p).sizeN = 8 := rfl

theorem decode_child {p : PtrType} (hp : p.meta_kind = .None) (c : Option (Nat × Int))
    (h : ∀ k a, c = some (k, a) → 0 < a ∧ a < U64_MOD) :
    (optPtrTy p).decode (optPtrBytes c) = .ok (some (optBoxVal (childPtr c))) := by
  match c with
  | none => exact optPtr_decode_none p
  | some (k, a) =>
    obtain ⟨h0, h1⟩ := h k a rfl
    exact optPtr_decode_some hp h0 h1

/-- The fields of a node decode to `nodeVals`, and are well-formed. -/
theorem nodeBytes_fields (M : Machine BasicMemory) (sz : Nat) (d : List (AbstractByte BasicProvenance))
    (hsz : sz < TWO_POW_63) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))), NodeBytes d spec xs cs →
    (∀ c ∈ cs, ChildOk M sz c) →
    (nodeVals spec xs cs).length = spec.length ∧
    ∀ p ∈ (spec.map fun f => (f.1, nodeFieldTy sz f.2)).zip (nodeVals spec xs cs),
      (p.1.2.layout T).size? = some p.1.2.sizeN ∧
      p.1.2.decode (subsliceWithLength d p.1.1 p.1.2.sizeN) = .ok (some p.2) ∧
      M.check_value p.2 p.1.2 = .ok ()
  | [], [], [], _, _ => ⟨rfl, by simp⟩
  | (o, some it) :: fs, x :: xs, cs, ⟨_, hpos, he, hr⟩, hc => by
    obtain ⟨hl, hall⟩ := nodeBytes_fields M sz d hsz fs xs cs hr hc
    refine ⟨by simp [nodeVals, hl], ?_⟩
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨rfl, ?_, ?_⟩, hall⟩
    · have := (decodeInt_of_encode he hpos).1
      simpa [nodeFieldTy, Ty.decode, subsliceWithLength, sizeN_int] using this
    · have := (decodeInt_of_encode he hpos).2
      simp [nodeFieldTy, Machine.check_value, this, ensureElseUB]; rfl
  | (o, none) :: fs, xs, c :: cs, ⟨_, hb, hr⟩, hc => by
    obtain ⟨hl, hall⟩ := nodeBytes_fields M sz d hsz fs xs cs hr (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))
    refine ⟨by simp [nodeVals, hl], ?_⟩
    simp only [List.map_cons, nodeVals, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    have hck := hc c List.mem_cons_self
    refine ⟨⟨rfl, ?_, ?_⟩, hall⟩
    · simp only [nodeFieldTy, sizeN_optPtrTy, subsliceWithLength, hb]
      apply decode_child rfl
      rintro k a rfl
      obtain ⟨al, -, -, -, -, ha⟩ := hck
      simp only [BoxAddr] at ha; omega
    · match c, hck with
      | none, _ => exact check_optPtr_none M _
      | some (k, a), ⟨al, hk, hlive, haddr, hle, ha⟩ =>
        simp only [BoxAddr] at ha
        exact check_optPtr_some M (safePtr_box sz 8) k a al hk hlive haddr hle
          (by simp [Align.isAligned]; omega) (by omega) (by omega) hsz

theorem headL_sz8 {sz : Nat} (h : sz % 8 = 0) : (headL sz 8).head_size_and_align = (sz, 8) := by
  simp only [TupleHeadLayout.head_size_and_align, Size.alignTo]
  simp only [show (8 : Nat) ≠ 0 by decide, ite_false, Prod.mk.injEq, and_true]
  show (sz + 8 - 1) / 8 * 8 = sz
  have : (sz + 8 - 1) / 8 = sz / 8 := by omega
  rw [this]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

theorem sizeAlign_nodeTy (spec : NodeSpec) {sz : Nat} (h : sz % 8 = 0) :
    sizeAlign (nodeTy spec sz) = .ok (sz, 8) := by
  rw [nodeTy, sizeAlign_tuple, headL_sz8 h]

/-- **Reading a node from its heap allocation** (Next (e)): an allocation holding exactly the
node's bytes reads as the tuple of its payload integers and its children's `Option<Box<N>>`. -/
theorem read_node (M : Machine BasicMemory) (o : Oracle) (k : Nat) (alloc : Allocation)
    (spec : NodeSpec) (sz : Nat) (xs : List Int) (cs : List (Option (Nat × Int)))
    (d : List (AbstractByte BasicProvenance))
    (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (hal : alloc.addr % 8 = 0) (hdata : alloc.data = d.toArray) (hlen : d.length = sz)
    (hsz : sz < TWO_POW_63) (hsz8 : sz % 8 = 0)
    (hb : NodeBytes d spec xs cs) (hc : ∀ c ∈ cs, ChildOk M sz c) :
    read M o ⟨alloc.addr, some (⟨k⟩, ())⟩ (nodeTy spec sz) = .ok (.Tuple (nodeVals spec xs cs)) := by
  obtain ⟨hl, hall⟩ := nodeBytes_fields M sz d hsz spec xs cs hb hc
  apply read_of_decode M o k alloc _ sz 8 _ d (sizeAlign_nodeTy spec hsz8) hk hlive
    (by simp [Align.isAligned]; omega) hdata hlen
  · exact decode_tuple_of _ _ d _ (by rw [headL_sz8 hsz8, hlen]) (by simp [hl]) (fun p hp => ⟨(hall p hp).1, (hall p hp).2.1⟩)
  · exact check_tuple_of M _ _ _ (by simp [hl]) (fun p hp => (hall p hp).2.2)


/-! ## Slots: where each node field's value comes from -/

/-- Each field of `spec`: the index of its payload integer (`inl`) or of its child (`inr`),
counting from `i` and `c`. -/
def slotsFrom : NodeSpec → Nat → Nat → List (Sum Nat Nat)
  | [], _, _ => []
  | (_, some _) :: fs, i, c => .inl i :: slotsFrom fs (i + 1) c
  | (_, none) :: fs, i, c => .inr c :: slotsFrom fs i (c + 1)

/-- The slots of a node's fields. -/
def slots (spec : NodeSpec) : List (Sum Nat Nat) := slotsFrom spec 0 0

/-- The MiniRust value in a slot. -/
def slotVal (xs : List Int) (cs : List (Option (Nat × Int))) : Sum Nat Nat → Val BasicMemory
  | .inl i => .Int (xs.getD i 0)
  | .inr i => optBoxVal (childPtr (cs.getD i none))

theorem nodeVals_slotsFrom (d : List (AbstractByte BasicProvenance)) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))) (X : List Int)
      (C : List (Option (Nat × Int))), NodeBytes d spec xs cs →
      nodeVals spec xs cs = (slotsFrom spec X.length C.length).map (slotVal (X ++ xs) (C ++ cs))
  | [], [], [], _, _, _ => rfl
  | (o, some it) :: fs, x :: xs, cs, X, C, ⟨_, _, _, hr⟩ => by
    have := nodeVals_slotsFrom d fs xs cs (X ++ [x]) C hr
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
    simp only [nodeVals, slotsFrom, List.map_cons, slotVal, this, List.cons.injEq, and_true]
    simp
  | (o, none) :: fs, xs, c :: cs, X, C, ⟨_, _, hr⟩ => by
    have := nodeVals_slotsFrom d fs xs cs X (C ++ [c]) hr
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
    simp only [nodeVals, slotsFrom, List.map_cons, slotVal, this, List.cons.injEq, and_true]
    simp

theorem nodeVals_slots {d : List (AbstractByte BasicProvenance)} {spec : NodeSpec} {xs : List Int}
    {cs : List (Option (Nat × Int))} (h : NodeBytes d spec xs cs) :
    nodeVals spec xs cs = (slots spec).map (slotVal xs cs) :=
  nodeVals_slotsFrom d spec xs cs [] [] h

/-! ## From `Rep.otree`'s node bytes -/

/-- The payload fields of a node: offset and integer type, in order. -/
def intFields (spec : NodeSpec) : List (Offset × IntType) := spec.filterMap fun f => f.2.map (f.1, ·)

/-- The offsets of a node's child fields, in order (`Rep.otree`'s `offs`). -/
def childOffs (spec : NodeSpec) : List Nat := spec.filterMap fun f => if f.2.isNone then some f.1 else none

/-- Integers `xs` (fitting) at the offsets of `fs` in the bytes `d`. -/
def IntsAtOffs (d : List (AbstractByte BasicProvenance)) : List (Offset × IntType) → List Int → Prop
  | [], [] => True
  | (o, it) :: fs, x :: xs => o + it.size ≤ d.length ∧ 0 < it.size ∧
      encodeInt it x = .ok ((d.drop o).take it.size) ∧ IntsAtOffs d fs xs
  | _, _ => False

/-- Nullable pointers `cs` at the offsets `os` in the bytes `d`. -/
def ChildrenAt (d : List (AbstractByte BasicProvenance)) : List Nat → List (Option (Nat × Int)) → Prop
  | [], [] => True
  | o :: os, c :: cs => o + 8 ≤ d.length ∧ (d.drop o).take 8 = optPtrBytes c ∧ ChildrenAt d os cs
  | _, _ => False

theorem nodeBytes_of (d : List (AbstractByte BasicProvenance)) :
    ∀ (spec : NodeSpec) (xs : List Int) (cs : List (Option (Nat × Int))),
      IntsAtOffs d (intFields spec) xs → ChildrenAt d (childOffs spec) cs → NodeBytes d spec xs cs
  | [], [], [], _, _ => trivial
  | [], _ :: _, _, h, _ => by simp [intFields, IntsAtOffs] at h
  | [], [], _ :: _, _, h => by simp [childOffs, ChildrenAt] at h
  | (o, some it) :: fs, xs, cs, hi, hc => by
    match xs, hi with
    | x :: xs, ⟨h1, h2, h3, hr⟩ =>
      exact ⟨h1, h2, h3, nodeBytes_of d fs xs cs hr (by simpa [childOffs] using hc)⟩
  | (o, none) :: fs, xs, cs, hi, hc => by
    match cs, hc with
    | c :: cs, ⟨h1, h2, hr⟩ =>
      exact ⟨h1, h2, nodeBytes_of d fs xs cs (by simpa [intFields] using hi) hr⟩

/-- A nullable pointer's address is a `u64`. -/
def CRange : Option (Nat × Int) → Prop
  | none => True
  | some (_, a) => 0 ≤ a ∧ a < U64_MOD

theorem optPtrBytes_inj {c c' : Option (Nat × Int)} (h : optPtrBytes c = optPtrBytes c')
    (hc : CRange c) (hc' : CRange c') : c = c' := by
  match c, c', hc, hc' with
  | none, none, _, _ => rfl
  | none, some (k, a), _, _ => simp [optPtrBytes, ptrBytes] at h
  | some (k, a), none, _, _ => simp [optPtrBytes, ptrBytes] at h
  | some (k, a), some (k', a'), ⟨h0, h1⟩, ⟨h0', h1'⟩ =>
    simp only [optPtrBytes] at h
    have hk : k = k' := by
      simp only [ptrBytes, List.cons.injEq] at h
      have := h.1; simp only [AbstractByte.Init.injEq] at this
      have := this.2; simp at this; exact this
    have ha := decodeInt_ptrBytes (k := k) h0 h1
    rw [h, decodeInt_ptrBytes (k := k') h0' h1'] at ha
    simp at ha
    rw [hk, ha]

/-- The root of a well-formed `otree` with nodes of `sz` bytes. -/
theorem otree_root {α : Type} {p : Option (Nat × Int) → Rep α} {hdr : List (OTree α) → Bytes → Prop}
    {offs : List Nat} {sz : Nat} (M : Machine BasicMemory) {A : List Allocation}
    (hA : ∀ k : Nat, A[k]? = M.mem.memory.allocations.arr[k]?) {par : Option (Nat × Int)} :
    ∀ {t : OTree α} {ids : List Nat} {bs : Bytes}, Rep.otree p hdr offs 0 sz A par t ids bs →
      ∃ c, bs = optPtrBytes c ∧ CRange c ∧ ChildOk M sz c
  | .leaf, _, _, h => by
    simp only [Rep.otree] at h; exact ⟨none, h.2, trivial, trivial⟩
  | .node a cs, _, _, h => by
    simp only [Rep.otree] at h
    obtain ⟨k, addr, d, i₀, ics, -, hbs, hk, hba, hl, -⟩ := h
    simp only [BoxAddr] at hba
    refine ⟨some (k, addr), hbs, ⟨by omega, by omega⟩, ⟨_, by rw [← hA]; exact hk, rfl, rfl, ?_, ?_⟩⟩
    · simp [Allocation.size, hl]
    · simp only [BoxAddr]; omega

/-- The children of an `otrees`: each child's tree, pointer and footprint. -/
theorem otrees_children {α : Type} {p : Option (Nat × Int) → Rep α} {hdr : List (OTree α) → Bytes → Prop}
    {offs : List Nat} {sz : Nat} (M : Machine BasicMemory) {A : List Allocation}
    (hA : ∀ k : Nat, A[k]? = M.mem.memory.allocations.arr[k]?) {par : Option (Nat × Int)} (nb : Bytes) :
    ∀ (cs : List (OTree α)) (os ids : List Nat), Rep.otrees p hdr offs 0 sz A par cs os ids nb →
      ∃ ch : List (OTree α × Option (Nat × Int) × List Nat), ch.map (·.1) = cs ∧
        ids = (ch.map (·.2.2)).flatten ∧ ChildrenAt nb os (ch.map (·.2.1)) ∧
        ∀ e ∈ ch, Rep.otree p hdr offs 0 sz A par e.1 e.2.2 (optPtrBytes e.2.1) ∧ CRange e.2.1 ∧
          ChildOk M sz e.2.1
  | [], [], ids, h => by
    simp only [Rep.otrees] at h; exact ⟨[], rfl, by simp [h], trivial, by simp⟩
  | [], _ :: _, _, h => by simp [Rep.otrees] at h
  | _ :: _, [], _, h => by simp [Rep.otrees] at h
  | c :: cs, o :: os, ids, h => by
    simp only [Rep.otrees] at h
    obtain ⟨i₁, i₂, rfl, hle, hc, hcs⟩ := h
    obtain ⟨cc, hb, hr, hok⟩ := otree_root M hA hc
    obtain ⟨ch, h1, h2, h3, h4⟩ := otrees_children M hA nb cs os i₂ hcs
    refine ⟨(c, cc, i₁) :: ch, by simp [h1], by simp [h2], ⟨hle, hb, h3⟩, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨by rw [← hb]; exact hc, hr, hok⟩, h4⟩

/-- **A node's bytes `d`, its children `Rep.otrees` of `Box`es**: the children (tree, pointer,
footprint), and the node as `read` gives it at any live allocation that holds `d` (a heap node, a
node in a local variable): the payload integers `xs` and the children's pointers. -/
theorem otrees_node {α : Type} {p : Option (Nat × Int) → Rep α} {hdr : List (OTree α) → Bytes → Prop}
    {spec : NodeSpec} {sz : Nat} (M : Machine BasicMemory) {A : List Allocation}
    (hA : ∀ k : Nat, A[k]? = M.mem.memory.allocations.arr[k]?)
    (hsz : sz < TWO_POW_63) (hsz8 : sz % 8 = 0) {par : Option (Nat × Int)} {xs : List Int}
    {cs : List (OTree α)} {ids : List Nat} {d : Bytes} (hl : d.length = sz)
    (hints : IntsAtOffs d (intFields spec) xs)
    (hcs : Rep.otrees p hdr (childOffs spec) 0 sz A par cs (childOffs spec) ids d) :
    ∃ ch : List (OTree α × Option (Nat × Int) × List Nat),
      ids = (ch.map (·.2.2)).flatten ∧ ch.map (·.1) = cs ∧
      (∀ e ∈ ch, Rep.otree p hdr (childOffs spec) 0 sz A par e.1 e.2.2 (optPtrBytes e.2.1) ∧ CRange e.2.1) ∧
      ∀ (o : Oracle) (k : Nat) (alloc : Allocation), M.mem.memory.allocations.arr[k]? = some alloc →
        alloc.live = true → alloc.addr % 8 = 0 → alloc.data = d.toArray →
        read M o ⟨alloc.addr, some (⟨k⟩, ())⟩ (nodeTy spec sz) =
          .ok (.Tuple ((slots spec).map (slotVal xs (ch.map (·.2.1))))) := by
  obtain ⟨ch, h1, h2, h3, h4⟩ := otrees_children M hA d cs _ ids hcs
  refine ⟨ch, h2, h1, fun e he => ⟨(h4 e he).1, (h4 e he).2.1⟩, fun o k alloc hk hlive hal hdata => ?_⟩
  have hnb := nodeBytes_of d spec _ _ hints h3
  rw [← nodeVals_slots hnb]
  exact read_node M o k alloc spec sz _ _ d hk hlive hal hdata hl hsz hsz8 hnb (fun c hc => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact (h4 e he).2.2)

/-- **A node of an `otree` of `Box`es** (Next (e)): its allocation `k` at `addr`, its children
(tree, pointer, footprint), and the node as `read` gives it: the payload integers `pv a` (the
payload is integers at `intFields spec`, with no footprint) and the children's pointers. -/
theorem otree_node {α : Type} {p : Option (Nat × Int) → Rep α} {hdr : List (OTree α) → Bytes → Prop}
    {spec : NodeSpec} {sz : Nat} (pv : α → List Int) (M : Machine BasicMemory) {A : List Allocation}
    (hA : ∀ k : Nat, A[k]? = M.mem.memory.allocations.arr[k]?)
    (hp : ∀ par a i bs, p par A a i bs → i = [] ∧ IntsAtOffs bs (intFields spec) (pv a))
    (hsz : sz < TWO_POW_63) (hsz8 : sz % 8 = 0) {par : Option (Nat × Int)} {a : α}
    {cs : List (OTree α)} {ids : List Nat} {bs : Bytes}
    (h : Rep.otree p hdr (childOffs spec) 0 sz A par (.node a cs) ids bs) :
    ∃ (k : Nat) (addr : Int) (ch : List (OTree α × Option (Nat × Int) × List Nat)),
      bs = ptrBytes k addr ∧ BoxAddr addr sz ∧ ids = k :: (ch.map (·.2.2)).flatten ∧ ch.map (·.1) = cs ∧
      (∀ e ∈ ch, Rep.otree p hdr (childOffs spec) 0 sz A (some (k, addr)) e.1 e.2.2 (optPtrBytes e.2.1) ∧
        CRange e.2.1) ∧
      ∀ o, read M o ⟨addr, some (⟨k⟩, ())⟩ (nodeTy spec sz) =
        .ok (.Tuple ((slots spec).map (slotVal (pv a) (ch.map (·.2.1))))) := by
  simp only [Rep.otree] at h
  obtain ⟨k, addr, d, i₀, ics, hids, hbs, hk, hba, hl, -, hpl, hcs⟩ := h
  simp only [List.drop_zero] at hpl hcs
  obtain ⟨rfl, hints⟩ := hp _ _ _ _ hpl
  obtain ⟨ch, h2, h1, h4, hrd⟩ := otrees_node M hA hsz hsz8 hl hints hcs
  simp only [BoxAddr] at hba
  exact ⟨k, addr, ch, hbs, hba, by rw [hids, h2, List.nil_append], h1, h4, fun o =>
    hrd o k ⟨d.toArray, addr, 8, .Heap, true, ()⟩ (by rw [← hA]; exact hk) rfl hba.1 rfl⟩

end Entry
end MiniRust
