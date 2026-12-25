import MiniRustEntry.Values.Box
import MiniRustTools.Types.TypedBytes

/-!
# The payload of a `Box<T>`, for every `T`
-/

namespace MiniRust

/-- **`bs` is the representation of the value `v` of type `ty`, valid where the allocations `pre` are**:
`TypedBytes` (`MiniRustTools/Types/TypedBytes.lean`) for a value that holds safe pointers, whose validity depends on
memory: `v` is valid in every machine whose allocations start with `pre`. -/
structure TypedAt (pre : List Allocation) (ty : Ty) (v : Val BasicMemory)
    (bs : List (AbstractByte BasicProvenance)) : Prop where
  decode : Ty.decode ty bs = .ok (some v)
  encode : Ty.encode ty v = .ok bs
  check : ∀ (L : List Allocation) prog acc ipc ths a sy lk gp fp vp so se c,
    ({ prog, mem := { memory := { allocations := AllocList.ofArray (List.toArray (pre ++ L)) },
                      accesses := acc },
       intptrcast := ipc, threads := ths, active_thread := a, synchronized_threads := sy, locks := lk,
       global_ptrs := gp, fn_ptrs := fp, vtable_ptrs := vp, stdout := so, stderr := se, choices := c } :
      Machine BasicMemory).check_value v ty = .ok ()
  abi : check_abi_compatibility ty ty = true
  retag : ∀ (o : Oracle) (b : Bool) prog mem ipc (f : StackFrame BasicMemory) fs st up ts sy lk
      gp fp vp so se c,
    (Machine.retag_val v ty b).run' o
        (⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩ :
          Machine BasicMemory) =
      (.ok v, ⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩)

/-- A value without safe pointers is valid in every memory. -/
theorem TypedBytes.at {ty : Ty} {v : Val BasicMemory} {bs : List (AbstractByte BasicProvenance)}
    (h : TypedBytes ty v bs) (pre : List Allocation) : TypedAt pre ty v bs :=
  ⟨h.decode, h.encode, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h.check _, h.abi, h.retag⟩

namespace Rules.TypedBytesAt

/-- For `open scoped MiniRust.Rules.TypedBytesAt`: a callee takes a `TypedAt` value, the caller has it as `TypedBytes`. -/
scoped macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | exact TypedBytes.at (by assumption) _
      | (simp only [List.length_cons, List.length_drop, List.length_append, List.length_nil]; omega))

end Rules.TypedBytesAt

/-- A sized type has no metadata. -/
theorem Ty.meta_kind_of_sized {t : Target} {ty : Ty} {s : Size} {a : Align} (h : ty.layout t = .Sized s a) :
    ty.meta_kind = .None := by
  cases ty with
  | Tuple fs hd tl => cases tl <;> simp_all [Ty.layout, Ty.meta_kind]
  | _ => simp_all [Ty.layout, Ty.meta_kind]

/-- What the validity of an `Option<Box<T>>` asks, `T` of `sz` bytes aligned to 8: null, or a pointer to
the start of a live allocation of `sz` bytes at an address where a `Box<T>` may point. -/
def BoxTarget (sz : Nat) (allocs : List Allocation) : Option (Nat × Int) → Prop
  | none => True
  | some (k, a) => BoxAddr a sz ∧ ∃ (d : List (AbstractByte BasicProvenance)) (kd : AllocationKind),
      d.length = sz ∧ allocs[k]? = some ⟨d.toArray, a, 8, kd, true, ()⟩

theorem BoxTarget.append {sz : Nat} {allocs : List Allocation} (L : List Allocation) :
    ∀ {c : Option (Nat × Int)}, BoxTarget sz allocs c → BoxTarget sz (allocs ++ L) c
  | none, h => h
  | some _, ⟨h, d, kd, hd, hk⟩ => ⟨h, d, kd, hd, by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk⟩

/-- The root of an `otree` of boxes is a `BoxTarget`. -/
theorem Rep.otree_boxTarget {α : Type} {p : Option (Nat × Int) → Rep α}
    {hdr : List (OTree α) → Bytes → Prop} {offs : List Nat} {no sz : Nat} {A : List Allocation}
    {par : Option (Nat × Int)} :
    ∀ {t : OTree α} {ids : List Nat} {bs : Bytes}, Rep.otree p hdr offs no sz A par t ids bs →
      ∃ c, bs = optPtrBytes c ∧ BoxTarget sz A c
  | .leaf, _, _, h => by
    simp only [Rep.otree] at h; exact ⟨none, h.2, trivial⟩
  | .node a cs, _, _, h => by
    simp only [Rep.otree] at h
    obtain ⟨k, addr, d, i₀, ics, -, hbs, hk, hba, hl, -⟩ := h
    exact ⟨some (k, addr), hbs, hba, d, .Heap, hl, hk⟩

/-! ## The values of a node's fields -/

/-- An integer that fits. -/
theorem TypedAt.int (pre : List Allocation) {it : IntType} {x : Int}
    {bs : List (AbstractByte BasicProvenance)} (h : encodeInt it x = .ok bs) (h0 : 0 < it.size) :
    TypedAt pre (.Int it) (.Int x) bs where
  decode := by simpa [Ty.decode] using (Entry.decodeInt_of_encode h h0).1
  encode := by simpa [Ty.encode] using h
  check := by
    intros
    have := (Entry.decodeInt_of_encode h h0).2
    simp [Machine.check_value, this, ensureElseUB]; rfl
  abi := by simp [check_abi_compatibility]
  retag := by intros; simp [Machine.retag_val]

open Entry in
/-- An `Option<Box<T>>`. -/
theorem TypedAt.optBox {pre : List Allocation} {sz : Nat} (hsz : sz < TWO_POW_63)
    {c : Option (Nat × Int)} (h : BoxTarget sz pre c) :
    TypedAt pre (optBoxTy sz 8) (optBoxVal (childPtr c)) (optPtrBytes c) where
  decode := by
    apply decode_child rfl
    rintro k a rfl
    obtain ⟨⟨-, h1, h2⟩, -⟩ := h
    omega
  encode := by
    match c, h with
    | none, _ => exact optPtr_encode_none _
    | some (k, a), ⟨⟨_, h1, h2⟩, _⟩ => exact optPtr_encode_some rfl (by omega) (by omega)
  check := by
    intros
    match c, h with
    | none, _ => exact check_optPtr_none _ _
    | some (k, a), ⟨⟨h0, h1, h2⟩, d, kd, hd, hk⟩ =>
      refine check_optPtr_some _ (safePtr_box sz 8) k a ⟨d.toArray, a, 8, kd, true, ()⟩ ?_ rfl rfl ?_ ?_
        (by omega) (by omega) hsz
      · simp only [AllocList.ofArray, List.getElem?_toArray]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk
      · simp [Allocation.size, hd]
      · simp [Align.isAligned]; omega
  abi := by
    simp only [optPtrTy, headL]
    minirust_exec
  retag := by
    intros
    rcases c with _ | ⟨k, a⟩ <;> simp only [optBoxVal, childPtr, optPtrTy, headL] <;> minirust_exec

/-! ## A struct -/

/-- The fields `fs` of a struct hold the values `vs` in its bytes `bs`. -/
def FieldsAt (pre : List Allocation) (bs : List (AbstractByte BasicProvenance)) :
    List (Offset × Ty) → List (Val BasicMemory) → Prop
  | [], [] => True
  | (o, ty) :: fs, v :: vs => ((ty.layout T).size? = some ty.sizeN ∧ o + ty.sizeN ≤ bs.length ∧
      TypedAt pre ty v ((bs.drop o).take ty.sizeN)) ∧ FieldsAt pre bs fs vs
  | _, _ => False

/-- `o ≤ i < o + n`. -/
def inRange (o n i : Nat) : Bool := decide (o ≤ i) && decide (i < o + n)

theorem inRange_false {o n i : Nat} : inRange o n i = false ↔ i < o ∨ o + n ≤ i := by
  simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

/-- Byte `i` of a struct belongs to one of its fields. -/
def inField (fs : List (Offset × Ty)) (i : Nat) : Bool := fs.any fun p => inRange p.1 p.2.sizeN i

theorem FieldsAt.length {pre : List Allocation} {bs : List (AbstractByte BasicProvenance)} :
    ∀ {fs : List (Offset × Ty)} {vs : List (Val BasicMemory)}, FieldsAt pre bs fs vs → vs.length = fs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [FieldsAt.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem FieldsAt.zip {pre : List Allocation} {bs : List (AbstractByte BasicProvenance)} :
    ∀ {fs : List (Offset × Ty)} {vs : List (Val BasicMemory)}, FieldsAt pre bs fs vs →
      ∀ p ∈ fs.zip vs, (p.1.2.layout T).size? = some p.1.2.sizeN ∧ p.1.1 + p.1.2.sizeN ≤ bs.length ∧
        TypedAt pre p.1.2 p.2 ((bs.drop p.1.1).take p.1.2.sizeN)
  | [], [], _ => by simp
  | (o, ty) :: fs, v :: vs, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨h.1, FieldsAt.zip h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Writing parts of `bs` at their own places into `acc`, which agrees with `bs` outside the parts still
to write, gives `bs`. -/
theorem writes_eq (bs : List (AbstractByte BasicProvenance)) :
    ∀ (ps : List (Offset × Ty)) (acc : List (AbstractByte BasicProvenance)), acc.length = bs.length →
      (∀ p ∈ ps, p.1 + p.2.sizeN ≤ bs.length) →
      (∀ i, i < bs.length → inField ps i = false → acc[i]? = bs[i]?) →
      ps.foldl (fun acc p => writeSubsliceAtIndex acc p.1 ((bs.drop p.1).take p.2.sizeN)) acc = bs
  | [], acc, hl, _, h => by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < bs.length
    · exact h i hi rfl
    · simp [List.getElem?_eq_none (by minirust_omega : acc.length ≤ i), List.getElem?_eq_none (by minirust_omega : bs.length ≤ i)]
  | p :: ps, acc, hl, hle, h => by
    have hp : p.1 + p.2.sizeN ≤ bs.length := hle p List.mem_cons_self
    have hpl : ((bs.drop p.1).take p.2.sizeN).length = p.2.sizeN := by simp; minirust_omega
    rw [List.foldl_cons]
    apply writes_eq bs ps
    · simp [writeSubsliceAtIndex]; minirust_omega
    · exact fun q hq => hle q (List.mem_cons_of_mem _ hq)
    · intro i hi hf
      simp only [writeSubsliceAtIndex, hpl]
      by_cases h1 : i < p.1
      · rw [List.append_assoc, List.getElem?_append_left (by simp; minirust_omega), List.getElem?_take_of_lt h1]
        apply h i hi
        simp only [inField, List.any_cons, Bool.or_eq_false_iff] at hf ⊢
        exact ⟨inRange_false.mpr (.inl h1), hf⟩
      · by_cases h2 : i < p.1 + p.2.sizeN
        · rw [List.append_assoc, List.getElem?_append_right (by simp; minirust_omega),
            List.getElem?_append_left (by simp; minirust_omega), List.getElem?_take_of_lt (by simp; minirust_omega),
            List.getElem?_drop]
          congr 1; simp; minirust_omega
        · rw [List.getElem?_append_right (by simp; minirust_omega), List.getElem?_drop]
          rw [← h i hi (by
            simp only [inField, List.any_cons, Bool.or_eq_false_iff] at hf ⊢
            exact ⟨inRange_false.mpr (.inr (by minirust_omega)), hf⟩)]
          congr 1; simp; minirust_omega

theorem foldlM_writes {pre : List Allocation} (bs : List (AbstractByte BasicProvenance)) :
    ∀ (fs : List (Offset × Ty)) (vs : List (Val BasicMemory)) (acc : List (AbstractByte BasicProvenance)),
      FieldsAt pre bs fs vs →
      (fs.zip vs).foldlM (fun bytes p => do
        pure (writeSubsliceAtIndex bytes p.1.1 (← p.1.2.encode p.2))) acc =
      (.ok (fs.foldl (fun acc p => writeSubsliceAtIndex acc p.1 ((bs.drop p.1).take p.2.sizeN)) acc) :
        Result _)
  | [], [], _, _ => rfl
  | (o, ty) :: fs, v :: vs, acc, h => by
    simp only [List.zip_cons_cons, List.foldlM_cons, h.1.2.2.encode, List.foldl_cons]
    exact foldlM_writes bs fs vs _ h.2
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem abi_fields {pre : List Allocation} {bs : List (AbstractByte BasicProvenance)} :
    ∀ {fs : List (Offset × Ty)} {vs : List (Val BasicMemory)}, FieldsAt pre bs fs vs →
      (fs.zip fs).all (fun p => p.1.1 == p.2.1 && check_abi_compatibility p.1.2 p.2.2) = true
  | [], [], _ => rfl
  | (o, ty) :: fs, v :: vs, h => by
    simp only [List.zip_cons_cons, List.all_cons, beq_self_eq_true, h.1.2.2.abi, Bool.and_self,
      Bool.true_and]
    exact abi_fields h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem retag_fields {pre : List Allocation} {bs : List (AbstractByte BasicProvenance)} (o : Oracle) (b : Bool)
    prog mem ipc (f : StackFrame BasicMemory) (ks : List (StackFrame BasicMemory)) st up ts sy lk gp fp vp so se c :
    ∀ {fs : List (Offset × Ty)} {vs : List (Val BasicMemory)}, FieldsAt pre bs fs vs →
      ((vs.zip fs).mapM fun p => Machine.retag_val p.1 p.2.2 b).run' o
        (⟨prog, mem, ipc, ⟨f :: ks, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩ : Machine BasicMemory) =
      (.ok vs, ⟨prog, mem, ipc, ⟨f :: ks, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩)
  | [], [], _ => rfl
  | (_, ty) :: fs, v :: vs, h => by
    simp only [List.zip_cons_cons, List.mapM_cons, MachineM.run'_bind, h.1.2.2.retag, MachineM.bindK,
      retag_fields o b prog mem ipc f ks st up ts sy lk gp fp vp so se c h.2]
    rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- **A struct**: `bs` has the struct's size, each field holds its value, and the padding is
uninitialised (what encoding a struct gives). -/
theorem TypedAt.tuple {pre : List Allocation} {fs : List (Offset × Ty)} {vs : List (Val BasicMemory)}
    {head : TupleHeadLayout} {bs : List (AbstractByte BasicProvenance)}
    (hl : bs.length = head.head_size_and_align.1) (hf : FieldsAt pre bs fs vs)
    (hpad : ∀ i, i < bs.length → inField fs i = false → bs[i]? = some .Uninit) :
    TypedAt pre (.Tuple fs head none) (.Tuple vs) bs where
  decode := by
    exact Entry.decode_tuple_of _ _ _ _ hl hf.length fun p hp =>
      ⟨(hf.zip p hp).1, (hf.zip p hp).2.2.decode⟩
  encode := by
    have h1 : (vs.length != fs.length) = false := by simp [hf.length]
    simp only [Ty.encode, Option.isSome_none, Bool.false_eq_true, ite_false, h1]
    have h2 : (fs.attach.zip vs).map (fun x => (x.1.1, x.2)) = fs.zip vs :=
      (List.zip_map_left (f := Subtype.val) (l₁ := fs.attach) (l₂ := vs)).symm.trans
        (by rw [List.attach_map_subtype_val])
    have := foldlM_writes bs fs vs (List.replicate head.head_size_and_align.1 .Uninit) hf
    rw [← h2, List.foldlM_map] at this
    refine this.trans (congrArg _ (writes_eq bs fs _ (by simp [hl]) (fun p hp => ?_) fun i hi h => ?_))
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
      exact (hf.zip (fs[n], vs[n]'(by rw [hf.length]; exact hn)) (by
        rw [List.mem_iff_getElem]; exact ⟨n, by simp [hf.length, hn], by simp⟩)).2.1
    · rw [hpad i hi h, List.getElem?_replicate_of_lt (by omega)]
  check := by
    intros
    exact Entry.check_tuple_of _ _ _ _ hf.length fun p hp => (hf.zip p hp).2.2.check _ _ _ _ _ _ _ _ _ _ _ _ _ _
  abi := by
    have h2 : (fs.attach.zip fs).map (fun x => (x.1.1, x.2)) = fs.zip fs :=
      (List.zip_map_left (f := Subtype.val) (l₁ := fs.attach) (l₂ := fs)).symm.trans
        (by rw [List.attach_map_subtype_val])
    have := abi_fields hf
    rw [← h2, List.all_map] at this
    simp only [check_abi_compatibility, beq_self_eq_true, Bool.true_and, Bool.and_true]
    exact this
  retag := by
    intro o b prog mem ipc f ks st up ts sy lk gp fp vp so se c
    have h2 : (vs.zip fs.attach).map (fun x => (x.1, x.2.1)) = vs.zip fs :=
      (List.zip_map_right (f := Subtype.val) (l₁ := vs) (l₂ := fs.attach)).symm.trans
        (by rw [List.attach_map_subtype_val])
    have := retag_fields o b prog mem ipc f ks st up ts sy lk gp fp vp so se c hf
    rw [← h2, List.mapM_map] at this
    simp only [Machine.retag_val, MachineM.run'_bind]
    erw [this]
    rfl

open Entry in
/-- The fields of a node of integers and children (`NodeSpec`, `MiniRustEntry/Values/Box.lean`). -/
theorem fieldsAt_node {pre : List Allocation} {sz : Nat} (hsz : sz < TWO_POW_63)
    {d : List (AbstractByte BasicProvenance)} :
    ∀ {spec : NodeSpec} {xs : List Int} {cs : List (Option (Nat × Int))}, NodeBytes d spec xs cs →
      (∀ c ∈ cs, BoxTarget sz pre c) →
      FieldsAt pre d (spec.map fun f => (f.1, nodeFieldTy sz f.2)) (nodeVals spec xs cs)
  | [], [], [], _, _ => trivial
  | (o, some it) :: fs, x :: xs, cs, ⟨hle, hpos, he, hr⟩, hc =>
    ⟨⟨rfl, hle, TypedAt.int pre he hpos⟩, fieldsAt_node hsz hr hc⟩
  | (o, none) :: fs, xs, c :: cs, ⟨hle, hb, hr⟩, hc =>
    ⟨⟨rfl, hle, by
        have := TypedAt.optBox hsz (hc c List.mem_cons_self)
        rw [← hb] at this; exact this⟩,
      fieldsAt_node hsz hr fun c' h' => hc c' (List.mem_cons_of_mem _ h')⟩

open Entry in
/-- **A node of integers and children** (`nodeTy`, `nodeVals`: the node as the entry lemma describes it),
its padding uninitialised. -/
theorem typedAt_node {pre : List Allocation} {sz : Nat} (hsz : sz < TWO_POW_63) (h8 : sz % 8 = 0)
    {d : List (AbstractByte BasicProvenance)} {spec : NodeSpec} {xs : List Int}
    {cs : List (Option (Nat × Int))} (hl : d.length = sz) (hb : NodeBytes d spec xs cs)
    (hc : ∀ c ∈ cs, BoxTarget sz pre c)
    (hpad : ∀ i, i < d.length → inField (spec.map fun f => (f.1, nodeFieldTy sz f.2)) i = false →
      d[i]? = some .Uninit) :
    TypedAt pre (nodeTy spec sz) (.Tuple (nodeVals spec xs cs)) d :=
  TypedAt.tuple (by rw [headL_sz8 h8, hl]) (fieldsAt_node hsz hb hc) hpad

/-- A `bool`. -/
theorem TypedAt.bool (pre : List Allocation) (b : Bool) :
    TypedAt pre .Bool (.Bool b) [.Init (if b then 1 else 0) none] := by
  refine TypedBytes.at ?_ pre
  cases b <;> minirust_typed_bytes

/-- One field: its size `n` and its bytes `b`. -/
theorem FieldsAt.cons {pre : List Allocation} {bs b : List (AbstractByte BasicProvenance)} {o n : Nat} {ty : Ty}
    {v : Val BasicMemory} {fs : List (Offset × Ty)} {vs : List (Val BasicMemory)} (h : TypedAt pre ty v b)
    (hn : (ty.layout T).size? = some n) (hle : o + n ≤ bs.length) (hb : (bs.drop o).take n = b)
    (hr : FieldsAt pre bs fs vs) : FieldsAt pre bs ((o, ty) :: fs) (v :: vs) := by
  have : ty.sizeN = n := by simp [Ty.sizeN, hn]
  exact ⟨⟨by rw [hn, this], by rw [this]; exact hle, by rw [this, hb]; exact h⟩, hr⟩

theorem sizeN_enum (vs : List (Int × Variant)) (it : IntType) (d : Discriminator) (sz al : Nat) :
    (Ty.Enum vs it d sz al).sizeN = sz := rfl
theorem drop_i64Bytes (x : Int) (n : Nat) : (i64Bytes x).drop (n + 8) = [] :=
  List.drop_eq_nil_of_le (by rw [i64Bytes_length]; omega)
theorem drop_optPtrBytes (c : Option (Nat × Int)) (n : Nat) : (optPtrBytes c).drop (n + 8) = [] :=
  List.drop_eq_nil_of_le (by rw [optPtrBytes_length]; omega)

/-- `minirust_typed_at [d₁, …]` proves `TypedAt pre ty v bs` for a concrete struct type `ty` (a
`Ty.Tuple` literal), its value `v` (the list of its fields' values) and its bytes `bs` (the fields'
encodings appended or written out, the padding `List.replicate n .Uninit`), each field from a `TypedAt`
hypothesis; `dᵢ` are definitions to unfold in `ty`, `v` and `bs`. -/
syntax "minirust_typed_at" (" [" ident,* "]")? : tactic
macro_rules
  | `(tactic| minirust_typed_at) => `(tactic| minirust_typed_at [])
  | `(tactic| minirust_typed_at [$ds,*]) => `(tactic| (
      try simp only [$[$ds:ident],*] at ⊢
      refine TypedAt.tuple ?len ?fields ?pad
      case len => simp [i64Bytes_length, optPtrBytes_length, TupleHeadLayout.head_size_and_align, Size.alignTo]
      case fields =>
        repeat' (first
          | exact trivial
          | refine FieldsAt.cons (by assumption) rfl ?_ ?_ ?_)
        all_goals simp [i64Bytes_length, optPtrBytes_length, List.drop_append, List.take_append, drop_i64Bytes,
          drop_optPtrBytes]
      case pad =>
        intro i hi hf
        simp only [inField, List.any_cons, List.any_nil, Entry.sizeN_int, Entry.sizeN_optPtrTy,
          Entry.sizeN_bool, sizeN_enum, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
          i64Bytes_length, optPtrBytes_length] at hi
        simp only [List.getElem?_append, List.length_append, List.length_cons, List.length_nil,
          List.length_replicate, i64Bytes_length, optPtrBytes_length]
        repeat' split
        all_goals first
          | omega
          | exact List.getElem?_replicate_of_lt (by omega)))

/-- AV-0067: five fields, a `bool` and padding. -/
example (pre : List Allocation) (v : Int) (b : Bool) (c₀ c₁ c₂ : Option (Nat × Int))
    (hv : TypedAt pre (.Int ⟨.Signed, 8⟩) (.Int v) (i64Bytes v))
    (h0 : BoxTarget 40 pre c₀) (h1 : BoxTarget 40 pre c₁) (h2 : BoxTarget 40 pre c₂) :
    TypedAt pre (.Tuple [(0, .Int ⟨.Signed, 8⟩), (32, .Bool), (8, Entry.optBoxTy 40 8), (16, Entry.optBoxTy 40 8),
        (24, Entry.optBoxTy 40 8)] ⟨40, 8, none⟩ none)
      (.Tuple [.Int v, .Bool b, Entry.optBoxVal (Entry.childPtr c₀), Entry.optBoxVal (Entry.childPtr c₁),
        Entry.optBoxVal (Entry.childPtr c₂)])
      (i64Bytes v ++ optPtrBytes c₀ ++ optPtrBytes c₁ ++ optPtrBytes c₂ ++ [.Init (if b then 1 else 0) none] ++
        List.replicate 7 .Uninit) := by
  have hb := TypedAt.bool pre b
  have := TypedAt.optBox (by decide) h0
  have := TypedAt.optBox (by decide) h1
  have := TypedAt.optBox (by decide) h2
  minirust_typed_at

end MiniRust
