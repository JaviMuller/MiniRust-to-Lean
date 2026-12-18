import MiniRustLean.Proof.EntryCells
import MiniRustLean.Proof.EntryLayout

/-!
# Values of any owned layout: from bytes to values, and as placed arguments

Rust types built from integers, `bool`, `char`, structs, tuples, enums, `Vec` and `Box`, at the
level of one value. A value's layout predicate is a `RepV` (a `Rep` of `Proof/Layout.lean`
applied to the value: allocations, footprint, bytes). Two judgements, each closed under every type
constructor:

- `Reads M τ bs w`: the bytes `bs`, read at type `τ` in the machine `M`, are the value `w`
  (their length, `decode`, `check_value`). The lemmas `Reads.tuple`, `.variant`, `.array`, `.vec`,
  `.box` build it from the parts' `Reads`; `FieldsV.parts` and `seq_parts` take a layout
  predicate's bytes apart.
- `PlacedAt ss n addrs τ w lo sz r`: the value `w`, whose heap parts are the cells
  `lo … lo + sz - 1` of `ss` (at `addrs`, allocations from `n`), encodes to its size, is
  well-formed, and its encoding satisfies the layout predicate `r` with those cells as footprint.
  The lemmas `placedAt_*` build it the same way.

A recursive Rust type needs no case of its own: its values are finite, and the user's induction on
the value applies these lemmas at each node.
-/

namespace MiniRust
namespace Entry
open Init (AddrFit)

/-- The layout predicate of one value: a `Rep` applied to it. -/
abbrev RepV := List Allocation → List Nat → Bytes → Prop

/-- The type has the size `sizeN` (`rfl` for every sized type). -/
abbrev Szd (τ : Ty) : Prop := (τ.layout T).size? = some τ.sizeN

/-- **The bytes `bs`, at type `τ` in the machine `M`, are the value `w`.** -/
structure Reads (M : Machine BasicMemory) (τ : Ty) (bs : Bytes) (w : Val BasicMemory) : Prop where
  len : bs.length = τ.sizeN
  dec : τ.decode bs = .ok (some w)
  chk : M.check_value w τ = .ok ()

/-- A type whose values round-trip (no safe pointers in it) reads the value it encodes. -/
theorem RoundTrips.reads {M : Machine BasicMemory} {τ : Ty} (h : RoundTrips τ τ.sizeN) {w : Val BasicMemory}
    {bs : Bytes} (he : τ.encode w = .ok bs) : Reads M τ bs w :=
  ⟨(h w bs he).1, (h w bs he).2.1, (h w bs he).2.2 M⟩

theorem Reads.int {M : Machine BasicMemory} {it : IntType} (h0 : 0 < it.size) {x : Int} {bs : Bytes}
    (h : encodeInt it x = .ok bs) : Reads M (.Int it) bs (.Int x) :=
  RoundTrips.reads (roundTrips_int h0) (by simpa only [Ty.encode] using h)

theorem Reads.bool {M : Machine BasicMemory} (b : Bool) :
    Reads M .Bool [.Init (if b then 1 else 0) none] (.Bool b) :=
  RoundTrips.reads roundTrips_bool (by simp [Ty.encode]; rfl)

/-- **A tuple (or struct)** from its fields, each read at its offset. -/
theorem Reads.tuple {M : Machine BasicMemory} {fs : List (Offset × Ty)} {head : TupleHeadLayout}
    {ws : List (Val BasicMemory)} {bs : Bytes} (hlen : ws.length = fs.length)
    (hbs : bs.length = head.head_size_and_align.1)
    (h : ∀ p ∈ fs.zip ws, Szd p.1.2 ∧ Reads M p.1.2 ((bs.drop p.1.1).take p.1.2.sizeN) p.2) :
    Reads M (.Tuple fs head none) bs (.Tuple ws) where
  len := by rw [sizeN_tuple]; exact hbs
  dec := decode_tuple_of fs head bs ws hbs hlen fun p hp => ⟨(h p hp).1, (h p hp).2.dec⟩
  chk := check_tuple_of M fs head ws hlen fun p hp => (h p hp).2.chk

/-- The discriminator a single branch leads to on the tag `t`. -/
def branchAt (children : List ((Int × Int) × Discriminator)) (fb : Discriminator) (t : Int) : Discriminator :=
  match children.find? fun c => decide (c.1.1 ≤ t) && decide (t < c.1.2) with
  | some c => c.2
  | none => fb

/-- The variant with discriminant `d`. -/
def variantAt? (variants : List (Int × Variant)) (d : Int) : Option Variant := (findVariant variants d).map (·.1)

theorem branchAt_findChild (children : List ((Int × Int) × Discriminator)) (fb : Discriminator) (t : Int) :
    branchAt children fb t = match findChild children t with | some c => c.1 | none => fb := by
  have h : children.find? (fun c => decide (c.1.1 ≤ t) && decide (t < c.1.2)) =
      (children.attach.find? (fun ⟨((s, e), _), _⟩ => s ≤ t && t < e)).map Subtype.val := by
    conv_lhs => rw [← List.attach_map_subtype_val children]
    rw [List.find?_map]; rfl
  simp only [branchAt, findChild, h]
  cases children.attach.find? (fun ⟨((s, e), _), _⟩ => s ≤ t && t < e) with
  | none => rfl
  | some c => obtain ⟨⟨r, d⟩, hc⟩ := c; rfl

/-- **An enum value** from its variant's data: the discriminator (one branch, on the integer of type
`it` at `off`) reads the tag `t`, which leads to variant `d`, whose type `τd` reads the data. -/
theorem Reads.variant {M : Machine BasicMemory} {variants : List (Int × Variant)} {dty it : IntType} {off : Offset}
    {children : List ((Int × Int) × Discriminator)} {fb : Discriminator} {sz : Nat} {al : Align} {d : Int} {τd : Ty}
    {tagger : List (Offset × (IntType × Int))} {t : Int} {bs : Bytes} {w : Val BasicMemory}
    (hv : variantAt? variants d = some (.mk τd tagger)) (hsz : τd.sizeN = sz)
    (ht : decodeInt it ((bs.drop off).take it.size) = .ok (some (.Int t)))
    (hd : branchAt children fb t = .Known d) (h : Reads M τd bs w) :
    Reads M (.Enum variants dty (.Branch off it fb children) sz al) bs (.Variant d w) := by
  have hl : bs.length = sz := by rw [h.len, hsz]
  obtain ⟨p, hv'⟩ : ∃ p, findVariant variants d = some ⟨.mk τd tagger, p⟩ := by
    simp only [variantAt?] at hv
    cases hf : findVariant variants d with
    | none => simp [hf] at hv
    | some x => obtain ⟨v, p⟩ := x; simp only [hf, Option.map_some, Option.some.injEq] at hv; subst hv; exact ⟨p, rfl⟩
  have hdd : decode_discriminant (m := Result) (P := BasicProvenance)
      (fun offset sz => pure (subsliceWithLength bs offset sz)) (.Branch off it fb children) = .ok (some d) := by
    rw [branchAt_findChild] at hd
    rw [decode_discriminant]
    simp only [subsliceWithLength, pure_bind, ht, liftResult]
    cases hc : findChild children t with
    | none => simp only [hc] at hd ⊢; subst hd; simp [decode_discriminant]; rfl
    | some c => obtain ⟨c, hcm⟩ := c; simp only [hc] at hd ⊢; subst hd; simp [decode_discriminant]; rfl
  refine ⟨hl, ?_, ?_⟩
  · simp only [Ty.decode, hl, bne_self_eq_false, Bool.false_eq_true, ite_false, hdd]
    simp only [bind, Except.bind]
    split
    · next heq => rw [hv'] at heq; cases heq; simp only [h.dec]; rfl
    · next heq => rw [hv'] at heq; cases heq
  · simp only [Machine.check_value, hv']; exact h.chk

/-! ## Arrays -/

theorem flatten_slice {α : Type} (e : Nat) : ∀ (cs : List (List α)), (∀ c ∈ cs, c.length = e) → ∀ (i : Nat) (h : i < cs.length),
    (cs.flatten.drop (i * e)).take e = cs[i]
  | c :: cs, hc, 0, _ => by
    have := hc c List.mem_cons_self
    simp [← this]
  | c :: cs, hc, i + 1, h => by
    have h0 := hc c List.mem_cons_self
    have := flatten_slice e cs (fun c' h' => hc c' (List.mem_cons_of_mem _ h')) i (by simpa using h)
    simp only [List.flatten_cons, List.getElem_cons_succ, ← this]
    rw [show (i + 1) * e = c.length + i * e by rw [h0, Nat.succ_mul, Nat.add_comm], ← List.drop_drop, List.drop_left]

theorem length_flatten_const {α : Type} (e : Nat) : ∀ (cs : List (List α)), (∀ c ∈ cs, c.length = e) →
    cs.flatten.length = e * cs.length
  | [], _ => by simp
  | c :: cs, hc => by
    simp only [List.flatten_cons, List.length_append, hc c List.mem_cons_self, List.length_cons, Nat.mul_succ,
      length_flatten_const e cs fun c' h' => hc c' (List.mem_cons_of_mem _ h'), Nat.add_comm]

theorem sizeN_array (τ : Ty) (n : Nat) : Szd (.Array τ n) ∧ (Ty.Array τ n).sizeN = τ.sizeN * n := by
  simp [Szd, Ty.sizeN, Ty.layout, LayoutStrategy.size?]

theorem szd_of {τ : Ty} {s al : Nat} (h : sizeAlign τ = .ok (s, al)) : Szd τ := by
  simp only [sizeAlign, Ty.expectSize, unwrapOr] at h
  cases hl : (τ.layout T).size? with
  | none => simp [hl, specPanic, bind, Except.bind] at h
  | some s => simp [Szd, Ty.sizeN, hl]

theorem sizeAlign_array {τ : Ty} {al : Nat} (h : sizeAlign τ = .ok (τ.sizeN, al)) (n : Nat) :
    sizeAlign (.Array τ n) = .ok ((Ty.Array τ n).sizeN, al) := by
  have hs := szd_of h
  have ha : (τ.layout T).align? = some al := by
    simp only [sizeAlign, Ty.expectSize, Ty.expectAlign, unwrapOr, hs] at h
    cases hl : (τ.layout T).align? with
    | none => simp [hl, specPanic, bind, Except.bind, pure, Except.pure] at h
    | some a => simp [hl, bind, Except.bind, pure, Except.pure] at h; rw [h]
  simp only [Ty.sizeN] at hs ⊢
  cases hl : τ.layout T <;> simp [hl, LayoutStrategy.align?] at ha
  subst ha
  simp [sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, hl, LayoutStrategy.size?, LayoutStrategy.align?, unwrapOr]
  rfl

/-- **An array** from its elements' bytes. -/
theorem Reads.array {M : Machine BasicMemory} {τ : Ty} (hs : Szd τ) {cs : List Bytes} {ws : List (Val BasicMemory)}
    (h : List.Forall₂ (Reads M τ) cs ws) : Reads M (.Array τ cs.length) cs.flatten (.Tuple ws) := by
  have hlen := h.length_eq
  have hc : ∀ c ∈ cs, c.length = τ.sizeN := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact (h.get hi (hlen ▸ hi)).len
  have hes : ∀ msg, τ.expectSize msg = .ok τ.sizeN := by intro msg; simp only [Ty.expectSize, hs, unwrapOr]; rfl
  refine ⟨by rw [length_flatten_const _ cs hc, (sizeN_array τ _).2], ?_, ?_⟩
  · simp only [Ty.decode, hes]
    simp only [bind, Except.bind, Int.toNat_natCast, length_flatten_const _ cs hc, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have := mapM_zip_ok (fun i => τ.decode (subsliceWithLength cs.flatten (i * τ.sizeN) τ.sizeN)) (List.range cs.length) ws
      (by simpa using hlen) (by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        simp only [List.length_zip, List.length_range] at hi
        simp only [List.getElem_zip, List.getElem_range, subsliceWithLength]
        rw [flatten_slice _ cs hc i (by omega)]
        exact (h.get (i := i) (by omega) (by omega)).dec)
    simp only [this, pure, Except.pure, mapM_id_map_some, Option.map_some]
  · simp only [Machine.check_value, ← hlen, beq_self_eq_true, ensureElseUB, ite_true]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [forIn_ok]
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := (h.get (i := i) (by omega) hi).chk
    simp only [List.get_eq_getElem] at this
    simp only [this]

/-! ## Layout predicates taken apart -/

/-- A field of a struct, tuple or enum variant: its offset, its type, the layout predicate of its
value. -/
structure FV where
  off : Nat
  τ : Ty
  r : RepV

/-- The fields `fs`, each holding its value in the bytes `bs`; the footprints in order. -/
def FieldsV (A : List Allocation) : List FV → List Nat → Bytes → Prop
  | [], ids, _ => ids = []
  | f :: fs, ids, bs => ∃ i₁ i₂, ids = i₁ ++ i₂ ∧ f.r A i₁ ((bs.drop f.off).take f.τ.sizeN) ∧ FieldsV A fs i₂ bs

/-- **A struct or tuple** of `n` bytes with the fields `fs`. -/
def StructV (n : Nat) (fs : List FV) : RepV := fun A ids bs => bs.length = n ∧ FieldsV A fs ids bs

/-- **An enum value** of `n` bytes whose tag is the bytes `tb` at `off`, its variant's fields `fs`. -/
def VariantV (n off : Nat) (tb : Bytes) (fs : List FV) : RepV := fun A ids bs =>
  bs.length = n ∧ (bs.drop off).take tb.length = tb ∧ FieldsV A fs ids bs

/-- The predicate reads only its footprint. -/
def LocalV (r : RepV) : Prop :=
  ∀ A A' ids bs, (∀ k ∈ ids, A'[k]? = A[k]?) → r A ids bs → r A' ids bs

theorem LocalV.of_good {α : Type} {r : Rep α} (h : r.Good) (x : α) : LocalV (fun A => r A x) :=
  fun A A' ids bs hk hr => h.local_ A A' x ids bs hk hr

theorem FieldsV.local {A A' : List Allocation} : ∀ {fs : List FV} {ids : List Nat} {bs : Bytes},
    (∀ f ∈ fs, LocalV f.r) → (∀ k ∈ ids, A'[k]? = A[k]?) → FieldsV A fs ids bs → FieldsV A' fs ids bs
  | [], _, _, _, _, h => h
  | f :: fs, _, _, hf, hk, ⟨i₁, i₂, hids, h1, h2⟩ => by
    subst hids
    exact ⟨i₁, i₂, rfl, hf f List.mem_cons_self _ _ _ _ (fun k h => hk k (List.mem_append_left _ h)) h1,
      FieldsV.local (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (fun k h => hk k (List.mem_append_right _ h)) h2⟩

theorem StructV.local {n : Nat} {fs : List FV} (h : ∀ f ∈ fs, LocalV f.r) : LocalV (StructV n fs) :=
  fun _ _ _ _ hk hr => ⟨hr.1, FieldsV.local h hk hr.2⟩

theorem VariantV.local {n off : Nat} {tb : Bytes} {fs : List FV} (h : ∀ f ∈ fs, LocalV f.r) :
    LocalV (VariantV n off tb fs) :=
  fun _ _ _ _ hk hr => ⟨hr.1, hr.2.1, FieldsV.local h hk hr.2.2⟩

theorem forall₂_choose {α β : Type} {P : α → β → Prop} : ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) → ∃ bs, List.Forall₂ P l bs
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := forall₂_choose l fun a' h' => h a' (List.mem_cons_of_mem _ h')
    exact ⟨b :: bs, .cons hb hbs⟩

/-- Each field with its footprint. -/
theorem FieldsV.parts {A : List Allocation} : ∀ {fs : List FV} {ids : List Nat} {bs : Bytes}, FieldsV A fs ids bs →
    ∃ L : List (FV × List Nat), L.map (·.1) = fs ∧ ids = (L.map (·.2)).flatten ∧
      ∀ e ∈ L, e.1.r A e.2 ((bs.drop e.1.off).take e.1.τ.sizeN)
  | [], _, _, h => ⟨[], rfl, h, by simp⟩
  | f :: fs, _, _, ⟨i₁, i₂, hids, h1, h2⟩ => by
    obtain ⟨L, hL, hi, ha⟩ := FieldsV.parts h2
    exact ⟨(f, i₁) :: L, by simp [hL], by simp [hids, hi], by
      simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h1, ha⟩⟩

/-- Each element with its footprint and bytes. -/
theorem seq_parts {α : Type} {A : List Allocation} {e : Nat} {r : Rep α} : ∀ {xs : List α} {ids : List Nat} {bs : Bytes},
    Rep.seq e r A xs ids bs → ∃ L : List (α × List Nat × Bytes), L.map (·.1) = xs ∧ ids = (L.map (·.2.1)).flatten ∧
      bs = (L.map (·.2.2)).flatten ∧ ∀ p ∈ L, p.2.2.length = e ∧ r A p.1 p.2.1 p.2.2
  | [], _, _, h => ⟨[], rfl, h.1, h.2, by simp⟩
  | x :: xs, _, bs, ⟨hl, i₁, i₂, hids, h1, h2⟩ => by
    obtain ⟨L, hL, hi, hb, ha⟩ := seq_parts h2
    refine ⟨(x, i₁, bs.take e) :: L, by simp [hL], by simp [hids, hi], by simp [← hb], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨by simpa using hl, h1⟩, ha⟩

/-- The fields' values make the tuple's, the fields' bytes being read one by one. -/
theorem Reads.fields {M : Machine BasicMemory} {head : TupleHeadLayout} {bs : Bytes}
    (hbs : bs.length = head.head_size_and_align.1) {L : List (FV × List Nat)} {ws : List (Val BasicMemory)}
    (hs : ∀ e ∈ L, Szd e.1.τ)
    (h : List.Forall₂ (fun e w => Reads M e.1.τ ((bs.drop e.1.off).take e.1.τ.sizeN) w) L ws) :
    Reads M (.Tuple ((L.map (·.1)).map fun f => (f.off, f.τ)) head none) bs (.Tuple ws) := by
  have hlen := h.length_eq
  refine Reads.tuple (by simp [hlen]) hbs fun p hp => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip, List.length_map] at hi
  simp only [List.getElem_zip, List.getElem_map]
  exact ⟨hs _ (List.getElem_mem _), h.get (i := i) (by omega) (by omega)⟩

/-! ## Pointers: `Box`, `Vec`, references -/

/-- **A `Box`** (or a reference) to a live allocation of at least its size. -/
theorem Reads.ptr {M : Machine BasicMemory} {p : PtrType} {sz al : Nat} (hp : SafePtr p sz al) {k : Nat}
    {a : Int} {alloc : Allocation} (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (haddr : alloc.addr = a) (hsz : sz ≤ alloc.size) (hal : a % al = 0) (h0 : 0 < a)
    (h1 : a < 18446744073709551616) (hsz2 : sz < 9223372036854775808) :
    Reads M (.Ptr p) (ptrBytes k a) (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩) := by
  have hmk := hp.meta_kind
  refine ⟨?_, ?_, ?_⟩
  · simp [Ty.sizeN, Ty.layout, hmk, LayoutStrategy.size?, length_ptrBytes]; rfl
  · have hd := (decode_ptr_of_encode (encode_ptr_bytes (k := k) (by omega) h1)).1
    simp only [Ty.decode, decodePtr, PtrType.as_wide_pair, hmk, hd, bind, Except.bind]; rfl
  · have hc := check_optPtr_some M hp k a alloc hk hlive haddr hsz (by simp [Align.isAligned, hal]) h0 h1 hsz2
    have hc : M.check_value (.Tuple [.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩]) (.Tuple [(0, .Ptr p)] (headL 8 8) none) = .ok () := by
      simp only [Machine.check_value, optBoxVal, optPtrTy, findVariant] at hc
      simpa [Machine.check_value] using hc
    rw [Machine.check_value] at hc
    cases hcv : M.check_value (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩) (.Ptr p) with
    | ok u => rfl
    | error e =>
      simp [hcv, ensureElseUB, bind, Except.bind, pure, Except.pure] at hc

/-- **A `Vec`** from its header's bytes. -/
theorem Reads.vec {M : Machine BasicMemory} {p : ThinPointer BasicProvenance} {pb : Bytes} {cap n : Int}
    (hp : encode_ptr p = .ok pb) (hpl : pb.length = 8) (hc0 : 0 ≤ cap) (hc1 : cap < 18446744073709551616)
    (hn0 : 0 ≤ n) (hn1 : n < 18446744073709551616) : Reads M vecTy (vecHdr cap pb n) (vecVal p cap n) :=
  RoundTrips.reads roundTrips_vecTy (encode_vecVal hp hpl hc0 hc1 hn0 hn1)

/-- **Reading memory**: the value `w` at the start of a live, aligned allocation. -/
theorem Reads.read {M : Machine BasicMemory} {τ : Ty} {bs rest : Bytes} {w : Val BasicMemory} (h : Reads M τ bs w)
    {al : Nat} (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (o : Oracle) {k : Nat} {alloc : Allocation}
    (hk : M.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true) (hal : alloc.addr % al = 0)
    (hd : alloc.data = (bs ++ rest).toArray) : read M o ⟨alloc.addr, some (⟨k⟩, ())⟩ τ = .ok w :=
  read_of_decode_prefix M o k alloc τ _ _ w bs rest hsa hk hlive (by simp [Align.isAligned, hal]) hd h.len h.dec h.chk

/-! ## Placed values -/

/-- The cells `ss`, filled, are the allocations of `A` from `n` on (`CellsPlaced` without its side
conditions). -/
def CellsHere (ss : List CellSpec) (n : Nat) (addrs : List Int) (A : List Allocation) : Prop :=
  ∀ (c : Nat) (s : CellSpec) (a : Int), ss[c]? = some s → addrs[c]? = some a →
    A[n + c]? = some ⟨(encBytes s.cell.1 (s.val (cellPtrs n addrs))).toArray, a, cellAlign s.cell.1, s.cell.2, true, ()⟩

/-- The footprint `ids` lies in the `sz` allocations from `a` on, each once. -/
def InR (ids : List Nat) (a sz : Nat) : Prop := ids.Nodup ∧ ∀ k ∈ ids, a ≤ k ∧ k < a + sz

theorem InR.append {i₁ i₂ : List Nat} {a s₁ s₂ : Nat} (h₁ : InR i₁ a s₁) (h₂ : InR i₂ (a + s₁) s₂) :
    InR (i₁ ++ i₂) a (s₁ + s₂) := by
  refine ⟨List.nodup_append.mpr ⟨h₁.1, h₂.1, ?_⟩, ?_⟩
  · rintro x hx y hy rfl
    have := h₁.2 x hx; have := h₂.2 x hy; omega
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · have := h₁.2 k h; omega
    · have := h₂.2 k h; omega

theorem InR.cons {ids : List Nat} {a s : Nat} (h : InR ids (a + 1) s) : InR (a :: ids) a (1 + s) :=
  InR.append (i₁ := [a]) ⟨by simp, by simp⟩ h

/-- **The value `w` of type `τ`, placed**: its heap parts are the cells `lo … lo + sz - 1` of `ss`,
which are at `addrs`, allocations from `n` on. It encodes to its size and is well-formed, and where
the cells are filled its encoding satisfies `r`, whose footprint is in those cells. -/
def PlacedAt (ss : List CellSpec) (n : Nat) (addrs : List Int) (τ : Ty) (w : Val BasicMemory) (lo sz : Nat)
    (r : RepV) : Prop :=
  ∃ bs, τ.encode (P := BasicProvenance) w = .ok bs ∧ bs.length = τ.sizeN ∧
    (∀ M : Machine BasicMemory, CellsIn M n ss addrs → M.check_value w τ = .ok ()) ∧
    ∀ A, CellsHere ss n addrs A → ∃ ids, r A ids bs ∧ InR ids (n + lo) sz

theorem PlacedAt.congr {ss : List CellSpec} {n : Nat} {addrs : List Int} {τ : Ty} {w : Val BasicMemory} {lo sz : Nat}
    {r r' : RepV} (h : PlacedAt ss n addrs τ w lo sz r) (hr : ∀ A ids bs, r A ids bs → r' A ids bs) :
    PlacedAt ss n addrs τ w lo sz r' := by
  obtain ⟨bs, h1, h2, h3, h4⟩ := h
  exact ⟨bs, h1, h2, h3, fun A hA => let ⟨ids, hi, hn⟩ := h4 A hA; ⟨ids, hr _ _ _ hi, hn⟩⟩

theorem placedAt_int {ss : List CellSpec} {n : Nat} {addrs : List Int} {lo : Nat} {it : IntType} {x : Int}
    (h : it.can_represent x = true) : PlacedAt ss n addrs (.Int it) (.Int x) lo 0 (fun A => Rep.int it A x) := by
  obtain ⟨-, bs, he, hl⟩ := valueOk_int default it x h
  exact ⟨bs, he, by rw [hl, cellSize_int]; rfl, fun M _ => (valueOk_int M it x h).1,
    fun A _ => ⟨[], ⟨rfl, by simpa only [Ty.encode] using he⟩, by simp, by simp⟩⟩

theorem placedAt_bool {ss : List CellSpec} {n : Nat} {addrs : List Int} {lo : Nat} (b : Bool) :
    PlacedAt ss n addrs .Bool (.Bool b) lo 0 (fun A => Rep.bool A b) :=
  ⟨[.Init (if b then 1 else 0) none], by simp [Ty.encode]; rfl, rfl, fun M _ => (valueOk_bool M b).1,
    fun A _ => ⟨[], ⟨rfl, rfl⟩, by simp, by simp⟩⟩

/-- One of several values placed one after the other: its type, value, number of cells and layout
predicate. -/
structure PPart where
  τ : Ty
  w : Val BasicMemory
  sz : Nat
  r : RepV

/-- The number of cells of the parts. -/
def PPart.total (ps : List PPart) : Nat := (ps.map (·.sz)).sum

/-- The parts `ps`, placed in consecutive cells from `lo` on. -/
def PlacedL (ss : List CellSpec) (n : Nat) (addrs : List Int) : List PPart → Nat → Prop
  | [], _ => True
  | p :: ps, lo => PlacedAt ss n addrs p.τ p.w lo p.sz p.r ∧ PlacedL ss n addrs ps (lo + p.sz)

section
variable {ss : List CellSpec} {n : Nat} {addrs : List Int}

theorem PlacedL.enc : ∀ {ps : List PPart} {lo : Nat}, PlacedL ss n addrs ps lo → ∀ p ∈ ps,
    (∃ e, p.τ.encode p.w = .ok e ∧ e.length = p.τ.sizeN) ∧
    ∀ M : Machine BasicMemory, CellsIn M n ss addrs → M.check_value p.w p.τ = .ok ()
  | q :: ps, lo, ⟨⟨e, h1, h2, h3, _⟩, h⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨e, h1, h2⟩, h3⟩
    · exact PlacedL.enc h p hp

/-- Bytes holding the parts' encodings at their offsets satisfy the parts' layout predicates. -/
theorem PlacedL.fields {A : List Allocation} (hA : CellsHere ss n addrs A) {bs : Bytes} :
    ∀ {fs : List (Nat × PPart)} {lo : Nat}, PlacedL ss n addrs (fs.map (·.2)) lo →
    (∀ f ∈ fs, ∃ e, f.2.τ.encode f.2.w = .ok e ∧ (bs.drop f.1).take f.2.τ.sizeN = e) →
    ∃ ids, FieldsV A (fs.map fun f => ⟨f.1, f.2.τ, f.2.r⟩) ids bs ∧ InR ids (n + lo) (PPart.total (fs.map (·.2)))
  | [], lo, _, _ => ⟨[], rfl, by simp, by simp⟩
  | f :: fs, lo, ⟨⟨e, h1, _, _, h4⟩, h⟩, he => by
    obtain ⟨i₁, hr, hi₁⟩ := h4 A hA
    obtain ⟨i₂, hf, hi₂⟩ := PlacedL.fields hA h fun g hg => he g (List.mem_cons_of_mem _ hg)
    obtain ⟨e', he', hs⟩ := he f List.mem_cons_self
    rw [h1] at he'; cases he'
    refine ⟨i₁ ++ i₂, ⟨i₁, i₂, rfl, by rw [hs]; exact hr, hf⟩, ?_⟩
    exact InR.append hi₁ (by rw [Nat.add_assoc]; exact hi₂)

/-- The fields are within `n` bytes and do not overlap (per type: `decide`). -/
def FieldsOk (n : Nat) (fs : List (Offset × Ty)) : Prop :=
  (∀ f ∈ fs, f.1 + f.2.sizeN ≤ n) ∧ fs.Pairwise Disj

instance (n : Nat) (fs : List (Offset × Ty)) : Decidable (FieldsOk n fs) := by unfold FieldsOk; infer_instance

theorem zip_map_map {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) : (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **A struct or tuple**, its fields placed one after the other. -/
theorem placedAt_tuple {fs : List (Nat × PPart)} {lo : Nat} (h : PlacedL ss n addrs (fs.map (·.2)) lo)
    {head : TupleHeadLayout} (hok : FieldsOk head.head_size_and_align.1 (fs.map fun f => (f.1, f.2.τ))) :
    PlacedAt ss n addrs (.Tuple (fs.map fun f => (f.1, f.2.τ)) head none) (.Tuple (fs.map (·.2.w))) lo
      (PPart.total (fs.map (·.2))) (StructV head.head_size_and_align.1 (fs.map fun f => ⟨f.1, f.2.τ, f.2.r⟩)) := by
  have hen := h.enc
  have hz := zip_map_map fs (fun f => ((f.1, f.2.τ) : Offset × Ty)) (fun f => f.2.w)
  obtain ⟨bs, he, hbl, hall⟩ := encode_tuple_ok (fs.map fun f => (f.1, f.2.τ)) head (fs.map (·.2.w)) (by simp)
    (by
      rw [hz]; intro p hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      exact ⟨hok.1 _ (List.mem_map_of_mem hf), (hen f.2 (List.mem_map_of_mem hf)).1⟩) hok.2
  rw [hz] at hall
  refine ⟨bs, he, by rw [sizeN_tuple]; exact hbl, fun M hM => ?_, fun A hA => ?_⟩
  · refine check_tuple_of M _ _ _ (by simp) ?_
    rw [hz]; intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    exact (hen f.2 (List.mem_map_of_mem hf)).2 M hM
  · obtain ⟨ids, hf, hi⟩ := h.fields hA (bs := bs) fun f hf => hall _ (List.mem_map_of_mem hf)
    exact ⟨ids, ⟨hbl, hf⟩, hi⟩

/-- **An enum value whose variant writes no tag** (a niche's dataful variant): the variant's data. -/
theorem placedAt_niche {variants : List (Int × Variant)} {dty : IntType} {dc : Discriminator} {sz : Nat} {al : Align}
    {d : Int} {τd : Ty} (hv : variantAt? variants d = some (.mk τd [])) (hsz : τd.sizeN = sz) {w : Val BasicMemory}
    {lo c : Nat} {r : RepV} (h : PlacedAt ss n addrs τd w lo c r) :
    PlacedAt ss n addrs (.Enum variants dty dc sz al) (.Variant d w) lo c r := by
  obtain ⟨bs, h1, h2, h3, h4⟩ := h
  obtain ⟨p, hv'⟩ : ∃ p, findVariant variants d = some ⟨.mk τd [], p⟩ := by
    simp only [variantAt?] at hv
    cases hf : findVariant variants d with
    | none => simp [hf] at hv
    | some x => obtain ⟨v, p⟩ := x; simp only [hf, Option.map_some, Option.some.injEq] at hv; subst hv; exact ⟨p, rfl⟩
  refine ⟨bs, ?_, by rw [h2, hsz]; rfl, fun M hM => ?_, h4⟩
  · simp only [Ty.encode]
    split
    · next heq => rw [hv'] at heq; cases heq; simp only [h1]; simp [encode_discriminant]
    · next heq => rw [hv'] at heq; cases heq
  · simp only [Machine.check_value, hv']; exact h3 M hM

/-- **An enum value with its tag** `t` (of type `it`, at `off`), its variant's fields placed one
after the other. -/
theorem placedAt_tagged {variants : List (Int × Variant)} {dty it : IntType} {dc : Discriminator} {sz off : Nat} {al : Align}
    {d t : Int} {head : TupleHeadLayout} {tb : Bytes} {fs : List (Nat × PPart)} {lo : Nat}
    (hv : variantAt? variants d = some (.mk (.Tuple (fs.map fun f => (f.1, f.2.τ)) head none) [(off, (it, t))]))
    (hsz : head.head_size_and_align.1 = sz) (htb : encodeInt it t = .ok tb)
    (h : PlacedL ss n addrs (fs.map (·.2)) lo)
    (hok : FieldsOk sz ((off, .Int it) :: fs.map fun f => (f.1, f.2.τ))) :
    PlacedAt ss n addrs (.Enum variants dty dc sz al) (.Variant d (.Tuple (fs.map (·.2.w)))) lo
      (PPart.total (fs.map (·.2))) (VariantV sz off tb (fs.map fun f => ⟨f.1, f.2.τ, f.2.r⟩)) := by
  subst hsz
  have hen := h.enc
  have htl : tb.length = it.size := encodeInt_length htb
  have hto := hok.1 _ List.mem_cons_self
  rw [sizeN_int] at hto
  have hdis := List.pairwise_cons.mp hok.2
  have hz := zip_map_map fs (fun f => ((f.1, f.2.τ) : Offset × Ty)) (fun f => f.2.w)
  obtain ⟨bs, he, hbl, hall⟩ := encode_tuple_ok (fs.map fun f => (f.1, f.2.τ)) head (fs.map (·.2.w)) (by simp)
    (by
      rw [hz]; intro p hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      exact ⟨hok.1 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)), (hen f.2 (List.mem_map_of_mem hf)).1⟩) hdis.2
  rw [hz] at hall
  have hfit : off + tb.length ≤ bs.length := by rw [htl, hbl]; exact hto
  obtain ⟨p, hv'⟩ : ∃ p, findVariant variants d =
      some ⟨.mk (.Tuple (fs.map fun f => (f.1, f.2.τ)) head none) [(off, (it, t))], p⟩ := by
    simp only [variantAt?] at hv
    cases hf : findVariant variants d with
    | none => simp [hf] at hv
    | some x => obtain ⟨v, p⟩ := x; simp only [hf, Option.map_some, Option.some.injEq] at hv; subst hv; exact ⟨p, rfl⟩
  have hl' := length_writeSubsliceAtIndex bs tb off hfit
  refine ⟨writeSubsliceAtIndex bs off tb, ?_, by rw [hl', hbl]; rfl, fun M hM => ?_, fun A hA => ?_⟩
  · rw [Ty.encode]
    split
    · next heq =>
      rw [hv'] at heq; cases heq
      simp only [he]; simp [encode_discriminant, htb, liftResult]
    · next heq => rw [hv'] at heq; cases heq
  · rw [Machine.check_value]
    split
    · next heq =>
      rw [hv'] at heq; cases heq
      refine check_tuple_of M _ _ _ (by simp) ?_
      rw [hz]; intro p hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      exact (hen f.2 (List.mem_map_of_mem hf)).2 M hM
    · next heq => rw [hv'] at heq; cases heq
  · obtain ⟨ids, hf, hi⟩ := h.fields hA (bs := writeSubsliceAtIndex bs off tb) fun f hf => by
      obtain ⟨e, he1, he2⟩ := hall _ (List.mem_map_of_mem hf)
      refine ⟨e, he1, ?_⟩
      have hd := hdis.1 _ (List.mem_map_of_mem hf)
      simp only [Disj, sizeN_int] at hd
      have := subslice_write_disjoint bs tb off f.1 f.2.τ.sizeN hfit (by rw [htl]; exact hd.symm)
      simp only [subsliceWithLength] at this he2
      rw [this]; exact he2
    have hts := subslice_write_self bs tb off hfit
    exact ⟨ids, ⟨by rw [hl', hbl], hts, hf⟩, hi⟩

/-! ### Arrays, `Vec`, `Box` -/

/-- A layout predicate as the `Rep` of itself: `Rep.seq e evalR`, `Rep.vec e al evalR` and
`Rep.box e al evalR` of layout predicates (`seq_evalR`, `vec_evalR`). -/
def evalR : Rep RepV := fun A r ids bs => r A ids bs

theorem seq_evalR {α : Type} {e : Nat} {r : Rep α} {A : List Allocation} : ∀ {xs : List α} {ids : List Nat} {bs : Bytes},
    Rep.seq e evalR A (xs.map fun x A => r A x) ids bs ↔ Rep.seq e r A xs ids bs
  | [], _, _ => Iff.rfl
  | x :: xs, ids, bs => by
    simp only [List.map_cons, Rep.seq, seq_evalR (xs := xs), evalR]

theorem vec_evalR {α : Type} {e al : Nat} {r : Rep α} {A : List Allocation} {xs : List α} {ids : List Nat} {bs : Bytes} :
    Rep.vec e al evalR A (xs.map fun x A => r A x) ids bs ↔ Rep.vec e al r A xs ids bs := by
  simp only [Rep.vec, seq_evalR, List.map_eq_nil_iff, List.length_map]

theorem forall₂_mapM {α β ε : Type} (F : α → Except ε β) {l : List α} {bs : List β}
    (h : List.Forall₂ (fun a b => F a = .ok b) l bs) : l.mapM F = .ok bs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.mapM_cons, h, ih]; rfl

theorem encode_array_ok {τ : Ty} (hs : Szd τ) : ∀ {ws : List (Val BasicMemory)} {cs : List Bytes},
    List.Forall₂ (fun w c => τ.encode (P := BasicProvenance) w = .ok c ∧ c.length = τ.sizeN) ws cs →
    (Ty.Array τ ws.length).encode (.Tuple ws) = .ok cs.flatten := by
  intro ws cs h
  have hes : ∀ msg, τ.expectSize msg = .ok τ.sizeN := by intro msg; simp only [Ty.expectSize, hs, unwrapOr]; rfl
  simp only [Ty.encode, bne_self_eq_false, Bool.false_eq_true, ite_false, hes]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [forall₂_mapM _ (h.imp fun w c hc => ?_)]
  simp only [hc.1, hc.2, bne_self_eq_false, Bool.false_eq_true, ite_false]

/-- The encodings of the parts (all of type `τ`), one after the other. -/
theorem PlacedL.seq {τ : Ty} : ∀ {ps : List PPart} {lo : Nat}, (∀ p ∈ ps, p.τ = τ) → PlacedL ss n addrs ps lo →
    ∃ cs : List Bytes, List.Forall₂ (fun w c => τ.encode (P := BasicProvenance) w = .ok c ∧ c.length = τ.sizeN) (ps.map (·.w)) cs ∧
      ∀ A, CellsHere ss n addrs A → ∃ ids, Rep.seq τ.sizeN evalR A (ps.map (·.r)) ids cs.flatten ∧ InR ids (n + lo) (PPart.total ps)
  | [], _, _, _ => ⟨[], .nil, fun _ _ => ⟨[], ⟨rfl, rfl⟩, by simp, by simp⟩⟩
  | p :: ps, lo, hτ, ⟨⟨e, h1, h2, _, h4⟩, h⟩ => by
    obtain ⟨cs, hcs, hr⟩ := PlacedL.seq (fun q hq => hτ q (List.mem_cons_of_mem _ hq)) h
    have hp := hτ p List.mem_cons_self
    rw [hp] at h1 h2
    refine ⟨e :: cs, .cons ⟨h1, h2⟩ hcs, fun A hA => ?_⟩
    obtain ⟨i₁, hr₁, hi₁⟩ := h4 A hA
    obtain ⟨i₂, hr₂, hi₂⟩ := hr A hA
    refine ⟨i₁ ++ i₂, ?_, InR.append hi₁ (by rw [Nat.add_assoc]; exact hi₂)⟩
    simp only [List.map_cons, Rep.seq, List.flatten_cons, List.length_append, ← h2, List.take_left, List.drop_left]
    exact ⟨Nat.le_add_right _ _, i₁, i₂, rfl, hr₁, by rw [h2]; exact hr₂⟩

/-- **An array**, its elements placed one after the other. -/
theorem placedAt_array {τ : Ty} (hs : Szd τ) {ps : List PPart} {lo : Nat} (hτ : ∀ p ∈ ps, p.τ = τ)
    (h : PlacedL ss n addrs ps lo) :
    PlacedAt ss n addrs (.Array τ ps.length) (.Tuple (ps.map (·.w))) lo (PPart.total ps)
      (fun A => Rep.seq τ.sizeN evalR A (ps.map (·.r))) := by
  obtain ⟨cs, hcs, hr⟩ := h.seq hτ
  have hlen := hcs.length_eq
  have he := encode_array_ok hs hcs
  simp only [List.length_map] at he hlen
  refine ⟨cs.flatten, he, ?_, fun M hM => ?_, hr⟩
  · rw [(sizeN_array τ _).2, length_flatten_const τ.sizeN cs, hlen]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact (hcs.get (i := i) (by simpa [hlen] using hi) hi).2
  · simp only [Machine.check_value, List.length_map, beq_self_eq_true, ensureElseUB, ite_true]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [forIn_ok]
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    have := (h.enc p hp).2 M hM
    rw [hτ p hp] at this
    simp only [this]

/-- A placed value's cell can hold it. -/
theorem valOk_of {ty : Ty} {f : List (ThinPointer BasicProvenance) → Val BasicMemory} {al : Nat}
    (hsa : sizeAlign ty = .ok (ty.sizeN, al))
    (h : ∀ n addrs, AddrsOk ss addrs → ∃ lo sz r, PlacedAt ss n addrs ty (f (cellPtrs n addrs)) lo sz r) : ValOk ss ty f := by
  intro n addrs ha
  obtain ⟨lo, sz, r, bs, h1, h2, h3, -⟩ := h n addrs ha
  exact ⟨⟨bs, h1, by rw [h2]; simp [cellSize, hsa]⟩, h3⟩

theorem cellSize_of {ty : Ty} {al : Nat} (hsa : sizeAlign ty = .ok (ty.sizeN, al)) :
    cellSize ty = ty.sizeN ∧ cellAlign ty = al := by simp [cellSize, cellAlign, hsa]

/-- What the cell `lo` (type `ty`, holding `w` placed from `lo + 1` on) gives: its address, and its
allocation's bytes. -/
theorem cell_facts {kind : AllocationKind} {ty : Ty} {f : List (ThinPointer BasicProvenance) → Val BasicMemory} {al lo sz : Nat}
    {r : RepV} (ha : AddrsOk ss addrs) (hc : ss[lo]? = some (.any kind ty f)) (hsa : sizeAlign ty = .ok (ty.sizeN, al))
    (h : PlacedAt ss n addrs ty (f (cellPtrs n addrs)) (lo + 1) sz r) :
    ∃ a bs, (cellPtrs n addrs).getD lo default = ⟨a, some (⟨n + lo⟩, ())⟩ ∧ 0 < a ∧ a % al = 0 ∧
      a + ty.sizeN < 18446744073709551616 ∧ bs.length = ty.sizeN ∧
      (∀ M : Machine BasicMemory, CellsIn M n ss addrs → ∃ alloc, M.mem.memory.allocations.arr[n + lo]? = some alloc ∧
        alloc.live = true ∧ alloc.addr = a ∧ ty.sizeN ≤ alloc.size) ∧
      ∀ A, CellsHere ss n addrs A → A[n + lo]? = some ⟨bs.toArray, a, al, kind, true, ()⟩ ∧
        ∃ ids, r A ids bs ∧ InR ids (n + lo + 1) sz := by
  obtain ⟨bs, h1, h2, h3, h4⟩ := h
  obtain ⟨hcs, hca⟩ := cellSize_of hsa
  have hlt : lo < addrs.length := by rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1
  have hga := List.getElem?_eq_getElem hlt
  have hfit := ha.2 lo _ _ hc hga
  simp only [CellSpec.cell, hcs, hca] at hfit
  have hl := addrFit_lt hfit
  refine ⟨addrs[lo], bs, cellPtrs_getD n addrs lo _ hga, hl.1, by simpa [Align.isAligned] using hfit.2.1, by simpa using hl.2, h2,
    fun M hM => ?_, fun A hA => ⟨?_, ?_⟩⟩
  · obtain ⟨alloc, g1, g2, g3, g4⟩ := hM lo _ _ hc hga
    simp only [CellSpec.cell, hcs] at g4
    exact ⟨alloc, g1, g2, g3, g4⟩
  · have := hA lo _ _ hc hga
    simpa only [CellSpec.cell, CellSpec.val, hca, encBytes, h1] using this
  · simpa only [Nat.add_assoc] using h4 A hA

/-- **A `Box`**: its target, placed after the cell that holds it. -/
theorem placedAt_box {p : PtrType} {τ : Ty} {al : Nat} (hp : SafePtr p τ.sizeN al) (hsa : sizeAlign τ = .ok (τ.sizeN, al))
    (hsz : τ.sizeN < 9223372036854775808) {f : List (ThinPointer BasicProvenance) → Val BasicMemory} {lo sz : Nat} {r : RepV}
    (ha : AddrsOk ss addrs) (hc : ss[lo]? = some (.any .Heap τ f)) (h : PlacedAt ss n addrs τ (f (cellPtrs n addrs)) (lo + 1) sz r) :
    PlacedAt ss n addrs (.Ptr p) (.Ptr ⟨(cellPtrs n addrs).getD lo default, none⟩) lo (1 + sz)
      (fun A => Rep.box τ.sizeN al evalR A r) := by
  obtain ⟨a, bs, hpt, h0, hal, hlt, hbl, hM, hA⟩ := cell_facts ha hc hsa h
  have hlt' : a < 18446744073709551616 := Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hlt
  rw [hpt]
  refine ⟨ptrBytes (n + lo) a, ?_, ?_, fun M h => ?_, fun A h => ?_⟩
  · simp [Ty.encode, encodePtr, PtrType.as_wide_pair, hp.meta_kind, encode_ptr_bytes (k := n + lo) (Int.le_of_lt h0) (by omega)]
  · simp [Ty.sizeN, Ty.layout, hp.meta_kind, LayoutStrategy.size?, length_ptrBytes]; rfl
  · obtain ⟨alloc, g1, g2, g3, g4⟩ := hM M h
    exact (Reads.ptr hp g1 g2 g3 g4 hal h0 (by omega) hsz).chk
  · obtain ⟨g1, ids, g2, g3⟩ := hA A h
    exact ⟨(n + lo) :: ids, ⟨n + lo, a, bs, ids, rfl, rfl, g1, hal, h0, hlt, hbl, g2⟩, InR.cons g3⟩

/-- **A `Vec`**, its elements placed after the cell of its buffer. -/
theorem placedAt_vec {τ : Ty} {al : Nat} (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (h0 : 0 < τ.sizeN)
    {f : List (ThinPointer BasicProvenance) → Val BasicMemory} {lo : Nat} {ps : List PPart} (hne : ps ≠ [])
    (hsz : τ.sizeN * ps.length ≤ 9223372036854775807) (hτ : ∀ p ∈ ps, p.τ = τ)
    (ha : AddrsOk ss addrs) (hc : ss[lo]? = some (.any .Heap (.Array τ ps.length) f))
    (hf : f (cellPtrs n addrs) = .Tuple (ps.map (·.w))) (h : PlacedL ss n addrs ps (lo + 1)) :
    PlacedAt ss n addrs vecTy (vecVal ((cellPtrs n addrs).getD lo default) ps.length ps.length) lo (1 + PPart.total ps)
      (fun A => Rep.vec τ.sizeN al evalR A (ps.map (·.r))) := by
  have hs := szd_of hsa
  have hsa' := sizeAlign_array hsa ps.length
  have hP := placedAt_array hs hτ h
  rw [← hf] at hP
  obtain ⟨a, bs, hpt, ha0, hal, hlt, hbl, hM, hA⟩ := cell_facts ha hc hsa' hP
  rw [(sizeN_array τ _).2] at hlt hbl
  have hlt' : a < 18446744073709551616 := Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hlt
  rw [hpt]
  have hle : ps.length ≤ τ.sizeN * ps.length := Nat.le_mul_of_pos_left _ h0
  have hR : ∀ M, Reads M vecTy (vecHdr ps.length (ptrBytes (n + lo) a) ps.length) (vecVal ⟨a, some (⟨n + lo⟩, ())⟩ ps.length ps.length) :=
    fun M => Reads.vec (encode_ptr_bytes (Int.le_of_lt ha0) hlt') rfl (by omega) (by omega) (by omega) (by omega)
  refine ⟨_, encode_vecVal (encode_ptr_bytes (k := n + lo) (Int.le_of_lt ha0) hlt') rfl (by omega) (by omega) (by omega) (by omega),
    (hR default).len, fun M _ => (hR M).chk, fun A h => ?_⟩
  obtain ⟨g1, ids, g2, g3⟩ := hA A h
  refine ⟨(n + lo) :: ids, .inr ⟨ps.length, n + lo, a, bs, ids, ?_, by simp, hsz, rfl, by simp, g1, hal, ha0, by rw [hbl]; exact_mod_cast hlt,
    hbl, ?_⟩, InR.cons g3⟩
  · exact List.length_pos_of_ne_nil hne
  · rw [List.length_map, List.take_of_length_le (Nat.le_of_eq hbl)]; exact g2

/-- An empty `Vec`, never allocated. -/
theorem placedAt_vec_nil {e al : Nat} (hal : al < 18446744073709551616) {lo : Nat} {α : Type} {r : Rep α} :
    PlacedAt ss n addrs vecTy (vecVal ⟨al, none⟩ 0 0) lo 0 (fun A => Rep.vec e al r A []) := by
  have hR : ∀ M, Reads M vecTy (vecHdr 0 (u64Bytes al).toList 0) (vecVal ⟨al, none⟩ 0 0) :=
    fun M => Reads.vec (encode_ptr_none (by omega) (by omega)) rfl (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, encode_vecVal (encode_ptr_none (by omega) (by omega)) rfl (by decide) (by decide) (by decide) (by decide),
    (hR default).len, fun M _ => (hR M).chk, fun A _ => ⟨[], .inl ⟨rfl, rfl, rfl⟩, by simp, by simp⟩⟩

/-- **A slice reference** to the whole array in cell `c` is placeable. -/
theorem valOk_slicePtr {c k : Nat} {τ : Ty} {al : Nat} {kind : AllocationKind} {f : List (ThinPointer BasicProvenance) → Val BasicMemory}
    (hc : ss[c]? = some (.any kind (.Array τ k) f)) (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (h0 : 0 < τ.sizeN)
    (hsz : τ.sizeN * k ≤ 9223372036854775807) {mu : Mutability} {pt : PointeeInfo}
    (hl : pt.layout = .Slice τ.sizeN al) (hinh : pt.inhabited = true) :
    ValOk ss (.Ptr (.Ref mu pt)) (fun ps => .Ptr ⟨ps.getD c default, some (.ElementCount k)⟩) := by
  intro n addrs ha
  obtain ⟨hcs, hca⟩ := cellSize_of (sizeAlign_array hsa k)
  rw [(sizeN_array τ _).2] at hcs
  have hlt : c < addrs.length := by rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1
  have hga := List.getElem?_eq_getElem hlt
  have hfit := ha.2 c _ _ hc hga
  simp only [CellSpec.cell, hcs, hca] at hfit
  have hle : k ≤ τ.sizeN * k := Nat.le_mul_of_pos_left _ h0
  have hn : (IntType.usize_ty T).can_represent k = true := by
    simp only [IntType.can_represent, IntType.usize_ty, Int.inBounds_eq_fast, Int.inBoundsFast,
      Size.pow2Bits_eq, T, x86_64, Size.bits]
    simp only [Nat.reduceMul, Int.reducePow, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hv : Int.inBounds ((τ.sizeN : Int) * k) .Signed T.PTR_SIZE = true := by
    have := valid_size_of_lt (n := τ.sizeN * k) (by omega)
    simpa [Target.valid_size] using this
  have key : ∀ (M : Machine BasicMemory) (alloc : Allocation), M.mem.memory.allocations.arr[n + c]? = some alloc →
      alloc.live = true → alloc.addr = addrs[c] → τ.sizeN * k ≤ alloc.size → _ := fun M alloc g1 g2 g3 g4 =>
    valueOk_slicePtr M mu pt τ.sizeN al hl hinh (n + c) alloc g1 g2 k g4 (by rw [g3]; simpa using hfit) hv hn
  simp only [cellPtrs_getD n addrs c _ hga]
  refine ⟨?_, fun M hM => ?_⟩
  · have := key (soloMachine default default default default (List.replicate (n + c) ⟨#[], 0, 1, .Stack, false, ()⟩ ++
      [⟨Array.replicate (τ.sizeN * k) .Uninit, addrs[c], al, .Heap, true, ()⟩]) [] [] "" 0)
      ⟨Array.replicate (τ.sizeN * k) .Uninit, addrs[c], al, .Heap, true, ()⟩
      (by rw [soloMachine_arr, List.getElem?_append_right (by simp)]; simp) rfl rfl (by simp [Allocation.size])
    exact this.2
  · obtain ⟨alloc, g1, g2, g3, g4⟩ := hM c _ _ hc hga
    simp only [CellSpec.cell, hcs] at g4
    rw [← g3]
    exact (key M alloc g1 g2 g3 g4).1

/-! ### References and slices -/

/-- **A reference** to a cell holding a placed value (the caller's local). -/
theorem placedAt_ref {p : PtrType} {τ : Ty} {al : Nat} {kind : AllocationKind} (hp : SafePtr p τ.sizeN al) (hsa : sizeAlign τ = .ok (τ.sizeN, al))
    (hsz : τ.sizeN < 9223372036854775808) {f : List (ThinPointer BasicProvenance) → Val BasicMemory} {lo sz : Nat} {r : RepV}
    (ha : AddrsOk ss addrs) (hc : ss[lo]? = some (.any kind τ f)) (h : PlacedAt ss n addrs τ (f (cellPtrs n addrs)) (lo + 1) sz r) :
    PlacedAt ss n addrs (.Ptr p) (.Ptr ⟨(cellPtrs n addrs).getD lo default, none⟩) lo (1 + sz)
      (fun A => Rep.ref τ.sizeN al evalR A r) := by
  obtain ⟨a, bs, hpt, h0, hal, hlt, hbl, hM, hA⟩ := cell_facts ha hc hsa h
  have hlt' : a < 18446744073709551616 := Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hlt
  rw [hpt]
  refine ⟨ptrBytes (n + lo) a, ?_, ?_, fun M h => ?_, fun A h => ?_⟩
  · simp [Ty.encode, encodePtr, PtrType.as_wide_pair, hp.meta_kind, encode_ptr_bytes (k := n + lo) (Int.le_of_lt h0) (by omega)]
  · simp [Ty.sizeN, Ty.layout, hp.meta_kind, LayoutStrategy.size?, length_ptrBytes]; rfl
  · obtain ⟨alloc, g1, g2, g3, g4⟩ := hM M h
    exact (Reads.ptr hp g1 g2 g3 g4 hal h0 (by omega) hsz).chk
  · obtain ⟨g1, ids, g2, g3⟩ := hA A h
    refine ⟨(n + lo) :: ids, ⟨n + lo, a, 0, bs, al, kind, ids, rfl, by simp, g1, by simpa using hal, h0, by rw [hbl]; exact hlt, by omega, ?_⟩, InR.cons g3⟩
    simpa [evalR, ← hbl] using g2

/-- The encoding of a slice reference: the pointer, then the length. -/
theorem encode_slicePtr {mu : Mutability} {pt : PointeeInfo} {es al : Nat} (hl : pt.layout = .Slice es al) {k : Nat} {a : Int} {m : Nat}
    (h0 : 0 ≤ a) (h1 : a < 18446744073709551616) (hm : m < 18446744073709551616) :
    (Ty.Ptr (.Ref mu pt)).encode (P := BasicProvenance) (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, some (.ElementCount m)⟩) =
      .ok (ptrBytes k a ++ (u64Bytes m).toList) := by
  have hmb : encodeInt (P := BasicProvenance) (IntType.usize_ty T) m = .ok (u64Bytes m).toList :=
    encodeInt_u64 (by omega) (by omega)
  have e1 : (u64Bytes (m : Int)).toList.length = 8 := rfl
  have e2 : (ptrBytes k a).length = 8 := rfl
  simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, hl, LayoutStrategy.meta_kind,
    PointerMetaKind.encode_as_value, encode_ptr_bytes (k := k) h0 h1, hmb, PointerMetaKind.ty]
  rfl

/-- **A slice reference** to a whole array cell. -/
theorem placedAt_slice {c k : Nat} {τ : Ty} {al : Nat} {kind : AllocationKind} {f : List (ThinPointer BasicProvenance) → Val BasicMemory}
    (ha : AddrsOk ss addrs) (hc : ss[c]? = some (.any kind (.Array τ k) f)) (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (h0 : 0 < τ.sizeN)
    (hsz : τ.sizeN * k ≤ 9223372036854775807) {mu : Mutability} {pt : PointeeInfo}
    (hl : pt.layout = .Slice τ.sizeN al) (hinh : pt.inhabited = true) {sz : Nat} {rs : List RepV} (hk : rs.length = k)
    (h : PlacedAt ss n addrs (.Array τ k) (f (cellPtrs n addrs)) (c + 1) sz (fun A => Rep.seq τ.sizeN evalR A rs)) :
    PlacedAt ss n addrs (.Ptr (.Ref mu pt)) (.Ptr ⟨(cellPtrs n addrs).getD c default, some (.ElementCount k)⟩) c (1 + sz)
      (fun A => Rep.slice τ.sizeN al evalR A rs) := by
  obtain ⟨⟨bs', he, hl'⟩, hM⟩ := valOk_slicePtr hc hsa h0 hsz (mu := mu) hl hinh n addrs ha
  obtain ⟨a, bs, hpt, ha0, hal, hlt, hbl, -, hA⟩ := cell_facts ha hc (sizeAlign_array hsa k) h
  rw [(sizeN_array τ _).2] at hlt hbl
  have hlt' : a < 18446744073709551616 := Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hlt
  have hle : k ≤ τ.sizeN * k := Nat.le_mul_of_pos_left _ h0
  simp only [hpt] at he hM ⊢
  have he' := encode_slicePtr (mu := mu) hl (k := n + c) (m := k) (Int.le_of_lt ha0) hlt' (by omega)
  refine ⟨_, he', ?_, hM, fun A h => ?_⟩
  · rw [he'] at he; cases he
    have hpm : (PtrType.Ref mu pt).meta_kind = .ElementCount := by simp [PtrType.meta_kind, hl, LayoutStrategy.meta_kind]
    simp [Ty.sizeN, Ty.layout, hpm, LayoutStrategy.size?, length_ptrBytes, u64Bytes]; rfl
  · obtain ⟨g1, ids, g2, g3⟩ := hA A h
    refine ⟨(n + c) :: ids, .inr ⟨n + c, a, 0, bs, al, kind, ids, rfl, by simp [hk], g1, by simpa using hal, ha0, by rw [hbl]; exact_mod_cast hlt,
      by rw [hbl, hk]; simp, ?_⟩, InR.cons g3⟩
    rw [hk, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hbl)]; exact g2

end

/-! ## Predicates that read only their footprint -/

/-- **The predicate reads only its footprint, and its footprint is allocated** (`Rep.Good` of one value). -/
structure GoodV (r : RepV) : Prop where
  local_ : LocalV r
  bound : ∀ A ids bs, r A ids bs → ∀ k ∈ ids, k < A.length

theorem GoodV.of_good {α : Type} {r : Rep α} (h : r.Good) (x : α) : GoodV (fun A => r A x) :=
  ⟨LocalV.of_good h x, fun A ids bs hr => h.bound A x ids bs hr⟩

theorem FieldsV.bound {A : List Allocation} : ∀ {fs : List FV} {ids : List Nat} {bs : Bytes},
    (∀ f ∈ fs, GoodV f.r) → FieldsV A fs ids bs → ∀ k ∈ ids, k < A.length
  | [], _, _, _, h => by rw [h]; simp
  | f :: fs, _, _, hf, ⟨i₁, i₂, hids, h1, h2⟩ => by
    subst hids
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact (hf f List.mem_cons_self).bound _ _ _ h1 k hk
    · exact FieldsV.bound (fun g hg => hf g (List.mem_cons_of_mem _ hg)) h2 k hk

theorem GoodV.struct {n : Nat} {fs : List FV} (h : ∀ f ∈ fs, GoodV f.r) : GoodV (StructV n fs) :=
  ⟨StructV.local fun f hf => (h f hf).local_, fun _ _ _ hr => FieldsV.bound h hr.2⟩

theorem GoodV.variant {n off : Nat} {tb : Bytes} {fs : List FV} (h : ∀ f ∈ fs, GoodV f.r) : GoodV (VariantV n off tb fs) :=
  ⟨VariantV.local fun f hf => (h f hf).local_, fun _ _ _ hr => FieldsV.bound h hr.2.2⟩

theorem GoodV.rep {r : RepV} (h : GoodV r) : Rep.Good (α := Unit) fun A _ => r A :=
  ⟨fun _ _ _ _ _ hk hr => h.local_ _ _ _ _ hk hr, fun _ _ _ _ hr => h.bound _ _ _ hr⟩

theorem GoodV.box {e al : Nat} {r : RepV} (h : GoodV r) : GoodV (fun A => Rep.box e al evalR A r) :=
  GoodV.of_good (Rep.box_good (size := e) (align := al) h.rep) ()

theorem GoodV.seq {e : Nat} {rs : List RepV} (h : ∀ r ∈ rs, GoodV r) : GoodV (fun A => Rep.seq e evalR A rs) := by
  have hg : Rep.Good (α := {r // GoodV r}) fun A r => r.1 A :=
    ⟨fun _ _ v _ _ hk hr => v.2.local_ _ _ _ _ hk hr, fun _ v _ _ hr => v.2.bound _ _ _ hr⟩
  have := GoodV.of_good (Rep.seq_good (esize := e) hg) (rs.attach.map fun r => (⟨r.1, h r.1 r.2⟩ : {r // GoodV r}))
  have e1 : rs = (rs.attach.map fun r => (⟨r.1, h r.1 r.2⟩ : {r // GoodV r})).map (fun x A => x.1 A) := by simp
  conv => rw [e1]
  have e2 : ∀ A ids bs, Rep.seq e evalR A ((rs.attach.map fun r => (⟨r.1, h r.1 r.2⟩ : {r // GoodV r})).map (fun x A => x.1 A)) ids bs ↔ _ :=
    fun A ids bs => seq_evalR
  exact ⟨fun A A' ids bs hk hr => (e2 _ _ _).mpr (this.local_ _ _ _ _ hk ((e2 _ _ _).mp hr)),
    fun A ids bs hr => this.bound _ _ _ ((e2 _ _ _).mp hr)⟩

theorem GoodV.vec {e al : Nat} {rs : List RepV} (h : ∀ r ∈ rs, GoodV r) : GoodV (fun A => Rep.vec e al evalR A rs) := by
  have hg : Rep.Good (α := {r // GoodV r}) fun A r => r.1 A :=
    ⟨fun _ _ v _ _ hk hr => v.2.local_ _ _ _ _ hk hr, fun _ v _ _ hr => v.2.bound _ _ _ hr⟩
  have := GoodV.of_good (Rep.vec_good (esize := e) (align := al) hg) (rs.attach.map fun r => (⟨r.1, h r.1 r.2⟩ : {r // GoodV r}))
  have e1 : rs = (rs.attach.map fun r => (⟨r.1, h r.1 r.2⟩ : {r // GoodV r})).map (fun x A => x.1 A) := by simp
  conv => rw [e1]
  have e2 : ∀ A ids bs, Rep.vec e al evalR A ((rs.attach.map fun r => (⟨r.1, h r.1 r.2⟩ : {r // GoodV r})).map (fun x A => x.1 A)) ids bs ↔ _ :=
    fun A ids bs => vec_evalR
  exact ⟨fun A A' ids bs hk hr => (e2 _ _ _).mpr (this.local_ _ _ _ _ hk ((e2 _ _ _).mp hr)),
    fun A ids bs hr => this.bound _ _ _ ((e2 _ _ _).mp hr)⟩

/-! ### The same predicates over `Rep` (`Proof/Layout.lean`), as the library's summaries state them -/

theorem evalR_seq {α : Type} {e : Nat} {r : Rep α} {xs : List α} :
    (fun A => Rep.seq e evalR A (xs.map fun x A => r A x)) = fun A => Rep.seq e r A xs :=
  funext fun _ => funext fun _ => funext fun _ => propext seq_evalR

theorem evalR_vec {α : Type} {e al : Nat} {r : Rep α} {xs : List α} :
    (fun A => Rep.vec e al evalR A (xs.map fun x A => r A x)) = fun A => Rep.vec e al r A xs :=
  funext fun _ => funext fun _ => funext fun _ => propext vec_evalR

theorem evalR_slice {α : Type} {e al : Nat} {r : Rep α} {xs : List α} :
    (fun A => Rep.slice e al evalR A (xs.map fun x A => r A x)) = fun A => Rep.slice e al r A xs :=
  funext fun _ => funext fun _ => funext fun _ => propext (by simp only [Rep.slice, seq_evalR, List.map_eq_nil_iff, List.length_map])

theorem fieldsV_nil {A : List Allocation} {ids : List Nat} {bs : Bytes} : FieldsV A [] ids bs ↔ ids = [] := Iff.rfl

/-- The last field of a struct is a `Rep.field`. -/
theorem fieldsV_field {α : Type} {r : Rep α} {x : α} {o : Nat} {τ : Ty} {A : List Allocation} {ids : List Nat} {bs : Bytes}
    (h : o + τ.sizeN ≤ bs.length) : FieldsV A [⟨o, τ, fun A => r A x⟩] ids bs ↔ Rep.field o τ.sizeN r A x ids bs := by
  constructor
  · rintro ⟨i₁, i₂, rfl, h1, rfl⟩; exact ⟨h, by simpa using h1⟩
  · rintro ⟨-, h1⟩; exact ⟨ids, [], by simp, h1, rfl⟩

/-- A struct's fields one by one are `Rep.both`. -/
theorem fieldsV_both {α β : Type} {r : Rep α} {r' : Rep β} {x : α} {y : β} {o : Nat} {τ : Ty} {fs : List FV} {A : List Allocation}
    {ids : List Nat} {bs : Bytes} (h : o + τ.sizeN ≤ bs.length) (hr : ∀ ids, FieldsV A fs ids bs ↔ r' A y ids bs) :
    FieldsV A (⟨o, τ, fun A => r A x⟩ :: fs) ids bs ↔ Rep.both (Rep.field o τ.sizeN r) r' A (x, y) ids bs := by
  simp only [FieldsV, Rep.both, Rep.field, hr, h, true_and]

/-- A struct is `Rep.sized` of its fields. -/
theorem structV_sized {β : Type} {r' : Rep β} {y : β} {n : Nat} {fs : List FV} {A : List Allocation} {ids : List Nat} {bs : Bytes}
    (hr : bs.length = n → (FieldsV A fs ids bs ↔ r' A y ids bs)) : StructV n fs A ids bs ↔ Rep.sized n r' A y ids bs :=
  and_congr_right hr

/-- An enum value with a tag of its own is `Rep.tagged` of its variant's fields. -/
theorem variantV_tagged {β : Type} {r' : Rep β} {y : β} {tag : β → Int} {it : IntType} {n off : Nat} {tb : Bytes} {fs : List FV} {A : List Allocation}
    {ids : List Nat} {bs : Bytes} (ht : encodeInt (P := BasicProvenance) it (tag y) = .ok tb) (ho : off + tb.length ≤ n)
    (hr : bs.length = n → (FieldsV A fs ids bs ↔ r' A y ids bs)) :
    VariantV n off tb fs A ids bs ↔ Rep.sized n (Rep.tagged tag it off r') A y ids bs := by
  refine and_congr_right fun hl => and_congr ?_ (hr hl)
  constructor
  · exact fun h => ⟨tb, ht, by omega, h⟩
  · rintro ⟨tb', h1, -, h3⟩; rw [ht] at h1; cases h1; exact h3

end Entry
end MiniRust
