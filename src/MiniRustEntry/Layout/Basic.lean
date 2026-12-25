import MiniRustEntry.Layout.ListTree

/-!
# Layout predicates for every binding layout

VerificationGym's Rust adapter places each input as its binding lays it out (`docs/API.md`, §8,
in VerificationGym's repository). A summary states its input through a predicate on the caller's allocations,
by recursion on the abstract value, as `ListAt` does. This file gives such predicates for every
layout, built from a few combinators, with the frame lemmas every summary needs.

`Rep α` is a layout of values of `α`: `r allocs v ids bs` says that the bytes `bs` (exactly the
value's own bytes, wherever they are stored) represent `v` when the program's allocations are
`allocs`; `ids` lists the allocations the representation reads (its *footprint*: a `Box`'s
allocation and what is behind it, a reference's target, …), in a fixed order. The footprint is
what a frame lemma needs (`Good.set`: an allocation outside it can change) and what the leak
condition names (every heap allocation a call leaves live is in the footprint of its result or
of its final arguments).

* scalars: `int` (by the spec's own `encodeInt`, so decoding is MiniRust's), `bool`, `unit`;
* structs and tuples: `sized`, `field`, `both`, `map` (field offsets are rustc's, given as
  numbers: rustc reorders fields);
* pointers: `box` (an owning pointer to a whole heap allocation), `ref` (a reference into any
  live allocation, `&`/`&mut`), `slice` (`&[T]`, `&mut [T]`);
* `optNiche` (`Option<Box<T>>`, `Option<&T>`: `None` is the null pointer), `tagged` (an enum's
  discriminant at an offset);
* `seq` (consecutive elements), `vec` (`Vec<T>`: capacity, pointer, length);
* `otree`: values of a recursive type behind nullable pointers (`OTree`): `Option<Box<n>>`
  chains and trees (`optBox`, `node`), and `Rc<RefCell<n>>` trees with parent links (`tree`;
  `rcHdr` for the counts and the borrow flag; a node's payload sees its parent's pointer).

Chains of `Rc<RefCell<n>>` nodes (`chain` with `shared`, circular or not, `header`, `sentinel`,
`ring`, `cursor`, `joins`, `nodeAt`) are in `MiniRustEntry/Layout/Rc.lean`. Not covered: zero-sized
element types.
-/

namespace MiniRust

/-- The bytes of a value in memory. -/
abbrev Bytes := List (AbstractByte BasicProvenance)

/-- The byte of a `bool`. -/
def boolBytes (b : Bool) : Bytes := [.Init (if b then 1 else 0) none]

/-- **A layout of values of `α`**: `r allocs v ids bs` when the bytes `bs` represent `v` in the
allocations `allocs`, reading the allocations `ids` (its footprint). -/
abbrev Rep (α : Type) : Type := List Allocation → α → List Nat → Bytes → Prop

/-! ## `encodeInt` in the forms symbolic execution produces -/

theorem UInt8.ofNat_mod256 (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega

/-- The spec's encoding of an `i64` is `i64Bytes`. -/
theorem encodeInt_i64 {x : Int} (h : I64 x) :
    encodeInt (P := BasicProvenance) ⟨.Signed, 8⟩ x = .ok (i64Bytes x) := by
  have hb : Int.inBounds x Signedness.Signed 8 = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]; simp only [I64] at h
    simp only [show (8 : Nat) ≠ 0 by decide, ite_false, Size.bits, Nat.reduceMul, Int.reducePow,
      Int.reduceDiv, Int.reduceNeg, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  simp only [encodeInt, Endianness.encode, T, x86_64, hb, Bool.not_true, Bool.false_eq_true,
    ite_false, unwrapOr, Size.bits, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    Nat.shiftRight_eq_div_pow]
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, UInt8.ofNat_mod256]
  simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one, pure_bind]
  rfl


/-- An `i64` encodes only in range. -/
theorem encodeInt_i64_inv {x : Int} {bs : Bytes}
    (h : encodeInt (P := BasicProvenance) ⟨.Signed, 8⟩ x = .ok bs) : I64 x := by
  have key : Int.inBounds x Signedness.Signed 8 = true → I64 x := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [show (8 : Nat) ≠ 0 by decide, ite_false, Size.bits, Nat.reduceMul, Int.reducePow,
      Int.reduceDiv, Int.reduceNeg, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    have := of_decide_eq_true h1; have := of_decide_eq_true h2
    simp only [I64]; omega
  cases hb : Int.inBounds x Signedness.Signed 8
  · simp [encodeInt, Endianness.encode, hb, unwrapOr, specPanic] at h
  · exact key hb

theorem i64Data_cons (x : Int) (xs : List Int) : i64Data (x :: xs) = i64Bytes x ++ i64Data xs := by
  simp [i64Data, i64Bytes, List.flatMap_cons, List.map_append]

/-- The 24 bytes of a `Vec<T>` (any `T`, `Global` allocator): capacity at offset 0, the buffer
pointer `p` at 8, the length at 16 (rustc's layout of `Vec { buf: RawVec { inner:
RawVecInner { ptr, cap, alloc } }, len }` at the pinned nightly). -/
def vecHdr (cap : Int) (p : Bytes) (n : Int) : Bytes :=
  (u64Bytes cap).toList ++ p ++ (u64Bytes n).toList

namespace Rep

variable {α β : Type}

/-- A layout reads only its footprint, and its footprint is allocated. Every combinator below
keeps this. -/
structure Good (r : Rep α) : Prop where
  local_ : ∀ allocs allocs' v ids bs, (∀ k ∈ ids, allocs'[k]? = allocs[k]?) →
    r allocs v ids bs → r allocs' v ids bs
  bound : ∀ allocs v ids bs, r allocs v ids bs → ∀ k ∈ ids, k < allocs.length

/-- **Frame**: allocations pushed after (a call's locals, new heap allocations) do not disturb a
value. -/
theorem Good.append {r : Rep α} (h : r.Good) (L : List Allocation) {allocs : List Allocation}
    {v : α} {ids : List Nat} {bs : Bytes} (hr : r allocs v ids bs) : r (allocs ++ L) v ids bs :=
  h.local_ _ _ _ _ _ (fun k hk => List.getElem?_append_left (h.bound _ _ _ _ hr k hk)) hr

/-- **Frame**: an allocation outside the footprint may change. -/
theorem Good.set {r : Rep α} (h : r.Good) {allocs : List Allocation} {v : α} {ids : List Nat}
    {bs : Bytes} {k : Nat} (a : Allocation) (hk : k ∉ ids) (hr : r allocs v ids bs) :
    r (allocs.set k a) v ids bs :=
  h.local_ _ _ _ _ _ (fun j hj => List.getElem?_set_ne (by rintro rfl; exact hk hj)) hr

/-! ## Scalars -/

/-- A layout that reads no allocation: the bytes alone represent the value. -/
def pure (p : α → Bytes → Prop) : Rep α := fun _ v ids bs => ids = [] ∧ p v bs

theorem pure_good (p : α → Bytes → Prop) : (pure p).Good where
  local_ _ _ _ _ _ _ h := h
  bound _ _ _ _ h k hk := by rw [h.1] at hk; simp at hk

/-- An integer of type `it` (`i8 … i128`, `isize`, `u8 … u128`, `usize`): its bytes are
`encodeInt` of the value (spec `Type::encode`), which fails out of the type's range. -/
def int (it : IntType) : Rep Int := pure fun v bs => encodeInt (P := BasicProvenance) it v = .ok bs

/-- `bool`: one byte, `0` or `1`. -/
def bool : Rep Bool := pure fun b bs => bs = [.Init (if b then 1 else 0) none]

/-- `()`: no bytes. -/
def unit : Rep Unit := pure fun _ bs => bs = []

/-- An `i64` in range, as `i64Bytes`, satisfies `Rep.int`. -/
theorem int_i64 {allocs : List Allocation} {x : Int} (h : I64 x) :
    int ⟨.Signed, 8⟩ allocs x [] (i64Bytes x) :=
  ⟨rfl, encodeInt_i64 h⟩

/-- `Rep.int` of an `i64` in range is `i64Bytes`. -/
theorem int_i64_bytes {allocs : List Allocation} {x : Int} {ids : List Nat} {bs : Bytes}
    (h : I64 x) (hr : int ⟨.Signed, 8⟩ allocs x ids bs) : ids = [] ∧ bs = i64Bytes x := by
  refine ⟨hr.1, ?_⟩
  have : encodeInt (P := BasicProvenance) ⟨.Signed, 8⟩ x = .ok bs := hr.2
  rw [encodeInt_i64 h] at this; exact (Except.ok.inj this).symm

/-! ## Structs and tuples -/

/-- The value's bytes are exactly `n` long (a struct's size, padding included). -/
def sized (n : Nat) (r : Rep α) : Rep α := fun a v ids bs => bs.length = n ∧ r a v ids bs

/-- A field of `size` bytes at offset `off` of the value's bytes. -/
def field (off size : Nat) (r : Rep α) : Rep α := fun a v ids bs =>
  off + size ≤ bs.length ∧ r a v ids ((bs.drop off).take size)

/-- Two descriptions of the same bytes (two fields of a struct): the footprints in order. -/
def both (r₁ : Rep α) (r₂ : Rep β) : Rep (α × β) := fun a v ids bs =>
  ∃ i₁ i₂, ids = i₁ ++ i₂ ∧ r₁ a v.1 i₁ bs ∧ r₂ a v.2 i₂ bs

/-- A layout through a view `f` of the value (a struct's fields as a tuple). -/
def map (f : β → α) (r : Rep α) : Rep β := fun a v => r a (f v)

theorem sized_good {n : Nat} {r : Rep α} (h : r.Good) : (sized n r).Good where
  local_ _ _ _ _ _ hf hr := ⟨hr.1, h.local_ _ _ _ _ _ hf hr.2⟩
  bound _ _ _ _ hr := h.bound _ _ _ _ hr.2

theorem field_good {off size : Nat} {r : Rep α} (h : r.Good) : (field off size r).Good where
  local_ _ _ _ _ _ hf hr := ⟨hr.1, h.local_ _ _ _ _ _ hf hr.2⟩
  bound _ _ _ _ hr := h.bound _ _ _ _ hr.2

theorem both_good {r₁ : Rep α} {r₂ : Rep β} (h₁ : r₁.Good) (h₂ : r₂.Good) : (both r₁ r₂).Good where
  local_ _ _ _ _ _ hf := by
    rintro ⟨i₁, i₂, rfl, hr₁, hr₂⟩
    exact ⟨i₁, i₂, rfl, h₁.local_ _ _ _ _ _ (fun k hk => hf k (List.mem_append_left _ hk)) hr₁,
      h₂.local_ _ _ _ _ _ (fun k hk => hf k (List.mem_append_right _ hk)) hr₂⟩
  bound _ _ _ _ := by
    rintro ⟨i₁, i₂, rfl, hr₁, hr₂⟩ k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h₁.bound _ _ _ _ hr₁ k hk
    · exact h₂.bound _ _ _ _ hr₂ k hk

theorem map_good {f : β → α} {r : Rep α} (h : r.Good) : (map f r).Good where
  local_ _ _ _ _ _ hf hr := h.local_ _ _ _ _ _ hf hr
  bound _ _ _ _ hr := h.bound _ _ _ _ hr

/-! ## Pointers -/

/-- **`Box<T>`**: a pointer to the start of a live heap allocation of its own, of `size > 0`
bytes aligned to `align`, holding the value (as `Box::new` makes it). The allocation comes first
in the footprint. -/
def box (size align : Nat) (r : Rep α) : Rep α := fun a v ids bs =>
  ∃ k addr d ids', ids = k :: ids' ∧ bs = ptrBytes k addr ∧
    a[k]? = some ⟨d.toArray, addr, align, .Heap, true, ()⟩ ∧
    addr % align = 0 ∧ 0 < addr ∧ addr + size < U64_MOD ∧ d.length = size ∧
    r a v ids' d

theorem box_good {size align : Nat} {r : Rep α} (h : r.Good) : (box size align r).Good where
  local_ _ _ _ _ _ hf := by
    rintro ⟨k, addr, d, ids', rfl, hb, hk, h1, h2, h3, h4, hr⟩
    refine ⟨k, addr, d, ids', rfl, hb, ?_, h1, h2, h3, h4,
      h.local_ _ _ _ _ _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hr⟩
    rw [hf k List.mem_cons_self]; exact hk
  bound _ _ _ _ := by
    rintro ⟨k, addr, d, ids', rfl, hb, hk, h1, h2, h3, h4, hr⟩ j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (List.getElem?_eq_some_iff.mp hk).1
    · exact h.bound _ _ _ _ hr j hj

/-- **A reference** (`&T`, `&mut T`) to a value of `size` bytes at offset `off` of any live
allocation `k` (a caller's local, a global, a heap node), the address aligned to `align`. The
target allocation comes first in the footprint. -/
def ref (size align : Nat) (r : Rep α) : Rep α := fun a v ids bs =>
  ∃ (k : Nat) (base : Int) (off : Nat) (d : Bytes) (al : Nat) (kind : AllocationKind)
    (ids' : List Nat), ids = k :: ids' ∧ bs = ptrBytes k (base + off) ∧
    a[k]? = some ⟨d.toArray, base, al, kind, true, ()⟩ ∧
    (base + off) % align = 0 ∧ 0 < base ∧ base + d.length < U64_MOD ∧
    off + size ≤ d.length ∧ r a v ids' ((d.drop off).take size)

theorem ref_good {size align : Nat} {r : Rep α} (h : r.Good) : (ref size align r).Good where
  local_ _ _ _ _ _ hf := by
    rintro ⟨k, base, off, d, al, kind, ids', rfl, hb, hk, h1, h2, h3, h4, hr⟩
    refine ⟨k, base, off, d, al, kind, ids', rfl, hb, ?_, h1, h2, h3, h4,
      h.local_ _ _ _ _ _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hr⟩
    rw [hf k List.mem_cons_self]; exact hk
  bound _ _ _ _ := by
    rintro ⟨k, base, off, d, al, kind, ids', rfl, hb, hk, h1, h2, h3, h4, hr⟩ j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (List.getElem?_eq_some_iff.mp hk).1
    · exact h.bound _ _ _ _ hr j hj

/-- **`Option<P>` of a non-null pointer layout `r`** (`Option<Box<T>>`, `Option<&T>`): `None` is
`n` zero bytes (the null pointer), `Some v` is `v`'s pointer. -/
def optNiche (n : Nat) (r : Rep α) : Rep (Option α) := fun a o ids bs =>
  match o with
  | none => ids = [] ∧ bs = List.replicate n (.Init 0 none)
  | some v => r a v ids bs

theorem optNiche_good {n : Nat} {r : Rep α} (h : r.Good) : (optNiche n r).Good where
  local_ a a' o ids bs hf hr := by
    cases o with
    | none => exact hr
    | some v => exact h.local_ a a' v ids bs hf hr
  bound a o ids bs hr := by
    cases o with
    | none => intro k hk; rw [hr.1] at hk; simp at hk
    | some v => exact h.bound a v ids bs hr

/-- **An enum's discriminant**: the integer `tag v` of type `it` at offset `off` (the enum's
`discriminator` reads it); `r` describes the variant's fields (it may match on `v`). -/
def tagged (tag : α → Int) (it : IntType) (off : Nat) (r : Rep α) : Rep α := fun a v ids bs =>
  (∃ tb, encodeInt (P := BasicProvenance) it (tag v) = .ok tb ∧ off + tb.length ≤ bs.length ∧
    (bs.drop off).take tb.length = tb) ∧ r a v ids bs

theorem tagged_good {tag : α → Int} {it : IntType} {off : Nat} {r : Rep α} (h : r.Good) :
    (tagged tag it off r).Good where
  local_ _ _ _ _ _ hf hr := ⟨hr.1, h.local_ _ _ _ _ _ hf hr.2⟩
  bound _ _ _ _ hr := h.bound _ _ _ _ hr.2

/-! ## Sequences, `Vec`, slices -/

/-- **Consecutive elements** of `esize` bytes each: `bs` is exactly their bytes. -/
def seq (esize : Nat) (r : Rep α) (allocs : List Allocation) : List α → List Nat → Bytes → Prop
  | [], ids, bs => ids = [] ∧ bs = []
  | x :: xs, ids, bs => esize ≤ bs.length ∧ ∃ i₁ i₂, ids = i₁ ++ i₂ ∧
      r allocs x i₁ (bs.take esize) ∧ seq esize r allocs xs i₂ (bs.drop esize)

theorem seq_good {esize : Nat} {r : Rep α} (h : r.Good) : Good (seq esize r) where
  local_ a a' xs := by
    induction xs with
    | nil => intro ids bs _ hr; exact hr
    | cons x xs ih =>
      intro ids bs hf
      rintro ⟨hl, i₁, i₂, rfl, hr₁, hr₂⟩
      exact ⟨hl, i₁, i₂, rfl, h.local_ _ _ _ _ _ (fun k hk => hf k (List.mem_append_left _ hk)) hr₁,
        ih _ _ (fun k hk => hf k (List.mem_append_right _ hk)) hr₂⟩
  bound a xs := by
    induction xs with
    | nil => intro ids bs hr k hk; rw [hr.1] at hk; simp at hk
    | cons x xs ih =>
      rintro ids bs ⟨hl, i₁, i₂, rfl, hr₁, hr₂⟩ k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact h.bound _ _ _ _ hr₁ k hk
      · exact ih _ _ hr₂ k hk

/-- **`Vec<T>`** with elements of `esize > 0` bytes aligned to `align`: either never allocated
(capacity 0, the dangling pointer `align`, no elements), or a live heap buffer of its own of
`esize * cap` bytes whose first `xs.length` elements are `xs` (the rest is any bytes). The
buffer comes first in the footprint. -/
def vec (esize align : Nat) (r : Rep α) : Rep (List α) := fun a xs ids bs =>
  (xs = [] ∧ ids = [] ∧ bs = vecHdr 0 (u64Bytes align).toList 0) ∨
  ∃ (cap : Nat) (kb : Nat) (ab : Int) (d : Bytes) (ids' : List Nat), 0 < cap ∧ xs.length ≤ cap ∧ esize * cap ≤ I64_MAX ∧
    ids = kb :: ids' ∧ bs = vecHdr cap (ptrBytes kb ab) xs.length ∧
    a[kb]? = some ⟨d.toArray, ab, align, .Heap, true, ()⟩ ∧
    ab % align = 0 ∧ 0 < ab ∧ ab + d.length < U64_MOD ∧ d.length = esize * cap ∧
    seq esize r a xs ids' (d.take (esize * xs.length))

theorem vec_good {esize align : Nat} {r : Rep α} (h : r.Good) : (vec esize align r).Good where
  local_ _ _ _ _ _ hf := by
    rintro (h0 | ⟨cap, kb, ab, d, ids', h1, h2, h3, rfl, hb, hk, h4, h5, h6, h7, hr⟩)
    · exact .inl h0
    · refine .inr ⟨cap, kb, ab, d, ids', h1, h2, h3, rfl, hb, ?_, h4, h5, h6, h7,
        (seq_good (esize := esize) h).local_ _ _ _ _ _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hr⟩
      rw [hf kb List.mem_cons_self]; exact hk
  bound _ _ _ _ := by
    rintro (⟨_, rfl, _⟩ | ⟨cap, kb, ab, d, ids', h1, h2, h3, rfl, hb, hk, h4, h5, h6, h7, hr⟩) j hj
    · simp at hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact (List.getElem?_eq_some_iff.mp hk).1
      · exact (seq_good (esize := esize) h).bound _ _ _ _ hr j hj

/-- **A slice reference** (`&[T]`, `&mut [T]`, a `Pass.slice` of a `Vec`): pointer and length.
Either empty with the dangling pointer `align` (the slice of a never-allocated `Vec`), or a
pointer to offset `off` of a live allocation `k` (first in the footprint) where the elements
are. -/
def slice (esize align : Nat) (r : Rep α) : Rep (List α) := fun a xs ids bs =>
  (xs = [] ∧ ids = [] ∧ bs = (u64Bytes align).toList ++ (u64Bytes 0).toList) ∨
  ∃ (k : Nat) (base : Int) (off : Nat) (d : Bytes) (al : Nat) (kind : AllocationKind)
    (ids' : List Nat), ids = k :: ids' ∧
    bs = ptrBytes k (base + off) ++ (u64Bytes xs.length).toList ∧
    a[k]? = some ⟨d.toArray, base, al, kind, true, ()⟩ ∧
    (base + off) % align = 0 ∧ 0 < base ∧ base + d.length < U64_MOD ∧
    off + esize * xs.length ≤ d.length ∧ seq esize r a xs ids' ((d.drop off).take (esize * xs.length))

theorem slice_good {esize align : Nat} {r : Rep α} (h : r.Good) : (slice esize align r).Good where
  local_ _ _ _ _ _ hf := by
    rintro (h0 | ⟨k, base, off, d, al, kind, ids', rfl, hb, hk, h1, h2, h3, h4, hr⟩)
    · exact .inl h0
    · refine .inr ⟨k, base, off, d, al, kind, ids', rfl, hb, ?_, h1, h2, h3, h4,
        (seq_good (esize := esize) h).local_ _ _ _ _ _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hr⟩
      rw [hf k List.mem_cons_self]; exact hk
  bound _ _ _ _ := by
    rintro (⟨_, rfl, _⟩ | ⟨k, base, off, d, al, kind, ids', rfl, hb, hk, h1, h2, h3, h4, hr⟩) j hj
    · simp at hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact (List.getElem?_eq_some_iff.mp hk).1
      · exact (seq_good (esize := esize) h).bound _ _ _ _ hr j hj

/-- The bytes of a sequence are `esize` per element. -/
theorem seq_length {esize : Nat} {r : Rep α} {a : List Allocation} :
    ∀ {xs : List α} {ids : List Nat} {bs : Bytes}, seq esize r a xs ids bs →
      bs.length = esize * xs.length
  | [], _, _, h => by rw [h.2]; simp
  | _ :: _, _, bs, ⟨hl, _, _, _, _, h⟩ => by
    have := seq_length h
    rw [List.length_drop] at this
    simp only [List.length_cons, Nat.mul_succ]; omega

/-- **Replace a part**: one more element at the end (`Vec::push`). -/
theorem seq_append {esize : Nat} {r : Rep α} {a : List Allocation} {y : α} {i₂ : List Nat}
    {eb : Bytes} (hy : r a y i₂ eb) (he : eb.length = esize) :
    ∀ {xs : List α} {i₁ : List Nat} {bs : Bytes}, seq esize r a xs i₁ bs →
      seq esize r a (xs ++ [y]) (i₁ ++ i₂) (bs ++ eb)
  | [], _, _, ⟨h1, h2⟩ => by
    subst h1 h2
    refine ⟨by simp [he], i₂, [], by simp, ?_, ?_⟩
    · rw [List.nil_append, List.take_of_length_le (by omega)]; exact hy
    · rw [List.nil_append, List.drop_of_length_le (by omega)]; exact ⟨rfl, rfl⟩
  | x :: xs, _, bs, ⟨hl, j₁, j₂, hids, hx, hxs⟩ => by
    subst hids
    refine ⟨by simp; omega, j₁, j₂ ++ i₂, by simp, ?_, ?_⟩
    · rw [List.take_append_of_le_length hl]; exact hx
    · rw [List.drop_append_of_le_length hl]; exact seq_append hy he hxs

/-- **Replace a part**: element `i` of a sequence whose elements read no allocation (scalars)
replaced by `y` (an `index_mut` store). -/
theorem seq_set {esize : Nat} {r : Rep α} {a : List Allocation} {y : α} {eb : Bytes}
    (hy : r a y [] eb) (he : eb.length = esize) :
    ∀ {xs : List α} {bs : Bytes} {i : Nat}, seq esize r a xs [] bs → i < xs.length →
      seq esize r a (xs.set i y) [] (bs.take (esize * i) ++ eb ++ bs.drop (esize * i + esize))
  | [], _, _, _, hi => absurd hi (by simp)
  | x :: xs, bs, 0, ⟨hl, j₁, j₂, hids, hx, hxs⟩, _ => by
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hids.symm
    refine ⟨by simp [he], [], [], rfl, ?_, ?_⟩
    · simp only [Nat.mul_zero, List.take_zero, List.nil_append, Nat.zero_add]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; exact hy
    · simp only [Nat.mul_zero, List.take_zero, List.nil_append, Nat.zero_add]
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
      exact hxs
  | x :: xs, bs, i + 1, ⟨hl, j₁, j₂, hids, hx, hxs⟩, hi => by
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hids.symm
    have hlen := seq_length hxs
    rw [List.length_drop] at hlen
    simp only [List.length_cons] at hi
    have hm : esize * (i + 1) ≤ esize * xs.length := Nat.mul_le_mul_left esize (by omega)
    have hs : esize * (i + 1) = esize * i + esize := Nat.mul_succ esize i
    have ih := seq_set hy he hxs (i := i) (by omega)
    rw [List.drop_drop] at ih
    have hT : esize ≤ (bs.take (esize * (i + 1))).length := by rw [List.length_take]; omega
    refine ⟨by simp only [List.length_append, List.length_take, List.length_drop]; omega,
      [], [], rfl, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_of_le_length hT, List.take_take,
        Nat.min_eq_left (by omega)]
      exact hx
    · rw [List.append_assoc, List.drop_append_of_le_length hT, List.drop_take, ← List.append_assoc,
        show esize * (i + 1) - esize = esize * i by omega,
        show esize * (i + 1) + esize = esize + (esize * i + esize) by omega]
      exact ih

/-- `i64` elements in range are `i64Data` (the bytes of `MiniRustCore/Values/Slice.lean`). -/
theorem seq_i64 {a : List Allocation} :
    ∀ {xs : List Int}, (∀ x ∈ xs, I64 x) → seq 8 (int ⟨.Signed, 8⟩) a xs [] (i64Data xs)
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, h => by
    rw [i64Data_cons]
    refine ⟨by simp [i64Bytes_length], [], [], rfl, ?_, ?_⟩
    · rw [List.take_left' (i64Bytes_length x)]; exact int_i64 (h x List.mem_cons_self)
    · rw [List.drop_left' (i64Bytes_length x)]
      exact seq_i64 (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A sequence of `i64` is `i64Data`, its elements in range, with no footprint. -/
theorem seq_i64_inv {a : List Allocation} :
    ∀ {xs : List Int} {ids : List Nat} {bs : Bytes}, seq 8 (int ⟨.Signed, 8⟩) a xs ids bs →
      (∀ x ∈ xs, I64 x) ∧ ids = [] ∧ bs = i64Data xs
  | [], _, _, h => ⟨by simp, h.1, h.2⟩
  | x :: xs, _, bs, ⟨_, i₁, i₂, hids, h1, h2⟩ => by
    subst hids
    have hx := encodeInt_i64_inv h1.2
    obtain ⟨rfl, hb1⟩ := int_i64_bytes hx h1
    obtain ⟨hxs, rfl, hb2⟩ := seq_i64_inv h2
    refine ⟨List.forall_mem_cons.mpr ⟨hx, hxs⟩, rfl, ?_⟩
    rw [i64Data_cons, ← hb1, ← hb2, List.take_append_drop]

end Rep

/-! ## Recursive structures behind nullable pointers -/

/-- A value of a recursive type stored behind nullable pointers: empty (`leaf`, the null
pointer), or a node with a payload and its children, one per child field in order. Lists are
nodes with one child, binary trees nodes with two. -/
inductive OTree (α : Type) where
  | leaf : OTree α
  | node (a : α) (cs : List (OTree α)) : OTree α

/-- A list as an `OTree` (each node one child). -/
def OTree.ofList {α : Type} : List α → OTree α
  | [] => .leaf
  | x :: xs => .node x [OTree.ofList xs]

namespace Rep

variable {α : Type}

mutual
/-- **A recursive structure behind a nullable pointer** (`bs`, 8 bytes): null for `leaf`;
for a node, a pointer to the start of a live heap allocation `k` of its own of `size` bytes
whose header satisfies `hdr` (nothing for `Box`, the counts and the borrow flag for `Rc`,
`rcHdr`) and whose node, at offset `nodeOff`, holds the payload (`p par`, where `par` is the
parent's pointer, for back links) and, at the offsets `offs`, the children's pointers. The
footprint lists the node, then its payload's, then its children's, in order. -/
def otree (p : Option (Nat × Int) → Rep α) (hdr : List (OTree α) → Bytes → Prop)
    (offs : List Nat) (nodeOff size : Nat) (allocs : List Allocation)
    (par : Option (Nat × Int)) : OTree α → List Nat → Bytes → Prop
  | .leaf, ids, bs => ids = [] ∧ bs = optPtrBytes none
  | .node a cs, ids, bs => ∃ k addr d i₀ ics, ids = k :: (i₀ ++ ics) ∧ bs = ptrBytes k addr ∧
      allocs[k]? = some ⟨d.toArray, addr, 8, .Heap, true, ()⟩ ∧ BoxAddr addr size ∧
      d.length = size ∧ hdr cs d ∧ p par allocs a i₀ (d.drop nodeOff) ∧
      otrees p hdr offs nodeOff size allocs (some (k, addr)) cs offs ics (d.drop nodeOff)

/-- The children of a node: child `i`'s pointer at offset `os[i]` of the node's bytes `nb`. -/
def otrees (p : Option (Nat × Int) → Rep α) (hdr : List (OTree α) → Bytes → Prop)
    (offs : List Nat) (nodeOff size : Nat) (allocs : List Allocation)
    (par : Option (Nat × Int)) : List (OTree α) → List Nat → List Nat → Bytes → Prop
  | [], [], ids, _ => ids = []
  | c :: cs, o :: os, ids, nb => ∃ i₁ i₂, ids = i₁ ++ i₂ ∧ o + 8 ≤ nb.length ∧
      otree p hdr offs nodeOff size allocs par c i₁ ((nb.drop o).take 8) ∧
      otrees p hdr offs nodeOff size allocs par cs os i₂ nb
  | _, _, _, _ => False
end

/-- The header of an `Rc<RefCell<n>>` node (`RcInner { strong, weak, value: RefCell { borrow,
value } }`): the strong and weak counts at offsets 0 and 8 (given by the node's children: a
chain with back links has two weak references to a node with a successor), and the `RefCell`'s
borrow flag `0` (not borrowed) at `borrowOff`. -/
def rcHdr (strong weak : List (OTree α) → Nat) (borrowOff : Nat) (cs : List (OTree α))
    (d : Bytes) : Prop :=
  d.take 8 = (u64Bytes (strong cs)).toList ∧ (d.drop 8).take 8 = (u64Bytes (weak cs)).toList ∧
    (d.drop borrowOff).take 8 = (u64Bytes 0).toList

/-- A back link at offset `off` of a node: the parent's pointer (`Option<Weak<_>>` or a raw
parent pointer), null at the root. -/
def backLink (off : Nat) (par : Option (Nat × Int)) : Rep α :=
  pure fun _ bs => off + 8 ≤ bs.length ∧ (bs.drop off).take 8 = optPtrBytes par

section
variable {p : Option (Nat × Int) → Rep α} {hdr : List (OTree α) → Bytes → Prop}
  {offs : List Nat} {nodeOff size : Nat}

mutual
theorem otree_local (hp : ∀ par, (p par).Good) : ∀ (a a' : List Allocation)
    (par : Option (Nat × Int)) (t : OTree α) (ids : List Nat) (bs : Bytes),
    (∀ k ∈ ids, a'[k]? = a[k]?) → otree p hdr offs nodeOff size a par t ids bs →
    otree p hdr offs nodeOff size a' par t ids bs
  | _, _, _, .leaf, _, _, _, h => h
  | a, a', par, .node x cs, _, _, hf, ⟨k, addr, d, i₀, ics, hids, hb, hk, h1, h2, h3, h4, hcs⟩ => by
    subst hids
    refine ⟨k, addr, d, i₀, ics, rfl, hb, ?_, h1, h2, h3,
      (hp par).local_ _ _ _ _ _ (fun j hj => hf j (by simp [hj])) h4,
      otrees_local hp a a' _ cs offs ics _ (fun j hj => hf j (by simp [hj])) hcs⟩
    rw [hf k List.mem_cons_self]; exact hk

theorem otrees_local (hp : ∀ par, (p par).Good) : ∀ (a a' : List Allocation)
    (par : Option (Nat × Int)) (cs : List (OTree α)) (os ids : List Nat) (nb : Bytes),
    (∀ k ∈ ids, a'[k]? = a[k]?) → otrees p hdr offs nodeOff size a par cs os ids nb →
    otrees p hdr offs nodeOff size a' par cs os ids nb
  | _, _, _, [], [], _, _, _, h => h
  | a, a', par, c :: cs, _ :: os, _, nb, hf, ⟨i₁, i₂, hids, hl, hc, hcs⟩ => by
    subst hids
    exact ⟨i₁, i₂, rfl, hl,
      otree_local hp a a' par c i₁ _ (fun j hj => hf j (List.mem_append_left _ hj)) hc,
      otrees_local hp a a' par cs os i₂ nb (fun j hj => hf j (List.mem_append_right _ hj)) hcs⟩
  | _, _, _, [], _ :: _, _, _, _, h => h.elim
  | _, _, _, _ :: _, [], _, _, _, h => h.elim
end

mutual
theorem otree_bound (hp : ∀ par, (p par).Good) : ∀ (a : List Allocation)
    (par : Option (Nat × Int)) (t : OTree α) (ids : List Nat) (bs : Bytes),
    otree p hdr offs nodeOff size a par t ids bs → ∀ k ∈ ids, k < a.length
  | _, _, .leaf, _, _, h, k, hk => by rw [h.1] at hk; simp at hk
  | a, par, .node x cs, _, _, ⟨k', addr, d, i₀, ics, hids, hb, hk', h1, h2, h3, h4, hcs⟩, k, hk => by
    subst hids
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (List.getElem?_eq_some_iff.mp hk').1
    rcases List.mem_append.mp hk with hk | hk
    · exact (hp par).bound _ _ _ _ h4 k hk
    · exact otrees_bound hp a _ cs offs ics _ hcs k hk

theorem otrees_bound (hp : ∀ par, (p par).Good) : ∀ (a : List Allocation)
    (par : Option (Nat × Int)) (cs : List (OTree α)) (os ids : List Nat) (nb : Bytes),
    otrees p hdr offs nodeOff size a par cs os ids nb → ∀ k ∈ ids, k < a.length
  | _, _, [], [], _, _, h, k, hk => by rw [h] at hk; simp at hk
  | a, par, c :: cs, _ :: os, _, nb, ⟨i₁, i₂, hids, hl, hc, hcs⟩, k, hk => by
    subst hids
    rcases List.mem_append.mp hk with hk | hk
    · exact otree_bound hp a par c i₁ _ hc k hk
    · exact otrees_bound hp a par cs os i₂ nb hcs k hk
  | _, _, [], _ :: _, _, _, h, _, _ => h.elim
  | _, _, _ :: _, [], _, _, h, _, _ => h.elim
end

/-- `otree` keeps the frame property (`Good`) of its payload. -/
theorem otree_good (hp : ∀ par, (p par).Good) (par : Option (Nat × Int)) :
    Good (fun a => otree p hdr offs nodeOff size a par) where
  local_ a a' t ids bs := otree_local hp a a' par t ids bs
  bound a t ids bs := otree_bound hp a par t ids bs
end

theorem backLink_good {off : Nat} {par : Option (Nat × Int)} : (backLink (α := α) off par).Good :=
  pure_good _

end Rep

/-- An `Option<Box<Node>>` list (`ListAt`) is an `otree` of `i64` payloads with one child at
offset 8 (`struct Node { val: i64, next: Option<Box<Node>> }`). -/
theorem ListAt.otree {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {xs : List Int} {ids : List Nat}, ListAt allocs p xs ids →
      ∀ par, Rep.otree (fun _ => Rep.field 0 8 (Rep.int ⟨.Signed, 8⟩)) (fun _ _ => True) [8] 0 16
        allocs par (OTree.ofList xs) ids (optPtrBytes p) := by
  intro p xs
  induction xs generalizing p with
  | nil =>
    intro ids h par
    match p, ids, h with
    | none, [], _ => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    intro ids h par
    match p, ids, h with
    | some (k, a), _ :: ks, ⟨rfl, nx, hN, hb, hI, hT⟩ =>
      refine ⟨k, a, listNode x nx, [], ks, rfl, rfl, hN, hb, listNode_length _ _, trivial, ?_, ?_⟩
      · refine ⟨by simp [listNode_length], ?_⟩
        simp only [List.drop_zero, listNode, List.take_left' (i64Bytes_length x)]
        exact Rep.int_i64 hI
      · refine ⟨ks, [], by simp, by simp [listNode_length], ?_, rfl⟩
        simp only [List.drop_zero, listNode, List.drop_left' (i64Bytes_length x),
          List.take_of_length_le (le_of_eq (optPtrBytes_length nx))]
        exact ih hT _

/-- A binary tree as an `OTree` (each node two children, the left one first). -/
def BinTree.toOTree : BinTree → OTree Int
  | .empty => .leaf
  | .node v l r => .node v [l.toOTree, r.toOTree]

/-- A `Box<Tree>` tree (`TreeAt`) is an `otree` of `i64` payloads with children at offsets 8 and
16 (`struct Tree { val: i64, left: Option<Box<Tree>>, right: Option<Box<Tree>> }`), with the
same footprint. -/
theorem TreeAt.otree {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat}, TreeAt allocs p t ids →
      ∀ par, Rep.otree (fun _ => Rep.field 0 8 (Rep.int ⟨.Signed, 8⟩)) (fun _ _ => True) [8, 16]
        0 24 allocs par t.toOTree ids (optPtrBytes p)
  | none, .empty, _, h, _ => ⟨h, rfl⟩
  | some (k, a), .node v l r, _, ⟨pl, pr, il, ir, hids, hN, hb, hI, hl, hr⟩, par => by
    have e1 : (((treeBytes v pl pr).drop 0).drop 8).take 8 = optPtrBytes pl := by
      simp only [List.drop_zero, treeBytes, List.append_assoc]
      rw [List.drop_left' (i64Bytes_length v), List.take_left' (optPtrBytes_length pl)]
    have e2 : (((treeBytes v pl pr).drop 0).drop 16).take 8 = optPtrBytes pr := by
      simp only [List.drop_zero, treeBytes]
      rw [List.drop_left' (by simp only [List.length_append, i64Bytes_length, optPtrBytes_length]),
        List.take_of_length_le (le_of_eq (optPtrBytes_length pr))]
    refine ⟨k, a, treeBytes v pl pr, [], il ++ ir, by simp [hids], rfl, hN, hb,
      treeBytes_length _ _ _, trivial, ?_, ?_⟩
    · refine ⟨by simp [treeBytes_length], ?_⟩
      simp only [List.drop_zero, treeBytes, List.append_assoc, List.take_left' (i64Bytes_length v)]
      exact Rep.int_i64 hI
    · refine ⟨il, ir, rfl, by simp [treeBytes_length], ?_, ir, [], by simp,
        by simp [treeBytes_length], ?_, rfl⟩
      · rw [e1]; exact TreeAt.otree hl _
      · rw [e2]; exact TreeAt.otree hr _
  | none, .node _ _ _, _, h, _ => h.elim
  | some _, .empty, _, h, _ => h.elim

end MiniRust
