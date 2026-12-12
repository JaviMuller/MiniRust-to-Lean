import MiniRustLean.Library.Option

/-!
# `Vec<i64>`'s basic methods, in every program

Summaries of `Vec::<i64>::new`, `len`, and `Index::index`/`IndexMut::index_mut` (bundles in this
file, fns 18, 23, 22 and 24 of `rust/lib.json`). A `Vec<i64>` is 24 bytes (`vecHdr`): the
capacity at offset 0, the buffer pointer at 8 and the length at 16. Like the `Option` helpers,
the methods that take `&self`/`&mut self` reach the `Vec` at any offset `dl.length` of any
allocation `kx`; the load of a field at offset `c` inside it needs the local simp lemmas below
(`Int.toNat_add_add_sub`, `List.drop_length_add`, `Nat.add_sub_add_left`).

`len` assumes (`Assume` intrinsic, UB otherwise) that the length is at most `isize::MAX / 8`;
`index`/`index_mut` need `i < len` (otherwise they panic) and a buffer that is a live heap
allocation of at least `8 * len` bytes (the slice reference they make must be dereferenceable).
The buffer pointer of an empty `Vec` is dangling (address 8, no provenance): `vecHdr` takes the
pointer's bytes as a list, so `len` holds for any pointer bytes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `drop` past a prefix (a field after the prefix `dl`). -/
theorem List.drop_length_add {α} (l₁ l₂ : List α) (i : Nat) :
    (l₁ ++ l₂).drop (l₁.length + i) = l₂.drop i := by
  simp [List.drop_append]

theorem List.drop_add_length {α} (l₁ l₂ : List α) (i : Nat) :
    (l₁ ++ l₂).drop (i + l₁.length) = l₂.drop i := by
  rw [Nat.add_comm]; exact List.drop_length_add l₁ l₂ i

/-- The offset of a field at `c` inside a value at offset `n` of an allocation at `a`. -/
theorem Int.toNat_add_add_sub (a : Int) (n : Nat) (c : Int) (hc : 0 ≤ c) :
    (a + ↑n + c - a).toNat = n + c.toNat := by omega

attribute [local minirust_simps] Int.toNat_add_add_sub Nat.add_sub_add_left List.drop_length_add List.drop_add_length List.drop_left List.take_left' List.drop_append_of_le_length
  List.take_append_of_le_length List.drop_length List.take_length

/-- The 24 bytes of a `Vec<i64>`: capacity `cap`, buffer pointer bytes `p`, length `n`. -/
def vecHdr (cap : Int) (p : List (AbstractByte BasicProvenance)) (n : Int) :
    List (AbstractByte BasicProvenance) :=
  (u64Bytes cap).toList ++ p ++ (u64Bytes n).toList

-- `Vec::<i64>::len(&self)`.
minirust_library VecLen from "rust/lib.json" fn 23

/-- `Vec::<i64>::len`'s frame right after the `Call` (block 1 is its start block). -/
def vecLenFrame (ns : VecLen.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecLen.Vec_len ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- **`Vec::<i64>::len(&self)`** with `self` pointing to a `Vec` of length `n` (offset `dl.length`
of allocation `kx`): returns `n`; nothing else changes. -/
theorem vecLen_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecLen.Names) (hb : VecLen.Body prog ns) (hp : VecLen.Ptrs fp ns)
    (n : Int) (hn : 0 ≤ n) (hn' : n ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (cap : Int) (p0 p1 p2 p3 p4 p5 p6 p7 : AbstractByte BasicProvenance),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap [p0, p1, p2, p3, p4, p5, p6, p7] n ++ dr).toArray, ax, 8,
        kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes n) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (vecLenFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr cap p0 p1 p2 p3 p4 p5 p6 p7
    hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1'' hX hdl hax hrk
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  simp only [vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [vecLenFrame, soloMachine, ptrBytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_run 24
  minirust_return

-- `<Vec<i64> as Index<usize>>::index(&self, i)` and `IndexMut::index_mut(&mut self, i)`.
minirust_library VecIndex from "rust/lib.json" fn 22
minirust_library VecIndexMut from "rust/lib.json" fn 24

/-- `Index::index`'s frame right after the `Call` (block 6 is its start block). -/
def vecIndexFrame (ns : VecIndex.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecIndex.Vec_index ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- `IndexMut::index_mut`'s frame right after the `Call` (block 6 is its start block). -/
def vecIndexMutFrame (ns : VecIndexMut.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecIndexMut.Vec_index_mut ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **`<Vec<i64> as Index<usize>>::index(&self, i)`** for `i < n`: returns `&buf[i]`, the
address `ab + 8 * i` in the buffer allocation `kb`; nothing else changes. -/
theorem vecIndex_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIndex.Names) (hb : VecIndex.Body prog ns) (hp : VecIndex.Ptrs fp ns)
    (n i : Int) (hi : 0 ≤ i) (hin : i < n) (hn' : n ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (cap : Int) (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → 8 * n ≤ db.length →
      BoxAddr ab db.length →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + 8 * i)).toArray cf callers
          nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc (vecIndexFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr cap kb ab db
    hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hdl hax hrk hB hbn hab
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hB' : ∀ hh : kb < pre.length, pre[kb] = ⟨db.toArray, ab, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hB)
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hb0, hb1, hb2⟩ := hab
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [vecIndexFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_run 24
  rw [show (ab + i * 8) % 18446744073709551616 = ab + 8 * i by omega]
  minirust_return

/-- **`<Vec<i64> as IndexMut<usize>>::index_mut(&mut self, i)`**: as `vecIndex_summary`. -/
theorem vecIndexMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecIndexMut.Names) (hb : VecIndexMut.Body prog ns) (hp : VecIndexMut.Ptrs fp ns)
    (n i : Int) (hi : 0 ≤ i) (hin : i < n) (hn' : n ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (cap : Int) (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r →
      pre[kb]? = some ⟨db.toArray, ab, 8, .Heap, true, ()⟩ → 8 * n ≤ db.length →
      BoxAddr ab db.length →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + 8 * i)).toArray cf callers
          nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc (vecIndexMutFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr cap kb ab db
    hk hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hdl hax hrk hB hbn hab
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB).1
  have hB' : ∀ hh : kb < pre.length, pre[kb] = ⟨db.toArray, ab, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hB)
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hb0, hb1, hb2⟩ := hab
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  simp only [vecIndexMutFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  minirust_run 24
  rw [show (ab + i * 8) % 18446744073709551616 = ab + 8 * i by omega]
  minirust_return

/-- A 24-byte return place (`Vec<i64>`), its bytes variables. -/
theorem RetSlot.elim24 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 24 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23,
      r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
        b17, b18, b19, b20, b21, b22, b23], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
        b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
     b20, b21, b22, b23], _, h1, h2 =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23, hr, h1, h2⟩

-- `Vec::<i64>::new()`.
minirust_library VecNew from "rust/lib.json" fn 18

/-- `Vec::<i64>::new`'s frame right after the `Call` (block 2 is its start block). -/
def vecNewFrame (ns : VecNew.Names) (k : Nat) (x0 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecNew.Vec_new ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`Vec::<i64>::new()`**: returns the empty `Vec` (capacity 0, dangling pointer 8, length
0); nothing else changes. -/
theorem vecNew_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecNew.Names) (hb : VecNew.Body prog ns) (hp : VecNew.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (u64Bytes 8).toList 0).toArray cf
          callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩])
          acc (vecNewFrame ns k x0 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  simp only [vecNewFrame, vecHdr, u64Bytes, soloMachine, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  minirust_return

end MiniRust.Library
