import MiniRustLean.Library.VecPush
import MiniRustLean.Proof.RefCall
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.IntVar

/-!
# `clone` and `is_zero` of the scalar types

What `vec![x; n]` and `Vec::resize` ask of the element type (`RefCallTo`, `Proof/RefCall.lean`), for the integer types, `bool`,
`char` and `Option` of an integer type.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `<T as IsZero>::is_zero(&self)`: of an integer type, `bool`, `char`, an `Option` of an integer type.
minirust_generic_library IsZeroInt from "rust/vec6.json" fn 71 also 79, 87, 95, 103, 111
minirust_library IsZeroBool from "rust/vec6.json" fn 119
minirust_library IsZeroChar from "rust/vec6.json" fn 127
minirust_generic_library IsZeroOptInt from "rust/vec6.json" fn 135 also 143
-- `<T as Clone>::clone(&self)`: of a scalar type (a copy), an `Option` of an integer type.
minirust_generic_library ScalarClone from "rust/vec6.json" fn 159 also 170, 178, 186, 194, 202, 210, 218
minirust_generic_library OptIntClone from "rust/vec6.json" fn 226 also 234


/-- An integer that fits, as `TypedBytes`. -/
theorem TypedBytes.int {it : IntType} {x : Int} {bs : Bytes} (h : encodeInt it x = .ok bs) (h0 : 0 < it.size) :
    TypedBytes (.Int it) (.Int x) bs where
  decode := (TypedAt.int [] h h0).decode
  encode := (TypedAt.int [] h h0).encode
  check m := by
    have := (Entry.decodeInt_of_encode h h0).2
    simp [Machine.check_value, this, ensureElseUB]; rfl
  abi := (TypedAt.int [] h h0).abi
  retag := (TypedAt.int [] h h0).retag

theorem TypedBytes.bool (b : Bool) : TypedBytes .Bool (.Bool b) [.Init (if b then 1 else 0) none] := by
  cases b <;> minirust_typed_bytes


/-- **`<T as Clone>::clone(&self)`** of a scalar type `T` (an integer type, `bool`, `char`): the bytes of the value. -/
theorem scalarClone_refCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ScalarClone.Names) (pt : Ty) (sz : Nat) (hb : ScalarClone.Body prog ns pt sz) (hp : ScalarClone.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign sz) (hpt : pt.layout T = .Sized sz sz)
    (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl) :
    RefCallTo o prog gp fp vp ns.impls_clone sz sz pt sz sz pl pl := by
  refine ⟨hp.impls_clone, _, _, _, _, rfl, hb.impls_clone, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr hk hslot hr h0 h1 hK hma had hkr
  subst hk
  minirust_open hb hp
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  have e0 : (0 : Int) < sz := by exact_mod_cast hal.pos
  have e1 : (sz : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  subst hl
  obtain ⟨had0, had1, had2⟩ := had
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, List.append_assoc] at hK ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk | minirust_exit)


/-- **`<T as IsZero>::is_zero(&self)`** of an integer type: whether the value is 0. -/
theorem isZeroInt_refCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IsZeroInt.Names) (sg : Signedness) (sz : Nat) (hb : IsZeroInt.Body prog ns sg sz) (hp : IsZeroInt.Ptrs fp ns)
    (hg : ∃ (a : Int) (k : Nat), List.lookup ns.g0 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ 0 < a ∧ a < 18446744073709551616)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign sz) (hpt : (Ty.Int ⟨sg, sz⟩).layout T = .Sized sz sz)
    (x : Int) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes (.Int ⟨sg, sz⟩) (.Int x) pl) :
    RefCallTo o prog gp fp vp ns.i64_is_zero sz sz .Bool 1 1 pl [.Init (if x = 0 then 1 else 0) none] := by
  refine ⟨hp.i64_is_zero, _, _, _, _, rfl, hb.i64_is_zero, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr hk hslot hr h0 h1 hK hma had hkr
  subst hk
  obtain ⟨ga, kg, hgq, hgq0, hgq1⟩ := hg
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have e0 : (0 : Int) < sz := by exact_mod_cast hal.pos
  have e1 : (sz : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  subst hl
  have hdv : (pl.length + pl.length - 1) / pl.length = 1 := by
    rw [Nat.div_eq_iff hsz]; omega
  have hup : (pl.length + pl.length - 1) / pl.length * pl.length = pl.length := by rw [hdv, Nat.one_mul]
  have hup' : ((pl.length + pl.length - 1 : Nat) : Int) / (pl.length : Int) * (pl.length : Int) = pl.length := by
    exact_mod_cast hup
  clear hdv
  obtain ⟨had0, had1, had2⟩ := had
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, List.append_assoc] at hK ⊢
  by_cases hx : x = 0
  · subst hx
    minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)
  · minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)


/-- **`<T as IsZero>::is_zero(&self)`** of `bool`: whether the value is `false`. -/
theorem isZeroBool_refCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IsZeroBool.Names) (hb : IsZeroBool.Body prog ns) (hp : IsZeroBool.Ptrs fp ns)
    (hg : ∃ (a : Int) (k : Nat), List.lookup ns.g6 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ 0 < a ∧ a < 18446744073709551616)
    (b : Bool) :
    RefCallTo o prog gp fp vp ns.bool_is_zero 1 1 .Bool 1 1 [.Init (if b then 1 else 0) none] [.Init (if b = false then 1 else 0) none] := by
  refine ⟨hp.bool_is_zero, _, _, _, _, rfl, hb.bool_is_zero, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr hk hslot hr h0 h1 hK hma had hkr
  subst hk
  obtain ⟨ga, kg, hgq, hgq0, hgq1⟩ := hg
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  obtain ⟨had0, had1, had2⟩ := had
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, List.append_assoc] at hK ⊢
  cases b
  · simp only [Bool.false_eq_true, ite_false, ite_true] at hK ⊢
    minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)
  · simp only [Bool.true_eq_false, ite_false, ite_true] at hK ⊢
    minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)


/-- **`<T as IsZero>::is_zero(&self)`** of `char`: whether it is the character 0. -/
theorem isZeroChar_refCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IsZeroChar.Names) (hb : IsZeroChar.Body prog ns) (hp : IsZeroChar.Ptrs fp ns)
    (hg : ∃ (a : Int) (k : Nat), List.lookup ns.g7 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ 0 < a ∧ a < 18446744073709551616)
    (x : Int) (pl : Bytes) (hl : pl.length = 4) (hT : TypedBytes (.Int ⟨.Unsigned, 4⟩) (.Int x) pl) :
    RefCallTo o prog gp fp vp ns.char_is_zero 4 4 .Bool 1 1 pl [.Init (if x = 0 then 1 else 0) none] := by
  refine ⟨hp.char_is_zero, _, _, _, _, rfl, hb.char_is_zero, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr hk hslot hr h0 h1 hK hma had hkr
  subst hk
  obtain ⟨ga, kg, hgq, hgq0, hgq1⟩ := hg
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  obtain ⟨p0, p1, p2, p3, rfl⟩ : ∃ p0 p1 p2 p3, pl = [p0, p1, p2, p3] := by
    match pl, hl with
    | [p0, p1, p2, p3], _ => exact ⟨p0, p1, p2, p3, rfl⟩
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨had0, had1, had2⟩ := had
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, List.append_assoc] at hK ⊢
  by_cases hx : x = 0
  · subst hx
    minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)
  · minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)


/-- **`<T as IsZero>::is_zero(&self)`** of an `Option` of an integer type: whether it is `None` (the tag `t` is 0). -/
theorem isZeroOptInt_refCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IsZeroOptInt.Names) (sg : Signedness) (hb : IsZeroOptInt.Body prog ns sg) (hp : IsZeroOptInt.Ptrs fp ns)
    (t : Int) (ht : t = 0 ∨ t = 1) (pl : Bytes) (hl : pl.length = 8) :
    RefCallTo o prog gp fp vp ns.Option_is_zero 16 8 .Bool 1 1 ((u64Bytes t).toList ++ pl) [.Init (if t = 0 then 1 else 0) none] := by
  refine ⟨hp.Option_is_zero, _, _, _, _, rfl, hb.Option_is_zero, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr hk hslot hr h0 h1 hK hma had hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  simp only [List.length_append, u64Bytes, List.length_cons, List.length_nil, hl] at had
  obtain ⟨had0, had1, had2⟩ := had
  minirust_facts
  rcases ht with rfl | rfl
  all_goals
    simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append, List.append_assoc] at hK ⊢
    minirust_run 60 then (first | minirust_return | minirust_return_junk | minirust_exit)


/-- `Option` of an integer type of 8 bytes. -/
abbrev optIntTy (sg : Signedness) : Ty :=
  .Enum
    [(0, .mk (.Tuple [] ⟨16, 8, none⟩ none) [(0, (⟨.Unsigned, 8⟩, 0))]),
      (1, .mk (.Tuple [(8, .Int ⟨sg, 8⟩)] ⟨16, 8, none⟩ none) [(0, (⟨.Unsigned, 8⟩, 1))])]
    ⟨.Signed, 8⟩
    (.Branch 0 ⟨.Unsigned, 8⟩ .Invalid [((0, 1), .Known 0), ((1, 2), .Known 1)])
    16 8


/-- **`<Option<T> as Clone>::clone(&self)`** of an integer type `T` of 8 bytes, `None`. -/
theorem optIntClone_none_refCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptIntClone.Names) (sg : Signedness) (hb : OptIntClone.Body prog ns sg) (hp : OptIntClone.Ptrs fp ns) :
    RefCallTo o prog gp fp vp ns.Option_clone 16 8 (optIntTy sg) 16 8 ((u64Bytes 0).toList ++ List.replicate 8 .Uninit)
      ((u64Bytes 0).toList ++ List.replicate 8 .Uninit) := by
  refine ⟨hp.Option_clone, _, _, _, _, rfl, hb.Option_clone, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr hk hslot hr h0 h1 hK hma had hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  simp only [List.length_append, List.length_replicate, u64Bytes, List.length_cons, List.length_nil] at had
  obtain ⟨had0, had1, had2⟩ := had
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hK ⊢
  minirust_run 60 then (first | minirust_return | minirust_return_junk | minirust_exit)


/-- **`<Option<T> as Clone>::clone(&self)`** of an integer type `T` of 8 bytes, `Some(x)`. -/
theorem optIntClone_some_refCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptIntClone.Names) (sg : Signedness) (hb : OptIntClone.Body prog ns sg) (hp : OptIntClone.Ptrs fp ns)
    (x : Int) (pl : Bytes) (hl : pl.length = 8) (hT : TypedBytes (.Int ⟨sg, 8⟩) (.Int x) pl) :
    RefCallTo o prog gp fp vp ns.Option_clone 16 8 (optIntTy sg) 16 8 ((u64Bytes 1).toList ++ pl)
      ((u64Bytes 1).toList ++ pl) := by
  refine ⟨hp.Option_clone, _, _, _, _, rfl, hb.Option_clone, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl dr hk hslot hr h0 h1 hK hma had hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5 p6 p7, pl = [p0, p1, p2, p3, p4, p5, p6, p7] := by
    match pl, hl with
    | [p0, p1, p2, p3, p4, p5, p6, p7], _ => exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  simp only [List.length_append, u64Bytes, List.length_cons, List.length_nil] at had
  obtain ⟨had0, had1, had2⟩ := had
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hK ⊢
  minirust_run 60 then (first | minirust_return | minirust_return_junk | minirust_exit)


end MiniRust.Library
