import MiniRustLean.Library.DropBox
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.DropSliceNop
import MiniRustLean.Library.DropSliceGlue
import MiniRustLean.Proof.EntryOwned

/-!
# The drop of an owned value of any type

`DropsV n sz r`: the drop glue `n` drops the values that `r` lays out, where `r` is the predicate the entry lemma uses
for the value (`Proof/EntryOwned.lean`: `StructV`, `VariantV`, `Rep.box … evalR`, `Rep.vec`): called on such a value,
it kills the allocations of the value's footprint and changes nothing else. One lemma per type constructor:

* `DropsV.struct` for a struct or tuple with one, two or three fields that need a drop (`glue_fields1`, `2`, `3`), and
  `DropsV.fields` for an enum (`Library/DropEnum.lean`): the other fields own nothing (`NoIds`);
* `DropsV.box`, `DropsV.optBox_none`, `DropsV.optBox_some`;
* `DropsV.vec`, from the drop of the slice of the elements: `DropsSliceV.nop` for elements without a drop,
  `DropsSliceV.glue` for elements with one.

The drop of a recursive type is the theorem by recursion on the value that applies the lemma of each constructor
(`vg-tests/Drop`). `nodeGlue_of_fields` gives the `NodeGlue` of `Library/DropBox.lean` for the nodes of a `Rep.otree`
whose payload owns memory (a node with a `Vec` field and `Option<Box<Node>>` children).
-/

namespace MiniRust.Library

set_option maxRecDepth 10000

open _root_.MiniRust.Entry (RepV FV FieldsV StructV VariantV LocalV GoodV evalR)
open _root_.MiniRust (Ty)

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The glue functions `gs` run one after the other**, each on its field, at its offset from the address `a` in
allocation `kx`, `kx` live with `N` bytes before each. -/
def DropsChain (N kx : Nat) (a : Int) : List (FnName × Nat) → List Allocation → List Allocation → Prop
  | [], pre, post => post = pre
  | g :: gs, pre, post => LiveAt pre kx a N ∧
      ∃ m, DropsTo o prog gp fp vp g.1 kx (a + g.2) pre m ∧ DropsChain N kx a gs m post

/-- **The drop glue `n` of a type of `sz` bytes runs the glue functions `gs`** (of the fields that need a drop, at
their offsets), on a value whose bytes satisfy `P` (its variant, for an enum). -/
def GlueRuns (n : FnName) (sz : Nat) (P : Bytes → Prop) (gs : List (FnName × Nat)) : Prop :=
  ∀ (kx : Nat) (ax : Int) (kd : AllocationKind) (d : Bytes) (off : Nat) (pre post : List Allocation),
    pre[kx]? = some ⟨d.toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax d.length → off % 8 = 0 → off + sz ≤ d.length →
    P ((d.drop off).take sz) → DropsChain o prog gp fp vp d.length kx ax (gs.map fun g => (g.1, off + g.2)) pre post →
    DropsTo o prog gp fp vp n kx (ax + off) pre post

/-- **The drop glue `n` drops the values that `r` lays out** in `sz` bytes: called on such a value, anywhere in an
allocation outside its footprint, it kills the footprint and changes nothing else. -/
def DropsV (n : FnName) (sz : Nat) (r : RepV) : Prop :=
  ∀ (kx : Nat) (ax : Int) (kd : AllocationKind) (d : Bytes) (off : Nat) (pre : List Allocation) (ids : List Nat),
    pre[kx]? = some ⟨d.toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax d.length → off % 8 = 0 → off + sz ≤ d.length →
    r pre ids ((d.drop off).take sz) → ids.Nodup → kx ∉ ids →
    DropsTo o prog gp fp vp n kx (ax + off) pre (killAll pre ids)

/-- **The drop glue `n` of a slice drops the elements `xs`**, laid out by `r` in `sz` bytes each at the start of a
`Vec`'s buffer: it kills their footprints. -/
def DropsSliceV {α : Type} (n : FnName) (sz al : Nat) (r : Rep α) (xs : List α) : Prop :=
  ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (d : Bytes) (ids : List Nat),
    VecBuf sz al pre cap p d → xs.length ≤ cap → Rep.seq sz r pre xs ids (d.take (sz * xs.length)) → ids.Nodup →
    (∀ k a, p = some (k, a) → k ∉ ids) →
    DropsSliceTo o prog gp fp vp n (vecPtr al p) xs.length pre (killAll pre ids)
end

/-- A field for the drop of its struct: its glue function, or `none` for a field without a drop. -/
structure FG where
  f : FV
  g : Option FnName

/-- The glue functions of the fields that need a drop, with their offsets. -/
def FG.glues : List FG → List (FnName × Nat)
  | [] => []
  | ⟨f, none⟩ :: xs => glues xs
  | ⟨f, some n⟩ :: xs => (n, f.off) :: glues xs

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

/-- Dead or not depends on the set of the ids only. -/
theorem killAll_congr {A : List Allocation} {l₁ l₂ : List Nat} (h : ∀ k, k ∈ l₁ ↔ k ∈ l₂) :
    killAll A l₁ = killAll A l₂ := by
  apply List.ext_getElem?; intro i
  simp only [killAll_getElem?, h]

/-- The predicate only holds with an empty footprint: a value that owns nothing. -/
def NoIds (r : RepV) : Prop := ∀ A ids bs, r A ids bs → ids = []

theorem noIds_int {it : IntType} {i : Int} : NoIds (fun A => Rep.int it A i) := fun _ _ _ h => h.1
theorem noIds_bool {b : Bool} : NoIds (fun A => Rep.bool A b) := fun _ _ _ h => h.1
theorem noIds_fields {A : List Allocation} : ∀ {fs : List FV} {ids : List Nat} {bs : Bytes}, (∀ f ∈ fs, NoIds f.r) →
    FieldsV A fs ids bs → ids = []
  | [], _, _, _, h => h
  | f :: fs, _, _, hf, ⟨i₁, i₂, hids, h1, h2⟩ => by
    rw [hids, hf f List.mem_cons_self _ _ _ h1, noIds_fields (fun g hg => hf g (List.mem_cons_of_mem _ hg)) h2]; rfl
theorem noIds_struct {n : Nat} {fs : List FV} (h : ∀ f ∈ fs, NoIds f.r) : NoIds (StructV n fs) :=
  fun _ _ _ hr => noIds_fields h hr.2
theorem noIds_variant {n off : Nat} {tb : Bytes} {fs : List FV} (h : ∀ f ∈ fs, NoIds f.r) : NoIds (VariantV n off tb fs) :=
  fun _ _ _ hr => noIds_fields h hr.2.2

variable (o prog gp fp vp) in
/-- What the drop of a struct of `sz` bytes needs of a field: it reads its footprint only, and has none, or its glue drops it. -/
def FG.Ok (sz : Nat) (x : FG) : Prop :=
  LocalV x.f.r ∧ match x.g with
  | none => NoIds x.f.r
  | some n => DropsV o prog gp fp vp n x.f.τ.sizeN x.f.r ∧ x.f.off % 8 = 0 ∧ x.f.off + x.f.τ.sizeN ≤ sz

theorem DropsChain.append {N kx : Nat} {a : Int} : ∀ {g₁ g₂ : List (FnName × Nat)} {pre m post : List Allocation},
    DropsChain o prog gp fp vp N kx a g₁ pre m → DropsChain o prog gp fp vp N kx a g₂ m post →
    DropsChain o prog gp fp vp N kx a (g₁ ++ g₂) pre post
  | [], _, _, _, _, h₁, h₂ => by cases h₁; exact h₂
  | _ :: _, _, _, _, _, ⟨hL, m', hd, h₁⟩, h₂ => ⟨hL, m', hd, h₁.append h₂⟩

theorem DropsChain.length_eq {N kx : Nat} {a : Int} : ∀ {gs : List (FnName × Nat)} {pre post : List Allocation},
    DropsChain o prog gp fp vp N kx a gs pre post → post.length = pre.length
  | [], _, _, h => by rw [h]
  | _ :: _, _, _, ⟨_, _, hd, h⟩ => h.length_eq.trans hd.length_eq

theorem FG.fields_local {sz : Nat} {xs : List FG} {A A' : List Allocation} {ids : List Nat} {bs : Bytes}
    (hx : ∀ x ∈ xs, x.Ok o prog gp fp vp sz) (hA : ∀ k ∈ ids, A'[k]? = A[k]?) (h : FieldsV A (xs.map (·.f)) ids bs) :
    FieldsV A' (xs.map (·.f)) ids bs :=
  FieldsV.local (fun f hf => by obtain ⟨x, h, rfl⟩ := List.mem_map.mp hf; exact (hx x h).1) hA h

/-- **The drops of a struct's fields, in a row**, kill their footprints. -/
theorem fields_chain {sz kx : Nat} {ax : Int} {kd : AllocationKind} {d : Bytes} {off : Nat} (hax : BoxAddr ax d.length)
    (hoff : off % 8 = 0) (hle : off + sz ≤ d.length) :
    ∀ {xs : List FG} {pre : List Allocation} {ids : List Nat}, (∀ x ∈ xs, x.Ok o prog gp fp vp sz) →
      pre[kx]? = some ⟨d.toArray, ax, 8, kd, true, ()⟩ → FieldsV pre (xs.map (·.f)) ids ((d.drop off).take sz) →
      ids.Nodup → kx ∉ ids →
      DropsChain o prog gp fp vp d.length kx ax ((FG.glues xs).map fun g => (g.1, off + g.2)) pre (killAll pre ids)
  | [], _, _, _, _, h, _, _ => by rw [show _ = [] from h]; rfl
  | ⟨f, none⟩ :: xs, pre, _, hx, hK, ⟨i₁, i₂, hids, h1, h2⟩, hnd, hk => by
    obtain rfl : i₁ = [] := (hx _ List.mem_cons_self).2 _ _ _ h1
    subst hids
    exact fields_chain (xs := xs) hax hoff hle (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hK h2 hnd hk
  | ⟨f, some n⟩ :: xs, pre, _, hx, hK, ⟨i₁, i₂, hids, h1, h2⟩, hnd, hk => by
    subst hids
    obtain ⟨-, hD, h8, hsz⟩ := hx _ List.mem_cons_self
    obtain ⟨hnd1, hnd2, hdj⟩ := List.nodup_append.mp hnd
    have hk1 : kx ∉ i₁ := fun h => hk (List.mem_append_left _ h)
    refine ⟨⟨d, 8, kd, rfl, hK⟩, killAll pre i₁, ?_, ?_⟩
    · refine hD kx ax kd d (off + f.off) pre i₁ hK hax (by dsimp only at h8; omega) (by dsimp only at hsz ⊢; omega) ?_ hnd1 hk1
      dsimp only at h1 hsz
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)] at h1
      exact h1
    · rw [killAll_append_ids]
      have hdj' : ∀ k ∈ i₂, (killAll pre i₁)[k]? = pre[k]? := fun k h2 =>
        killAll_getElem?_of_not_mem fun h1 => hdj k h1 k h2 rfl
      refine fields_chain hax hoff hle (fun x h => hx x (List.mem_cons_of_mem _ h)) (killAll_getElem?_some hk1 hK) ?_ hnd2
        (fun h => hk (List.mem_append_right _ h))
      exact FG.fields_local (fun x h => hx x (List.mem_cons_of_mem _ h)) hdj' h2

/-- **The drop of a struct, a tuple or an enum value** laid out by `r`: from its glue (`GlueRuns`) and the drops of its
fields. For an enum, `P` says which variant the bytes are. -/
theorem DropsV.fields {n : FnName} {sz : Nat} {P : Bytes → Prop} {r : RepV} {xs : List FG}
    (hg : GlueRuns o prog gp fp vp n sz P (FG.glues xs)) (hx : ∀ x ∈ xs, x.Ok o prog gp fp vp sz)
    (hr : ∀ A ids bs, r A ids bs → P bs ∧ FieldsV A (xs.map (·.f)) ids bs) : DropsV o prog gp fp vp n sz r := by
  intro kx ax kd d off pre ids hK hax hoff hle h hnd hk
  obtain ⟨hP, hf⟩ := hr _ _ _ h
  exact hg kx ax kd d off pre _ hK hax hoff hle hP (fields_chain hax hoff hle hx hK hf hnd hk)

/-- **The drop of a struct or tuple** (`StructV`). -/
theorem DropsV.struct {n : FnName} {sz : Nat} {xs : List FG}
    (hg : GlueRuns o prog gp fp vp n sz (fun _ => True) (FG.glues xs)) (hx : ∀ x ∈ xs, x.Ok o prog gp fp vp sz) :
    DropsV o prog gp fp vp n sz (StructV sz (xs.map (·.f))) :=
  .fields hg hx fun _ _ _ h => ⟨trivial, h.2⟩

/-! ### The glue of a struct with one, two or three fields that need a drop -/

theorem glue_fields1 {ns : DropFields1.Names} {pt : List (Nat × Ty)} {sz o1 : Nat} {f1 : Int}
    (hb : DropFields1.Body prog ns pt sz f1) (hp : DropFields1.Ptrs fp ns) (h1 : FieldOff pt f1 o1)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (fun _ => True) [(ns.ptr_drop_in_place_16, o1)] := by
  rintro kx ax kd d off pre post hK hax hoff hle - ⟨hL, _, hd, rfl⟩
  exact dropFields1 o prog gp fp vp ns pt sz f1 o1 hb hp h1 hsz hsz' ho1 kx ax d.length off hax hoff hle pre _ hL
    (by simpa [Int.add_assoc] using hd)

theorem glue_fields2 {ns : DropFields2.Names} {pt : List (Nat × Ty)} {sz o1 o2 : Nat} {f1 f2 : Int}
    (hb : DropFields2.Body prog ns pt sz f1 f2) (hp : DropFields2.Ptrs fp ns) (h1 : FieldOff pt f1 o1)
    (h2 : FieldOff pt f2 o2) (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (fun _ => True)
      [(ns.ptr_drop_in_place_16, o1), (ns.ptr_drop_in_place_78, o2)] := by
  rintro kx ax kd d off pre post hK hax hoff hle - ⟨hL, _, hd, hL2, _, hd2, rfl⟩
  exact dropFields2 o prog gp fp vp ns pt sz f1 f2 o1 o2 hb hp h1 h2 hsz hsz' ho1 ho2 kx ax d.length off hax hoff hle
    pre _ _ hL hL2 (by simpa [Int.add_assoc] using hd) (by simpa [Int.add_assoc] using hd2)

theorem glue_fields3 {ns : DropFields3.Names} {pt : List (Nat × Ty)} {sz o1 o2 o3 : Nat} {f1 f2 f3 : Int}
    (hb : DropFields3.Body prog ns pt sz f1 f3 f2) (hp : DropFields3.Ptrs fp ns) (h1 : FieldOff pt f1 o1)
    (h2 : FieldOff pt f2 o2) (h3 : FieldOff pt f3 o3) (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904)
    (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz) (ho3 : o3 ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (fun _ => True)
      [(ns.ptr_drop_in_place_16, o1), (ns.ptr_drop_in_place_15, o2), (ns.ptr_drop_in_place_78, o3)] := by
  rintro kx ax kd d off pre post hK hax hoff hle - ⟨hL, _, hd, hL2, _, hd2, hL3, _, hd3, rfl⟩
  exact dropFields3 o prog gp fp vp ns pt sz f1 f2 f3 o1 o2 o3 hb hp h1 h2 h3 hsz hsz' ho1 ho2 ho3 kx ax d.length off
    hax hoff hle pre _ _ _ hL hL2 hL3 (by simpa [Int.add_assoc] using hd) (by simpa [Int.add_assoc] using hd2)
    (by simpa [Int.add_assoc] using hd3)

/-! ### `Box<T>` and `Option<Box<T>>` -/

/-- The bytes of a value inside its allocation: before it, its own, after it. -/
theorem split_at (d : Bytes) (off sz : Nat) : d = d.take off ++ (d.drop off).take sz ++ d.drop (off + sz) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- **The drop of a `Box<T>`**, from the drop of `T`. -/
theorem DropsV.box {nb : DropBox.Names} {sz : Nat} {pt : Ty} {r : RepV} (hb : DropBox.Body prog nb sz pt)
    (hp : DropBox.Ptrs fp nb) (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < 4611686018427387904)
    (hr : DropsV o prog gp fp vp nb.ptr_drop_in_place_30 sz r) :
    DropsV o prog gp fp vp nb.ptr_drop_in_place 8 (fun A => Rep.box sz 8 evalR A r) := by
  intro kx ax kd d off pre ids hK hax hoff hle h hnd hk
  obtain ⟨kn, an, dn, ids', rfl, hbs, hN, ha1, ha2, ha3, hd, hr'⟩ := h
  obtain ⟨hkn, hnd⟩ := List.nodup_cons.mp hnd
  obtain ⟨hxn, hkx⟩ := not_or.mp (mt List.mem_cons.mpr hk)
  have han : BoxAddr an sz := ⟨by exact_mod_cast ha1, ha2, ha3⟩
  have h1 := hr kn an .Heap dn 0 pre ids' hN (by rw [hd]; exact han) rfl (by omega)
    (by rw [List.drop_zero, List.take_of_length_le (by omega)]; exact hr') hnd hkn
  simp only [Nat.cast_zero, Int.add_zero] at h1
  have e := split_at d off 8
  rw [hbs] at e
  rw [e] at hK
  have hl1 : (d.take off).length = off := by simp; omega
  have hl2 : (d.drop (off + 8)).length = d.length - (off + 8) := by simp
  have hN1 := killAll_getElem?_some hkn hN
  have h2 := dropBox o prog gp fp vp nb sz pt hb hp hpt h0 h62 kx kn ax an 8 8 kd kd _ _ _ _ dn pre _
    hK (killAll_getElem?_some hkx hK) rfl rfl (by rw [hl1]; exact hoff)
    (by rw [hl1, hl2]; obtain ⟨h1, h2, h3⟩ := hax; exact ⟨h1, h2, by omega⟩) hxn ⟨dn, 8, .Heap, hd, hN⟩ hd hN1 han h1
  rw [hl1] at h2
  have he : killAll pre (kn :: ids') = (killAll pre ids').set kn ⟨dn.toArray, an, 8, .Heap, false, ()⟩ := by
    simp only [killAll]
    rw [List.modify_of_getElem? _ hN1]
  rw [he]
  exact h2

theorem goodV_none : GoodV fun _ ids bs => ids = [] ∧ bs = optPtrBytes none :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ h k hk => by rw [h.1] at hk; cases hk⟩

/-- **The drop of `None`** of an `Option<Box<T>>`. -/
theorem DropsV.optBox_none {no : DropOptBox.Names} {sz : Nat} (hb : DropOptBox.Body prog no sz)
    (hp : DropOptBox.Ptrs fp no) :
    DropsV o prog gp fp vp no.ptr_drop_in_place 8 (fun _ ids bs => ids = [] ∧ bs = optPtrBytes none) := by
  rintro kx ax kd d off pre ids hK hax hoff hle ⟨rfl, hbs⟩ - -
  have e := split_at d off 8
  rw [hbs] at e
  rw [e] at hK
  have hl1 : (d.take off).length = off := by simp; omega
  have hl2 : (d.drop (off + 8)).length = d.length - (off + 8) := by simp
  have := dropOptBox_none o prog gp fp vp no sz hb hp kx ax 8 kd _ _ pre hK (by rw [hl1]; exact hoff)
    (by rw [hl1, hl2]; obtain ⟨h1, h2, h3⟩ := hax; exact ⟨h1, h2, by omega⟩)
  rw [hl1] at this
  exact this

/-- **The drop of `Some(b)`** of an `Option<Box<T>>`: the drop of `b`. -/
theorem DropsV.optBox_some {no : DropOptBox.Names} {sz : Nat} {r : RepV} (hb : DropOptBox.Body prog no sz)
    (hp : DropOptBox.Ptrs fp no) (h0 : 0 < sz)
    (hr : DropsV o prog gp fp vp no.ptr_drop_in_place_13 8 (fun A => Rep.box sz 8 evalR A r)) :
    DropsV o prog gp fp vp no.ptr_drop_in_place 8 (fun A => Rep.box sz 8 evalR A r) := by
  intro kx ax kd d off pre ids hK hax hoff hle h hnd hk
  have h1 := hr kx ax kd d off pre ids hK hax hoff hle h hnd hk
  obtain ⟨kn, an, dn, ids', rfl, hbs, hN, ha1, ha2, ha3, hd, hr'⟩ := h
  have e := split_at d off 8
  rw [hbs] at e
  rw [e] at hK
  have hl1 : (d.take off).length = off := by simp; omega
  have hl2 : (d.drop (off + 8)).length = d.length - (off + 8) := by simp
  have := dropOptBox_some o prog gp fp vp no sz hb hp kx kn ax an 8 kd _ _ pre _ hK (by rw [hl1]; exact hoff)
    (by rw [hl1, hl2]; obtain ⟨h1, h2, h3⟩ := hax; exact ⟨h1, h2, by omega⟩) h0 ⟨by exact_mod_cast ha1, ha2, ha3⟩
    (by rw [hl1]; exact h1)
  rw [hl1] at this
  exact this

/-! ### `Vec<T>` -/

theorem noIds_seq {α : Type} {e : Nat} {r : Rep α} {A : List Allocation} : ∀ {xs : List α} {ids : List Nat} {bs : Bytes},
    (∀ x ∈ xs, NoIds fun A => r A x) → Rep.seq e r A xs ids bs → ids = []
  | [], _, _, _, h => h.1
  | x :: xs, _, _, hx, ⟨_, i₁, i₂, hids, h1, h2⟩ => by
    rw [hids, hx x List.mem_cons_self _ _ _ h1, noIds_seq (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2]; rfl

/-- Elements without a drop. -/
theorem DropsSliceV.nop {α : Type} {r : Rep α} {xs : List α} {ns : DropSliceNop.Names} {pt : Ty} {sz al : Nat}
    (hb : DropSliceNop.Body prog ns pt sz al) (hp : DropSliceNop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) (hx : ∀ x ∈ xs, NoIds fun A => r A x) :
    DropsSliceV o prog gp fp vp ns.ptr_drop_in_place sz al r xs := by
  intro pre p cap d ids hB hle h _ _
  obtain rfl := noIds_seq hx h
  exact dropSliceNop o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre p cap xs.length d hB (by omega) (by omega)

/-- **The drop of a `Vec<T>`**, from the drop of the slice of its elements. -/
theorem DropsV.vec {α : Type} {r : Rep α} {xs : List α} {ns : DropVec.Names} {sz al : Nat}
    (hb : DropVec.Body prog ns sz al) (hp : DropVec.Ptrs fp ns) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) (hs : DropsSliceV o prog gp fp vp ns.ptr_drop_in_place_103 sz al r xs) :
    DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (fun A => Rep.vec sz al r A xs) := by
  intro kx ax kd d off pre ids hK hax hoff hle h hnd hk
  obtain ⟨cap, p, dv, ids', hlen, hB, hbs, rfl, hr⟩ := Rep.vec_iff.mp h
  obtain ⟨-, hnd', hdj⟩ := List.nodup_append.mp hnd
  have hkx : kx ∉ ids' := fun h => hk (List.mem_append_right _ h)
  have hkb : ∀ k a, p = some (k, a) → k ∉ ids' := by
    rintro k a rfl hm; exact hdj k (by simp) k hm rfl
  have hxn : ∀ k a, p = some (k, a) → kx ≠ k := by
    rintro k a rfl rfl; exact hk (by simp)
  have h1 := hs pre p cap dv ids' hB hlen hr hnd' hkb
  have hB1 : VecBuf sz al (killAll pre ids') cap p dv := hB.frame fun k a hp =>
    killAll_getElem?_of_not_mem (hkb k a hp)
  have e := split_at d off 24
  rw [hbs] at e
  rw [e] at hK
  have hl1 : (d.take off).length = off := by simp; omega
  have hl2 : (d.drop (off + 24)).length = d.length - (off + 24) := by simp
  have h2 := dropVec o prog gp fp vp ns sz al hb hp hsz hsz2 hal kx ax kd kd _ _ _ _ pre _ p cap xs.length dv
    hK (killAll_getElem?_some hkx hK) rfl rfl (by rw [hl1]; exact hoff)
    (by rw [hl1, hl2]; obtain ⟨h1, h2, h3⟩ := hax; exact ⟨h1, h2, by omega⟩) hxn (by omega) (by omega) hB1 h1
  rw [hl1] at h2
  convert h2 using 1
  rcases p with _ | ⟨kb, ab⟩
  · rfl
  · simp only [Option.map_some, Option.toList_some, List.singleton_append, killAll, vecFree]
    rw [List.modify_of_getElem? _ hB1.2.2.1]

/-! ### Nodes of a `Rep.otree` with a payload that owns memory -/

theorem DropsSeq.chain {n : FnName} {sz kx : Nat} {a : Int} : ∀ {offs : List Nat} {pre post : List Allocation},
    DropsSeq o prog gp fp vp n sz kx a offs pre post → DropsChain o prog gp fp vp sz kx a (offs.map (n, ·)) pre post
  | [], _, _, h => h
  | _ :: _, _, _, ⟨hL, m, hd, h⟩ => ⟨hL, m, hd, h.chain⟩

/-- **The node glue (`NodeGlue`) of a payload that owns memory**, such as a node with a `Vec` field: the node's glue
runs the glue of the payload's fields declared before the children (`xb`), then the children's, then that of the
fields after them (`xa`). -/
theorem nodeGlue_of_fields {nT nO : FnName} {α : Type} {p : Option (Nat × Int) → Rep α} {offs : List Nat} {sz : Nat}
    {gb ga : List (FnName × Nat)}
    (hg : GlueRuns o prog gp fp vp nT sz (fun _ => True) (gb ++ offs.map (nO, ·) ++ ga))
    (h : ∀ par A a i d, p par A a i d → d.length = sz → ∃ xb xa ib ia, FG.glues xb = gb ∧ FG.glues xa = ga ∧
      (∀ x ∈ xb, x.Ok o prog gp fp vp sz) ∧ (∀ x ∈ xa, x.Ok o prog gp fp vp sz) ∧ i.Perm (ib ++ ia) ∧
      FieldsV A (xb.map (·.f)) ib d ∧ FieldsV A (xa.map (·.f)) ia d) :
    NodeGlue o prog gp fp vp nT nO p offs sz := by
  intro pre par kn an d a i₀ ics hN hd han hp hnd hkn hs
  obtain ⟨xb, xa, ib, ia, rfl, rfl, hxb, hxa, hi, hfb, hfa⟩ := h _ _ _ _ _ hp hd
  subst hd
  replace hnd := (hi.append_right ics).nodup_iff.mp hnd
  have hkn' : kn ∉ (ib ++ ia) ++ ics := fun h => hkn ((hi.append_right ics).mem_iff.mpr h)
  simp only [List.mem_append, not_or] at hkn'
  obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hkn'
  obtain ⟨hnd1, hnd3, hdj1⟩ := List.nodup_append.mp hnd
  obtain ⟨hnd1, hnd2, hdj2⟩ := List.nodup_append.mp hnd1
  have e0 : ∀ gs : List (FnName × Nat), (gs.map fun g => (g.1, 0 + g.2)) = gs := fun gs => by simp
  have e1 : (d.drop 0).take d.length = d := by simp
  have c1 := fields_chain (sz := d.length) (off := 0) han rfl (by omega) hxb hN (by rw [e1]; exact hfb) hnd1 hk1
  have c2 := (hs (killAll pre ib) fun k hk => killAll_getElem?_of_not_mem fun h => by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hk1 h
    · exact hdj1 k (List.mem_append_left _ h) k hk rfl).chain
  have c3 := fields_chain (sz := d.length) (off := 0) (pre := killAll (killAll pre ib) ics) han rfl (by omega) hxa
    (killAll_getElem?_some hk3 (killAll_getElem?_some hk1 hN))
    (by
      rw [e1]
      refine FG.fields_local hxa (fun k hk => ?_) hfa
      rw [killAll_getElem?_of_not_mem fun h => hdj1 k (List.mem_append_right _ hk) k h rfl,
        killAll_getElem?_of_not_mem fun h => hdj2 k h k hk rfl]) hnd2 hk2
  rw [e0] at c1 c3
  have := hg kn an .Heap d 0 pre _ hN han rfl (by omega) trivial (by rw [e0]; exact (c1.append c2).append c3)
  rw [← killAll_append_ids, ← killAll_append_ids] at this
  simp only [Nat.cast_zero, Int.add_zero] at this
  rwa [killAll_congr (l₂ := ib ++ (ics ++ ia)) fun k => by simp only [List.mem_append, hi.mem_iff]; tauto]

end
/-! ### The slice of a `Vec`'s elements -/

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem seq_local {α : Type} {r : Rep α} {sz : Nat} {A A' : List Allocation} : ∀ {xs : List α} {ids : List Nat} {bs : Bytes},
    (∀ x ∈ xs, LocalV (fun A => r A x)) → (∀ k ∈ ids, A'[k]? = A[k]?) → Rep.seq sz r A xs ids bs → Rep.seq sz r A' xs ids bs
  | [], _, _, _, _, h => h
  | _ :: _, _, _, hx, hk, ⟨hl, i₁, i₂, hids, h1, h2⟩ => by
    subst hids
    exact ⟨hl, i₁, i₂, rfl, hx _ List.mem_cons_self _ _ _ _ (fun k h => hk k (List.mem_append_left _ h)) h1,
      seq_local (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (fun k h => hk k (List.mem_append_right _ h)) h2⟩

/-- **The drops of the elements of a buffer, in a row**, kill their footprints. -/
theorem seq_row {α : Type} {r : Rep α} {n : FnName} {sz kb : Nat} {ab : Int} {kd : AllocationKind} {d : Bytes}
    (hab : BoxAddr ab d.length) (hsa : sz % 8 = 0) :
    ∀ {xs : List α} {i : Nat} {pre : List Allocation} {ids : List Nat},
      (∀ x ∈ xs, LocalV (fun A => r A x) ∧ DropsV o prog gp fp vp n sz fun A => r A x) →
      pre[kb]? = some ⟨d.toArray, ab, 8, kd, true, ()⟩ → sz * i + sz * xs.length ≤ d.length →
      Rep.seq sz r pre xs ids ((d.drop (sz * i)).take (sz * xs.length)) → ids.Nodup → kb ∉ ids →
      DropsRow o prog gp fp vp n sz kb ab d.length xs.length i pre (killAll pre ids)
  | [], _, _, _, _, _, _, h, _, _ => by rw [show _ = [] from h.1]; rfl
  | x :: xs, i, pre, _, hx, hK, hle, ⟨_, i₁, i₂, hids, h1, h2⟩, hnd, hk => by
    subst hids
    obtain ⟨hnd1, hnd2, hdj⟩ := List.nodup_append.mp hnd
    have hk1 : kb ∉ i₁ := fun h => hk (List.mem_append_left _ h)
    have e1 : sz * (x :: xs).length = sz + sz * xs.length := by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    have e2 : sz * (i + 1) = sz * i + sz := Nat.mul_succ ..
    have e3 : (sz * i) % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
    rw [e1] at hle h1 h2
    refine ⟨⟨d, 8, kd, rfl, hK⟩, killAll pre i₁, ?_, ?_⟩
    · rw [show ab + (i : Int) * sz = ab + ((sz * i : Nat) : Int) by rw [Nat.cast_mul, Int.mul_comm]]
      refine (hx x List.mem_cons_self).2 kb ab kd d (sz * i) pre i₁ hK hab e3 (by omega) ?_ hnd1 hk1
      rwa [List.take_take, Nat.min_eq_left (by omega)] at h1
    · rw [killAll_append_ids]
      have hdj' : ∀ k ∈ i₂, (killAll pre i₁)[k]? = pre[k]? := fun k h2 =>
        killAll_getElem?_of_not_mem fun h1 => hdj k h1 k h2 rfl
      have := seq_row (i := i + 1) hab hsa (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (killAll_getElem?_some hk1 hK)
        (by rw [e2]; omega) (ids := i₂) (xs := xs) (by
          rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, ← e2] at h2
          exact seq_local (fun y hy => (hx y (List.mem_cons_of_mem _ hy)).1) hdj' h2) hnd2
        (fun h => hk (List.mem_append_right _ h))
      exact_mod_cast this

/-- **The drop of the slice of a `Vec`'s elements that need a drop**, from the drops of the elements. The hypothesis
is about the elements of `xs`, so that a recursive type can use it by recursion. -/
theorem DropsSliceV.glue {α : Type} {r : Rep α} {xs : List α} {ns : DropSlice.Names} {pt : Ty} {sz : Nat}
    (hb : DropSlice.Body prog ns pt sz) (hp : DropSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8)
    (hsz : 0 < sz) (hsa : sz % 8 = 0)
    (hx : ∀ x ∈ xs, LocalV (fun A => r A x) ∧ DropsV o prog gp fp vp ns.ptr_drop_in_place_25 sz fun A => r A x) :
    DropsSliceV o prog gp fp vp ns.ptr_drop_in_place sz 8 r xs := by
  intro pre p cap d ids hB hle h hnd hk
  refine dropSlice o prog gp fp vp ns pt sz hb hp hpt hsz hsa pre _ p cap xs.length d hB hle ?_ ?_
  · rintro kb ab rfl
    obtain ⟨-, -, hK, hab, hdl⟩ := hB
    have := seq_row (i := 0) (o := o) (gp := gp) (vp := vp) hab hsa hx hK
      (by rw [Nat.mul_zero, Nat.zero_add, hdl]; exact Nat.mul_le_mul_left _ hle)
      (by rw [Nat.mul_zero, List.drop_zero]; exact h) hnd (hk kb ab rfl)
    exact_mod_cast this
  · rintro rfl
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by obtain ⟨h, -⟩ := hB; omega)
    rw [show ids = [] from h.1]; rfl
end
end MiniRust.Library
