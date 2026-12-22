import MiniRustLean.Library.BoxDrop
import MiniRustLean.Proof.DropGlue

/-!
# The drop of a `Box<T>` and of a structure of boxes, for every `T`

The drop glue is proved one function at a time, as a relation between memories (`DropsTo`,
`Proof/DropGlue.lean`), so that it composes the way the compiler composes it:

* `dropFields1`, `2`, `3`: a struct with that many fields that need a drop, its other fields anything;
* `dropBox`: `Box<T>`, from the drop of `T`; `dropOptBox_none`, `dropOptBox_some`: `Option<Box<T>>`;
* `drop_otree`, `drop_box_otree`: a whole structure of boxes (`Rep.otree`, `Proof/Layout.lean`: the
  representation of the entry lemma), by induction on it. The node has any number of children at any
  offsets; what is asked of the payload is `NodeGlue`, proved by `nodeGlue1`, `2`, `3` for a node with that
  many children and other fields without a drop. A payload that owns memory (a `Vec` field) needs its own
  `NodeGlue`, from the drop of that field;
* `boxMemDrop_summary`, `optBoxMemDrop_summary`: `mem::drop` of a box.

After the drop every allocation of the structure is dead (`killAll`), and nothing else changes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-! ## The glue, function by function -/

/-- Field `fi` of the struct with fields `pt` is at offset `o`. -/
structure FieldOff (pt : List (Nat × Ty)) (fi : Int) (o : Nat) : Prop where
  nonneg : 0 ≤ fi
  lt : fi < pt.length
  get : ∃ ty, pt[fi.toNat]! = (o, ty)

/-- **The drop of a struct with one field that needs a drop**: that field's drop. -/
theorem dropFields1 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropFields1.Names) (pt : List (Nat × Ty)) (sz : Nat) (f1 : Int) (o1 : Nat)
    (hb : DropFields1.Body prog ns pt sz f1) (hp : DropFields1.Ptrs fp ns)
    (h1 : FieldOff pt f1 o1)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz)
    (kx : Nat) (ax : Int) (N off : Nat) (hax : BoxAddr ax N) (hoff : off % 8 = 0) (hle : off + sz ≤ N)
    (pre post : List Allocation) (hN1 : LiveAt pre kx ax N)
    (hd1 : DropsTo o prog gp fp vp ns.ptr_drop_in_place_16 kx (ax + off + o1) pre post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + off) pre post := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, hd1.length_eq,
    DropFields1.ptr_drop_in_place ns pt sz f1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd1
  obtain ⟨d1, al1, kd1, hdl1, hN1⟩ := hN1
  obtain ⟨hf10, hf1l, ty1, hf1o⟩ := h1
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try (rintro a (ha) <;> solve_by_elim)
    try solve_by_elim)

/-- **The drop of a struct with two fields that need a drop**: the fields' drops, one after the other. -/
theorem dropFields2 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropFields2.Names) (pt : List (Nat × Ty)) (sz : Nat) (f1 f2 : Int) (o1 o2 : Nat)
    (hb : DropFields2.Body prog ns pt sz f1 f2) (hp : DropFields2.Ptrs fp ns)
    (h1 : FieldOff pt f1 o1) (h2 : FieldOff pt f2 o2)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz)
    (kx : Nat) (ax : Int) (N off : Nat) (hax : BoxAddr ax N) (hoff : off % 8 = 0) (hle : off + sz ≤ N)
    (pre m1 post : List Allocation) (hN1 : LiveAt pre kx ax N) (hN2 : LiveAt m1 kx ax N)
    (hd1 : DropsTo o prog gp fp vp ns.ptr_drop_in_place_16 kx (ax + off + o1) pre m1)
    (hd2 : DropsTo o prog gp fp vp ns.ptr_drop_in_place_78 kx (ax + off + o2) m1 post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + off) pre post := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, (hd2.length_eq.trans hd1.length_eq),
    DropFields2.ptr_drop_in_place ns pt sz f1 f2, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  replace hd2 := hd2.append L
  replace hN2 := hN2.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd1
  obtain ⟨d1, al1, kd1, hdl1, hN1⟩ := hN1
  obtain ⟨hf10, hf1l, ty1, hf1o⟩ := h1
  obtain ⟨⟨p2, hp2⟩, hlen2, _, ls2, bl2, st2, rfl, hf2, hc2⟩ := hd2
  obtain ⟨d2, al2, kd2, hdl2, hN2⟩ := hN2
  obtain ⟨hf20, hf2l, ty2, hf2o⟩ := h2
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc2 entering 2
  simp only [soloMachine, ← hlen2] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try (rintro a (ha | ha) <;> solve_by_elim)
    try solve_by_elim)

/-- **The drop of a struct with three fields that need a drop**: the fields' drops, one after the other. -/
theorem dropFields3 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropFields3.Names) (pt : List (Nat × Ty)) (sz : Nat) (f1 f2 f3 : Int) (o1 o2 o3 : Nat)
    (hb : DropFields3.Body prog ns pt sz f1 f3 f2) (hp : DropFields3.Ptrs fp ns)
    (h1 : FieldOff pt f1 o1) (h2 : FieldOff pt f2 o2) (h3 : FieldOff pt f3 o3)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz) (ho3 : o3 ≤ sz)
    (kx : Nat) (ax : Int) (N off : Nat) (hax : BoxAddr ax N) (hoff : off % 8 = 0) (hle : off + sz ≤ N)
    (pre m1 m2 post : List Allocation) (hN1 : LiveAt pre kx ax N) (hN2 : LiveAt m1 kx ax N) (hN3 : LiveAt m2 kx ax N)
    (hd1 : DropsTo o prog gp fp vp ns.ptr_drop_in_place_16 kx (ax + off + o1) pre m1)
    (hd2 : DropsTo o prog gp fp vp ns.ptr_drop_in_place_15 kx (ax + off + o2) m1 m2)
    (hd3 : DropsTo o prog gp fp vp ns.ptr_drop_in_place_78 kx (ax + off + o3) m2 post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + off) pre post := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, (hd3.length_eq.trans (hd2.length_eq.trans hd1.length_eq)),
    DropFields3.ptr_drop_in_place ns pt sz f1 f3 f2, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  replace hd2 := hd2.append L
  replace hN2 := hN2.append L
  replace hd3 := hd3.append L
  replace hN3 := hN3.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  generalize m2 ++ L = m2 at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd1
  obtain ⟨d1, al1, kd1, hdl1, hN1⟩ := hN1
  obtain ⟨hf10, hf1l, ty1, hf1o⟩ := h1
  obtain ⟨⟨p2, hp2⟩, hlen2, _, ls2, bl2, st2, rfl, hf2, hc2⟩ := hd2
  obtain ⟨d2, al2, kd2, hdl2, hN2⟩ := hN2
  obtain ⟨hf20, hf2l, ty2, hf2o⟩ := h2
  obtain ⟨⟨p3, hp3⟩, hlen3, _, ls3, bl3, st3, rfl, hf3, hc3⟩ := hd3
  obtain ⟨d3, al3, kd3, hdl3, hN3⟩ := hN3
  obtain ⟨hf30, hf3l, ty3, hf3o⟩ := h3
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc2 entering 2
  simp only [soloMachine, ← hlen2] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc3 entering 2
  simp only [soloMachine, ← hlen3] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try (rintro a (ha | ha | ha) <;> solve_by_elim)
    try solve_by_elim)

/-- **`drop_in_place::<Box<T>>`**: the drop of the payload, then `Box::drop`, which frees the node `kn`. The
box is at offset `dl.length` of allocation `kx`, before and after the payload's drop. -/
theorem dropBox (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropBox.Names) (sz : Nat) (pt : Ty) (hb : DropBox.Body prog ns sz pt) (hp : DropBox.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < 4611686018427387904)
    (kx kn : Nat) (ax an : Int) (al al' : Align) (kd kd' : AllocationKind)
    (dl dr dl' dr' dn : List (AbstractByte BasicProvenance)) (pre m1 : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, al, kd, true, ()⟩)
    (hX1 : m1[kx]? = some ⟨(dl' ++ ptrBytes kn an ++ dr').toArray, ax, al', kd', true, ()⟩)
    (hll : dl'.length = dl.length) (hlr : dr'.length = dr.length)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (hxn : kx ≠ kn)
    (hL : LiveAt pre kn an sz) (hdn : dn.length = sz)
    (hN : m1[kn]? = some ⟨dn.toArray, an, 8, .Heap, true, ()⟩) (han : BoxAddr an sz)
    (hd : DropsTo o prog gp fp vp ns.ptr_drop_in_place_30 kn an pre m1) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre
      (m1.set kn ⟨dn.toArray, an, 8, .Heap, false, ()⟩) := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, by simp [hd.length_eq],
    DropBox.ptr_drop_in_place ns sz pt, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hd := hd.append L
  replace hL := hL.append L
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hX1 := getElem?_append_of_some (l₂ := L) hX1
  rw [← List.set_append_left _ _ (List.getElem?_eq_some_iff.mp hN).1]
  replace hN := getElem?_append_of_some (l₂ := L) hN
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  obtain ⟨d1, al1, kd1, hdl1, hL⟩ := hL
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_steps_to [BoxDrop.Box_drop]
  rw [← hll]
  minirust_call' (boxDrop_summary o prog gp fp vp ns.BoxDrop sz pt h_BoxDrop p_BoxDrop ‹_› h0 h62 kn an dn hdn)
    entering 2
  simp only [soloMachine] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try (rintro a (ha | ha) <;> solve_by_elim)
    try solve_by_elim)

/-- **`drop_in_place::<Option<Box<T>>>`** of `None` does nothing. -/
theorem dropOptBox_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropOptBox.Names) (sz : Nat) (hb : DropOptBox.Body prog ns sz) (hp : DropOptBox.Ptrs fp ns)
    (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind)
    (dl dr : List (AbstractByte BasicProvenance)) (pre : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, al, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre pre := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, rfl, DropOptBox.ptr_drop_in_place ns sz, _, _, _, rfl,
    by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hX := getElem?_append_of_some (l₂ := L) hX
  generalize pre ++ L = pre at *
  subst hk
  simp only [optPtrBytes, List.replicate_succ, List.replicate_zero] at hX
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp)

/-- **`drop_in_place::<Option<Box<T>>>`** of `Some(b)` is the drop of `b`, at the same address. -/
theorem dropOptBox_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropOptBox.Names) (sz : Nat) (hb : DropOptBox.Body prog ns sz) (hp : DropOptBox.Ptrs fp ns)
    (kx kn : Nat) (ax an : Int) (al : Align) (kd : AllocationKind)
    (dl dr : List (AbstractByte BasicProvenance)) (pre post : List Allocation)
    (hX : pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, al, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (h0 : 0 < sz)
    (han : BoxAddr an sz)
    (hd : DropsTo o prog gp fp vp ns.ptr_drop_in_place_13 kx (ax + dl.length) pre post) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre post := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, hd.length_eq, DropOptBox.ptr_drop_in_place ns sz, _, _, _, rfl,
    by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hd := hd.append L
  replace hX := getElem?_append_of_some (l₂ := L) hX
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try solve_by_elim)

/-! ## A whole structure -/

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

/-- **The drop glue `n` run on the pointers `a + oᵢ` into allocation `kx`, one after the other**, `kx` live
with `sz` bytes before each. -/
def DropsSeq (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (sz kx : Nat) (a : Int) : List Nat → List Allocation → List Allocation → Prop
  | [], pre, post => post = pre
  | off :: offs, pre, post => LiveAt pre kx a sz ∧
      ∃ m, DropsTo o prog gp fp vp n kx (a + off) pre m ∧ DropsSeq o prog gp fp vp n sz kx a offs m post

/-- **`drop_in_place::<T>` (`nT`) of a node, given how its children drop** (`nO`, the glue of
`Option<Box<T>>`): the hypothesis of `drop_otree` about the payload. From a memory where the node `kn`
holds the payload `a` (footprint `i₀`) and the children `cs` (footprint `ics`), and given that the
children's drops, run in a row from any memory that agrees on them, kill `ics`, the glue kills `i₀` and
`ics`. `nodeGlue_of_seq` proves it for a payload that owns nothing. -/
def NodeGlue (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (nT nO : FnName) {α : Type} (p : Option (Nat × Int) → Rep α) (offs : List Nat) (sz : Nat) : Prop :=
  ∀ (pre : List Allocation) (par : Option (Nat × Int)) (kn : Nat) (an : Int) (d : List (AbstractByte BasicProvenance))
    (a : α) (i₀ ics : List Nat),
    pre[kn]? = some ⟨d.toArray, an, 8, .Heap, true, ()⟩ → d.length = sz → BoxAddr an sz →
    p par pre a i₀ d → (i₀ ++ ics).Nodup → kn ∉ i₀ ++ ics →
    (∀ pre' : List Allocation, (∀ k ∈ kn :: ics, pre'[k]? = pre[k]?) →
      DropsSeq o prog gp fp vp nO sz kn an offs pre' (killAll pre' ics)) →
    DropsTo o prog gp fp vp nT kn an pre (killAll pre (i₀ ++ ics))

/-- A payload that owns no allocation: the glue that drops the children in a row. -/
theorem nodeGlue_of_seq {nT nO : FnName} {α : Type} {p : Option (Nat × Int) → Rep α} {offs : List Nat} {sz : Nat}
    (hi : ∀ par A a i d, p par A a i d → i = [])
    (h : ∀ kn an pre post, BoxAddr an sz → DropsSeq o prog gp fp vp nO sz kn an offs pre post →
      DropsTo o prog gp fp vp nT kn an pre post) :
    NodeGlue o prog gp fp vp nT nO p offs sz := by
  intro pre par kn an d a i₀ ics hN hd han hp hnd hkn hs
  obtain rfl := hi _ _ _ _ _ hp
  exact h kn an pre _ han (hs pre fun _ _ => rfl)

section tree
variable {α : Type} {p : Option (Nat × Int) → Rep α} {hdr : List (OTree α) → Bytes → Prop} {offs : List Nat}
  {sz : Nat} {pt : Ty} {nb : DropBox.Names} {no : DropOptBox.Names}

mutual
/-- **`drop_in_place::<Option<Box<T>>>` of a whole structure** (`Rep.otree`: a list, a tree, any number of
children): the option is at offset `dl.length` of allocation `kx` and holds the root of `t`; every
allocation of the structure is dead afterwards, and nothing else changes. -/
theorem drop_otree (hbB : DropBox.Body prog nb sz pt) (hpB : DropBox.Ptrs fp nb)
    (hbO : DropOptBox.Body prog no sz) (hpO : DropOptBox.Ptrs fp no)
    (hno : no.ptr_drop_in_place_13 = nb.ptr_drop_in_place)
    (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < 4611686018427387904)
    (hoffs : ∀ off ∈ offs, off % 8 = 0) (hp : ∀ par, (p par).Good)
    (hT : NodeGlue o prog gp fp vp nb.ptr_drop_in_place_30 no.ptr_drop_in_place p offs sz) :
    ∀ (t : OTree α) (pre : List Allocation) (par : Option (Nat × Int)) (ids : List Nat) (bs : Bytes)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : Bytes),
      Rep.otree p hdr offs 0 sz pre par t ids bs → ids.Nodup → kx ∉ ids →
      pre[kx]? = some ⟨(dl ++ bs ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
      DropsTo o prog gp fp vp no.ptr_drop_in_place kx (ax + dl.length) pre (killAll pre ids)
  | .leaf, pre, par, ids, bs, kx, ax, al, kd, dl, dr, h, _, _, hX, hdl, hax => by
    obtain ⟨rfl, rfl⟩ := h
    exact dropOptBox_none o prog gp fp vp no sz hbO hpO kx ax al kd dl dr pre hX hdl hax
  | .node a cs, pre, par, ids, bs, kx, ax, al, kd, dl, dr, h, hnd, hkx, hX, hdl, hax => by
    obtain ⟨kn, an, d, i₀, ics, rfl, rfl, hN, han, hd, -, hpa, hcs⟩ := h
    obtain ⟨hkn, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hxn, hkx⟩ := not_or.mp (mt List.mem_cons.mpr hkx)
    rw [List.drop_zero] at hpa hcs
    have h1 := hT pre par kn an d a i₀ ics hN hd han hpa hnd hkn fun pre' hag =>
      drop_otrees hbB hpB hbO hpO hno hpt h0 h62 hoffs hp hT cs pre' (some (kn, an)) offs ics d kn an
        (Rep.otrees_local hp pre pre' _ cs offs ics d (fun j hj => hag j (List.mem_cons_of_mem _ hj)) hcs)
        (List.nodup_append.mp hnd).2.1 (fun h => hkn (List.mem_append_right _ h))
        ((hag kn List.mem_cons_self).trans hN) hd han (fun _ h => h)
    have hN1 := killAll_getElem?_some hkn hN
    have h2 := dropBox o prog gp fp vp nb sz pt hbB hpB hpt h0 h62 kx kn ax an al al kd kd dl dr dl dr d pre _
      hX (killAll_getElem?_some hkx hX) rfl rfl hdl hax hxn ⟨d, 8, .Heap, hd, hN⟩ hd hN1 han h1
    have he : killAll pre (kn :: (i₀ ++ ics)) =
        (killAll pre (i₀ ++ ics)).set kn ⟨d.toArray, an, 8, .Heap, false, ()⟩ := by
      simp only [killAll]
      rw [List.modify_of_getElem? _ hN1]
    rw [he]
    exact dropOptBox_some o prog gp fp vp no sz hbO hpO kx kn ax an al kd dl dr pre _ hX hdl hax h0 han
      (by rw [hno]; exact h2)

/-- The drops of the children of a node, in a row. -/
theorem drop_otrees (hbB : DropBox.Body prog nb sz pt) (hpB : DropBox.Ptrs fp nb)
    (hbO : DropOptBox.Body prog no sz) (hpO : DropOptBox.Ptrs fp no)
    (hno : no.ptr_drop_in_place_13 = nb.ptr_drop_in_place)
    (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < 4611686018427387904)
    (hoffs : ∀ off ∈ offs, off % 8 = 0) (hp : ∀ par, (p par).Good)
    (hT : NodeGlue o prog gp fp vp nb.ptr_drop_in_place_30 no.ptr_drop_in_place p offs sz) :
    ∀ (cs : List (OTree α)) (pre : List Allocation) (par : Option (Nat × Int)) (os ics : List Nat) (d : Bytes)
      (kn : Nat) (an : Int),
      Rep.otrees p hdr offs 0 sz pre par cs os ics d → ics.Nodup → kn ∉ ics →
      pre[kn]? = some ⟨d.toArray, an, 8, .Heap, true, ()⟩ → d.length = sz → BoxAddr an sz →
      (∀ off ∈ os, off ∈ offs) →
      DropsSeq o prog gp fp vp no.ptr_drop_in_place sz kn an os pre (killAll pre ics)
  | [], pre, par, [], ics, d, kn, an, h, _, _, _, _, _, _ => by
    obtain rfl : ics = [] := h
    rfl
  | c :: cs, pre, par, off :: os, ics, d, kn, an, h, hnd, hkn, hN, hd, han, hos => by
    obtain ⟨i₁, i₂, rfl, hle, hc, hcs⟩ := h
    obtain ⟨hnd1, hnd2, hdj⟩ := List.nodup_append.mp hnd
    have ho := hoffs off (hos off List.mem_cons_self)
    have e : d = d.take off ++ (d.drop off).take 8 ++ d.drop (off + 8) := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hl1 : (d.take off).length = off := by simp; omega
    have hl2 : (d.drop (off + 8)).length = d.length - (off + 8) := by simp
    refine ⟨⟨d, 8, .Heap, hd, hN⟩, killAll pre i₁, ?_, ?_⟩
    · have := drop_otree hbB hpB hbO hpO hno hpt h0 h62 hoffs hp hT c pre par i₁ _ kn an 8 .Heap (d.take off)
        (d.drop (off + 8)) hc hnd1 (fun h => hkn (List.mem_append_left _ h)) (by rw [← e]; exact hN)
        (by rw [hl1]; exact ho) (by
          rw [hl1, hl2]; obtain ⟨h1, h2, h3⟩ := han; exact ⟨h1, h2, by omega⟩)
      rw [hl1] at this; exact this
    · rw [killAll_append_ids]
      exact drop_otrees hbB hpB hbO hpO hno hpt h0 h62 hoffs hp hT cs (killAll pre i₁) par os i₂ d kn an
        (Rep.otrees_local hp pre _ par cs os i₂ d (fun j hj =>
          killAll_getElem?_of_not_mem fun h => hdj j h j hj rfl) hcs) hnd2
        (fun h => hkn (List.mem_append_right _ h))
        (killAll_getElem?_some (fun h => hkn (List.mem_append_left _ h)) hN) hd han
        (fun x hx => hos x (List.mem_cons_of_mem _ hx))
  | [], _, _, _ :: _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, _, _, [], _, _, _, _, h, _, _, _, _, _, _ => h.elim
end

/-- **`drop_in_place::<Box<T>>` of a whole structure**: as `drop_otree`, for a box (not an option) that holds
the root. -/
theorem drop_box_otree (hbB : DropBox.Body prog nb sz pt) (hpB : DropBox.Ptrs fp nb)
    (hbO : DropOptBox.Body prog no sz) (hpO : DropOptBox.Ptrs fp no)
    (hno : no.ptr_drop_in_place_13 = nb.ptr_drop_in_place)
    (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < 4611686018427387904)
    (hoffs : ∀ off ∈ offs, off % 8 = 0) (hp : ∀ par, (p par).Good)
    (hT : NodeGlue o prog gp fp vp nb.ptr_drop_in_place_30 no.ptr_drop_in_place p offs sz)
    (a : α) (cs : List (OTree α)) (pre : List Allocation) (par : Option (Nat × Int)) (ids : List Nat) (bs : Bytes)
    (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : Bytes)
    (h : Rep.otree p hdr offs 0 sz pre par (.node a cs) ids bs) (hnd : ids.Nodup) (hkx : kx ∉ ids)
    (hX : pre[kx]? = some ⟨(dl ++ bs ++ dr).toArray, ax, al, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) :
    DropsTo o prog gp fp vp nb.ptr_drop_in_place kx (ax + dl.length) pre (killAll pre ids) := by
  obtain ⟨kn, an, d, i₀, ics, rfl, rfl, hN, han, hd, -, hpa, hcs⟩ := h
  obtain ⟨hkn, hnd⟩ := List.nodup_cons.mp hnd
  obtain ⟨hxn, hkx⟩ := not_or.mp (mt List.mem_cons.mpr hkx)
  rw [List.drop_zero] at hpa hcs
  have h1 := hT pre par kn an d a i₀ ics hN hd han hpa hnd hkn fun pre' hag =>
    drop_otrees hbB hpB hbO hpO hno hpt h0 h62 hoffs hp hT cs pre' (some (kn, an)) offs ics d kn an
      (Rep.otrees_local hp pre pre' _ cs offs ics d (fun j hj => hag j (List.mem_cons_of_mem _ hj)) hcs)
      (List.nodup_append.mp hnd).2.1 (fun h => hkn (List.mem_append_right _ h))
      ((hag kn List.mem_cons_self).trans hN) hd han (fun _ h => h)
  have hN1 := killAll_getElem?_some hkn hN
  have h2 := dropBox o prog gp fp vp nb sz pt hbB hpB hpt h0 h62 kx kn ax an al al kd kd dl dr dl dr d pre _
    hX (killAll_getElem?_some hkx hX) rfl rfl hdl hax hxn ⟨d, 8, .Heap, hd, hN⟩ hd hN1 han h1
  have he : killAll pre (kn :: (i₀ ++ ics)) =
      (killAll pre (i₀ ++ ics)).set kn ⟨d.toArray, an, 8, .Heap, false, ()⟩ := by
    simp only [killAll]
    rw [List.modify_of_getElem? _ hN1]
  rw [he]
  exact h2
end tree
end

/-! ## The node glue of a payload that owns nothing -/

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
  {α : Type} {p : Option (Nat × Int) → Rep α} {sz : Nat} {pt : List (Nat × Ty)}

/-- A node with one child, of any other fields without a drop. -/
theorem nodeGlue1 {ns : DropFields1.Names} {f1 : Int} {o1 : Nat} {nO : FnName}
    (hb : DropFields1.Body prog ns pt sz f1) (hp : DropFields1.Ptrs fp ns) (h1 : FieldOff pt f1 o1)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz)
    (e1 : ns.ptr_drop_in_place_16 = nO) (hi : ∀ par A a i d, p par A a i d → i = []) :
    NodeGlue o prog gp fp vp ns.ptr_drop_in_place nO p [o1] sz := by
  refine nodeGlue_of_seq hi fun kn an pre post han h => ?_
  obtain ⟨hL, _, hd, rfl⟩ := h
  have := dropFields1 o prog gp fp vp ns pt sz f1 o1 hb hp h1 hsz hsz' ho1 kn an sz 0 han rfl (by omega)
    pre _ hL (by simpa [e1] using hd)
  simpa using this

/-- A node with two children. -/
theorem nodeGlue2 {ns : DropFields2.Names} {f1 f2 : Int} {o1 o2 : Nat} {nO : FnName}
    (hb : DropFields2.Body prog ns pt sz f1 f2) (hp : DropFields2.Ptrs fp ns) (h1 : FieldOff pt f1 o1)
    (h2 : FieldOff pt f2 o2) (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz)
    (e1 : ns.ptr_drop_in_place_16 = nO) (e2 : ns.ptr_drop_in_place_78 = nO)
    (hi : ∀ par A a i d, p par A a i d → i = []) :
    NodeGlue o prog gp fp vp ns.ptr_drop_in_place nO p [o1, o2] sz := by
  refine nodeGlue_of_seq hi fun kn an pre post han h => ?_
  obtain ⟨hL, _, hd, hL2, _, hd2, rfl⟩ := h
  have := dropFields2 o prog gp fp vp ns pt sz f1 f2 o1 o2 hb hp h1 h2 hsz hsz' ho1 ho2 kn an sz 0 han rfl
    (by omega) pre _ _ hL hL2 (by simpa [e1] using hd) (by simpa [e2] using hd2)
  simpa using this

/-- A node with three children. -/
theorem nodeGlue3 {ns : DropFields3.Names} {f1 f2 f3 : Int} {o1 o2 o3 : Nat} {nO : FnName}
    (hb : DropFields3.Body prog ns pt sz f1 f3 f2) (hp : DropFields3.Ptrs fp ns) (h1 : FieldOff pt f1 o1)
    (h2 : FieldOff pt f2 o2) (h3 : FieldOff pt f3 o3) (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904)
    (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz) (ho3 : o3 ≤ sz)
    (e1 : ns.ptr_drop_in_place_16 = nO) (e2 : ns.ptr_drop_in_place_15 = nO) (e3 : ns.ptr_drop_in_place_78 = nO)
    (hi : ∀ par A a i d, p par A a i d → i = []) :
    NodeGlue o prog gp fp vp ns.ptr_drop_in_place nO p [o1, o2, o3] sz := by
  refine nodeGlue_of_seq hi fun kn an pre post han h => ?_
  obtain ⟨hL, _, hd, hL2, _, hd2, hL3, _, hd3, rfl⟩ := h
  have := dropFields3 o prog gp fp vp ns pt sz f1 f2 f3 o1 o2 o3 hb hp h1 h2 h3 hsz hsz' ho1 ho2 ho3 kn an sz 0
    han rfl (by omega) pre _ _ _ hL hL2 hL3 (by simpa [e1] using hd) (by simpa [e2] using hd2)
    (by simpa [e3] using hd3)
  simpa using this

/-- Children wrapped in a struct of one field (`struct Link(Option<Box<T>>)`): the wrapper's glue `nW` in
place of the glue `nO` of its field. -/
theorem DropsSeq.newtype {ns : DropFields1.Names} {f1 : Int} {nO : FnName}
    (hb : DropFields1.Body prog ns pt 8 f1) (hp : DropFields1.Ptrs fp ns) (h1 : FieldOff pt f1 0)
    (e1 : ns.ptr_drop_in_place_16 = nO) {kn : Nat} {an : Int} (han : BoxAddr an sz) :
    ∀ {offs : List Nat} {pre post : List Allocation}, (∀ off ∈ offs, off % 8 = 0 ∧ off + 8 ≤ sz) →
      DropsSeq o prog gp fp vp nO sz kn an offs pre post →
      DropsSeq o prog gp fp vp ns.ptr_drop_in_place sz kn an offs pre post
  | [], _, _, _, h => h
  | off :: offs, pre, post, ho, ⟨hL, m, hd, hr⟩ => by
    obtain ⟨h8, hle⟩ := ho off List.mem_cons_self
    refine ⟨hL, m, ?_, DropsSeq.newtype hb hp h1 e1 han (fun x hx => ho x (List.mem_cons_of_mem _ hx)) hr⟩
    exact dropFields1 o prog gp fp vp ns pt 8 f1 0 hb hp h1 rfl (by omega) (by omega) kn an sz off han h8 hle
      pre m hL (by simpa [e1] using hd)
end

/-! ## `mem::drop` -/

/-- **`mem::drop::<Box<T>>(b)`** is the drop of the box, in the callee's argument. -/
theorem boxMemDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nm : BoxMemDrop.Names) (sz : Nat) (hb : BoxMemDrop.Body prog nm sz) (hp : BoxMemDrop.Ptrs fp nm)
    (h62 : sz < 4611686018427387904) (kn : Nat) (an : Int) (ids : List Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      BoxTarget sz pre (some (kn, an)) → r ∉ ids → (∀ i ∈ ids, i < k) →
      DropsTo o prog gp fp vp nm.ptr_drop_in_place (k + 1) x1
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
        (killAll (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩]) ids) →
      Reaches o (CallExit prog gp fp vp (killAll pre ids) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kn an).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (BoxMemDrop.mem_drop nm sz) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hN hrid hids hd
  subst hk
  rw [killAll_append _ hids] at hd
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hR1 := killAll_getElem?_some hrid hR
  have hlen1 : (killAll pre ids).length = pre.length := length_killAll _ _
  obtain ⟨⟨p1, hp1⟩, -, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  simp only [FnIn, FnAt, Map.get?] at *
  obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
  subst hdn
  generalize killAll pre ids = m at *
  replace hc1 := hc1 []
  simp only [List.append_nil] at hc1
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  simp only [soloMachine, ← hlen1] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_of_getElem?_eq hR1]
  refine ⟨_, _, _, ?_, rfl⟩
  simp
  try solve_by_elim

/-- **`mem::drop::<Option<Box<T>>>(x)`** is the drop of the option, in the callee's argument. -/
theorem optBoxMemDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nm : OptBoxMemDrop.Names) (sz : Nat) (hb : OptBoxMemDrop.Body prog nm sz) (hp : OptBoxMemDrop.Ptrs fp nm)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) (ids : List Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      BoxTarget sz pre nx → r ∉ ids → (∀ i ∈ ids, i < k) →
      DropsTo o prog gp fp vp nm.ptr_drop_in_place (k + 1) x1
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(optPtrBytes nx).toArray, x1, 8, .Stack, true, ()⟩])
        (killAll (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(optPtrBytes nx).toArray, x1, 8, .Stack, true, ()⟩]) ids) →
      Reaches o (CallExit prog gp fp vp (killAll pre ids) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(optPtrBytes nx).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxMemDrop.mem_drop nm sz) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hN hrid hids hd
  subst hk
  rw [killAll_append _ hids] at hd
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hR1 := killAll_getElem?_some hrid hR
  have hlen1 : (killAll pre ids).length = pre.length := length_killAll _ _
  obtain ⟨⟨p1, hp1⟩, -, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  simp only [FnIn, FnAt, Map.get?] at *
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    generalize killAll pre ids = m at *
    replace hc1 := hc1 []
    simp only [List.append_nil] at hc1
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, optPtrBytes, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hc1 entering 2
    simp only [soloMachine, ← hlen1] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_of_getElem?_eq hR1]
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try solve_by_elim
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    generalize killAll pre ids = m at *
    replace hc1 := hc1 []
    simp only [List.append_nil] at hc1
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, optPtrBytes, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hc1 entering 2
    simp only [soloMachine, ← hlen1] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_of_getElem?_eq hR1]
    refine ⟨_, _, _, ?_, rfl⟩
    simp
    try solve_by_elim

end MiniRust.Library
