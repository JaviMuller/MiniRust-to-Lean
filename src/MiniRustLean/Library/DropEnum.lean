import MiniRustLean.Library.BundlesEnum
import MiniRustLean.Library.DropOwned

/-!
# The drop of an enum whose variants own memory

The drop glue of an enum reads the discriminant and drops the fields of the variant it finds, in a row. One theorem per
variant (`glue_enum01_none`, …; the digits are the numbers of fields that need a drop, variant by variant), as a
`GlueRuns` (`Library/DropOwned.lean`) on the values of that variant (`TagIs`). `DropsV.variant` turns it into the drop of
the values that the entry lemma's `VariantV` lays out, an enum with a tag of its own; `DropsV.fields` does for an enum
whose tag is in the niche of a field (`StructV`), from what the niche field's bytes say.
-/

namespace MiniRust.Library
open MiniRust
open _root_.MiniRust.Entry (branchAt branchAt_findChild FieldsV VariantV)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## Reading the discriminant -/

/-- The case of a discriminator with one branch, on the bytes `bs` of its integer; `accessor` is for the cases below. -/
def tagCase {m : Type → Type} [Monad m] [MonadExceptOf Outcome m] {P : Type} [DecidableEq P]
    (accessor : Offset → Size → m (List (AbstractByte P))) (it : IntType) (fb : Discriminator) (children : List ((Int × Int) × Discriminator)) (bs : List (AbstractByte P)) :
    m (Option Int) := do
  let some (.Int val) ← liftResult (decodeInt it bs) | pure none
  match findChild children val with
  | some ⟨child, _⟩ => decode_discriminant accessor child
  | none => decode_discriminant accessor fb

theorem decode_discriminant_branch {m : Type → Type} [Monad m] [MonadExceptOf Outcome m] {P : Type} [DecidableEq P]
    (accessor : Offset → Size → m (List (AbstractByte P))) (off : Offset) (it : IntType)
    (fb : Discriminator) (children : List ((Int × Int) × Discriminator)) :
    decode_discriminant accessor (.Branch off it fb children) =
      (do tagCase accessor it fb children (← accessor off it.size)) := by
  rw [decode_discriminant]
  refine bind_congr fun bytes => bind_congr fun v => ?_
  rcases v with _ | v
  · rfl
  · cases v <;> rfl

theorem tagCase_known {it : IntType} {fb : Discriminator} {children : List ((Int × Int) × Discriminator)} {bs : Bytes}
    {t d : Int} (ht : decodeInt it bs = .ok (some (.Int t))) (hd : branchAt children fb t = .Known d)
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExceptOf Outcome m] (accessor : Offset → Size → m Bytes) :
    tagCase accessor it fb children bs = pure (some d) := by
  rw [branchAt_findChild] at hd
  have h : tagCase accessor it fb children bs = decode_discriminant accessor (.Known d) := by
    unfold tagCase
    rw [ht]
    simp only [liftResult, pure_bind]
    cases hc : findChild children t with
    | none => rw [hc] at hd; dsimp only at hd; subst hd; simp only
    | some c => obtain ⟨c, hcm⟩ := c; rw [hc] at hd; dsimp only at hd; subst hd; simp only
  rw [h, decode_discriminant]

/-- **The bytes `bs` of an enum value are its variant `d`**: the integer of type `it` at `off` leads to `d`. -/
def TagIs (off : Offset) (it : IntType) (fb : Discriminator) (children : List ((Int × Int) × Discriminator)) (d : Int)
    (bs : Bytes) : Prop :=
  ∃ t, decodeInt it ((bs.drop off).take it.size) = .ok (some (.Int t)) ∧ branchAt children fb t = .Known d

/-- What the glue loads: the tag's bytes inside the allocation. -/
theorem TagIs.case {o sz : Nat} {off : Offset} {it : IntType} {fb : Discriminator}
    {children : List ((Int × Int) × Discriminator)} {d : Int} {bs : Bytes}
    (h : TagIs off it fb children d ((bs.drop o).take sz))
    (hle : off + it.size ≤ sz) (accessor : Offset → Size → MachineM BasicMemory Bytes) :
    tagCase accessor it fb children ((bs.drop (o + off)).take it.size) = pure (some d) := by
  obtain ⟨t, h1, h2⟩ := h
  rw [List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hle))] at h1
  exact tagCase_known h1 h2 accessor

namespace Simps.DropEnum
attribute [scoped minirust_simps high] decode_discriminant_branch
end Simps.DropEnum

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist Simps.DropEnum
attribute [-minirust_unfold] decode_discriminant findChild

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

/-- `enum { A(..), B(.., X, ..) }`, the first variant: nothing to drop. -/
theorem glue_enum01_none {ns : DropEnum01.Names} {fs0 fs1 : List (Nat × Ty)}
    {tg0 tg1 : List (Nat × IntType × Int)} {sz toff : Nat} {sg : Signedness} {w : Nat} {fb c0 : Discriminator}
    {r0 r1 : Int} {cs : List ((Int × Int) × Discriminator)} {f1 : Int}
    (hb : DropEnum01.Body prog ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f1) (hp : DropEnum01.Ptrs fp ns)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨sg, w⟩ fb (((r0, r1), c0) :: cs) 0) [] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag hq
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, rfl,
    DropEnum01.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  generalize pre ++ L = pre at *
  subst hk
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp)

/-- `enum { A(..), B(.., X, ..) }`, the second variant: the drop of `X`. -/
theorem glue_enum01_some {ns : DropEnum01.Names} {fs0 fs1 : List (Nat × Ty)}
    {tg0 tg1 : List (Nat × IntType × Int)} {sz toff : Nat} {sg : Signedness} {w : Nat} {fb c0 : Discriminator}
    {r0 r1 : Int} {cs : List ((Int × Int) × Discriminator)} {f1 : Int} {o1 : Nat}
    (hb : DropEnum01.Body prog ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f1) (hp : DropEnum01.Ptrs fp ns)
    (h1 : FieldOff fs1 f1 o1)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨sg, w⟩ fb (((r0, r1), c0) :: cs) 1) [(ns.ptr_drop_in_place_41, o1)] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag ⟨hN1, m1, hd1, hq⟩
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  dsimp only at hd1
  simp only [Nat.cast_add, ← Int.add_assoc] at hd1
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, hd1.length_eq,
    DropEnum01.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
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
    rintro a ha; solve_by_elim)

/-- `enum { A(..), B(.., X, .., Y, ..) }`, the first variant: nothing to drop. -/
theorem glue_enum02_none {ns : DropEnum02.Names} {fs0 fs1 : List (Nat × Ty)}
    {tg0 tg1 : List (Nat × IntType × Int)} {sz toff : Nat} {sg : Signedness} {w : Nat} {fb c0 : Discriminator}
    {r0 r1 : Int} {cs : List ((Int × Int) × Discriminator)} {f1 f2 : Int}
    (hb : DropEnum02.Body prog ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f2 f1) (hp : DropEnum02.Ptrs fp ns)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨sg, w⟩ fb (((r0, r1), c0) :: cs) 0) [] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag hq
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, rfl,
    DropEnum02.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f2 f1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  generalize pre ++ L = pre at *
  subst hk
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp)

/-- `enum { A(..), B(.., X, .., Y, ..) }`, the second variant: the drops of `X` and `Y`. -/
theorem glue_enum02_some {ns : DropEnum02.Names} {fs0 fs1 : List (Nat × Ty)}
    {tg0 tg1 : List (Nat × IntType × Int)} {sz toff : Nat} {sg : Signedness} {w : Nat} {fb c0 : Discriminator}
    {r0 r1 : Int} {cs : List ((Int × Int) × Discriminator)} {f1 f2 : Int} {o1 o2 : Nat}
    (hb : DropEnum02.Body prog ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f2 f1) (hp : DropEnum02.Ptrs fp ns)
    (h1 : FieldOff fs1 f1 o1) (h2 : FieldOff fs1 f2 o2)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨sg, w⟩ fb (((r0, r1), c0) :: cs) 1) [(ns.ptr_drop_in_place_41, o1), (ns.ptr_drop_in_place_70, o2)] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag ⟨hN1, m1, hd1, hN2, m2, hd2, hq⟩
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  dsimp only at hd1 hd2
  simp only [Nat.cast_add, ← Int.add_assoc] at hd1 hd2
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, (hd2.length_eq.trans hd1.length_eq),
    DropEnum02.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f2 f1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  replace hd2 := hd2.append L
  replace hN2 := hN2.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  generalize m2 ++ L = m2 at *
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
    rintro a (ha | ha) <;> solve_by_elim)

/-- `enum { A(.., X, ..), B(.., Y, ..) }`, the first variant: the drop of `X`. -/
theorem glue_enum11_fst {ns : DropEnum11.Names} {fs0 fs1 : List (Nat × Ty)}
    {tg0 tg1 : List (Nat × IntType × Int)} {sz toff : Nat} {sg : Signedness} {w : Nat} {fb c0 : Discriminator}
    {r0 r1 : Int} {cs : List ((Int × Int) × Discriminator)} {f0 f1 : Int} {o1 : Nat}
    (hb : DropEnum11.Body prog ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f0 f1) (hp : DropEnum11.Ptrs fp ns)
    (h1 : FieldOff fs0 f0 o1)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨sg, w⟩ fb (((r0, r1), c0) :: cs) 0) [(ns.ptr_drop_in_place_41, o1)] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag ⟨hN1, m1, hd1, hq⟩
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  dsimp only at hd1
  simp only [Nat.cast_add, ← Int.add_assoc] at hd1
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, hd1.length_eq,
    DropEnum11.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f0 f1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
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
    rintro a ha; solve_by_elim)

/-- `enum { A(.., X, ..), B(.., Y, ..) }`, the second variant: the drop of `Y`. -/
theorem glue_enum11_snd {ns : DropEnum11.Names} {fs0 fs1 : List (Nat × Ty)}
    {tg0 tg1 : List (Nat × IntType × Int)} {sz toff : Nat} {sg : Signedness} {w : Nat} {fb c0 : Discriminator}
    {r0 r1 : Int} {cs : List ((Int × Int) × Discriminator)} {f0 f1 : Int} {o1 : Nat}
    (hb : DropEnum11.Body prog ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f0 f1) (hp : DropEnum11.Ptrs fp ns)
    (h1 : FieldOff fs1 f1 o1)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨sg, w⟩ fb (((r0, r1), c0) :: cs) 1) [(ns.ptr_drop_in_place_70, o1)] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag ⟨hN1, m1, hd1, hq⟩
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  dsimp only at hd1
  simp only [Nat.cast_add, ← Int.add_assoc] at hd1
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, hd1.length_eq,
    DropEnum11.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 toff sg w fb r0 r1 c0 cs f0 f1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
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
    rintro a ha; solve_by_elim)

/-- `enum { A(..), B(.., X, .., Y, ..), C(.., X', .., Y', .., Z', ..) }`, the first variant: nothing to drop. -/
theorem glue_enum023_none {ns : DropEnum023.Names} {fs0 fs1 fs2 : List (Nat × Ty)}
    {tg0 tg1 tg2 : List (Nat × IntType × Int)} {sz toff w : Nat} {fb c1 c2 : Discriminator} {r0 r1 r2 r3 k0 : Int}
    {cs : List ((Int × Int) × Discriminator)} {f1 f2 e1 e2 e3 : Int}
    (hb : DropEnum023.Body prog ns fs0 sz tg0 fs1 tg1 fs2 tg2 toff w fb r0 r1 k0 r2 c1 r3 c2 cs f2 f1 e3 e2 e1) (hp : DropEnum023.Ptrs fp ns)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨.Unsigned, w⟩ fb (((r0, r1), .Known k0) :: ((r1, r2), c1) :: ((r2, r3), c2) :: cs) 0) [] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag hq
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, rfl,
    DropEnum023.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 fs2 tg2 toff w fb r0 r1 k0 r2 c1 r3 c2 cs f2 f1 e3 e2 e1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  generalize pre ++ L = pre at *
  subst hk
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    simp)

/-- `enum { A(..), B(.., X, .., Y, ..), C(.., X', .., Y', .., Z', ..) }`, the second variant: two drops. -/
theorem glue_enum023_two {ns : DropEnum023.Names} {fs0 fs1 fs2 : List (Nat × Ty)}
    {tg0 tg1 tg2 : List (Nat × IntType × Int)} {sz toff w : Nat} {fb c1 c2 : Discriminator} {r0 r1 r2 r3 k0 : Int}
    {cs : List ((Int × Int) × Discriminator)} {f1 f2 e1 e2 e3 : Int} {o1 o2 : Nat}
    (hb : DropEnum023.Body prog ns fs0 sz tg0 fs1 tg1 fs2 tg2 toff w fb r0 r1 k0 r2 c1 r3 c2 cs f2 f1 e3 e2 e1) (hp : DropEnum023.Ptrs fp ns)
    (h1 : FieldOff fs1 f1 o1) (h2 : FieldOff fs1 f2 o2)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨.Unsigned, w⟩ fb (((r0, r1), .Known k0) :: ((r1, r2), c1) :: ((r2, r3), c2) :: cs) 1) [(ns.ptr_drop_in_place_41, o1), (ns.ptr_drop_in_place_70, o2)] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag ⟨hN1, m1, hd1, hN2, m2, hd2, hq⟩
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  dsimp only at hd1 hd2
  simp only [Nat.cast_add, ← Int.add_assoc] at hd1 hd2
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, (hd2.length_eq.trans hd1.length_eq),
    DropEnum023.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 fs2 tg2 toff w fb r0 r1 k0 r2 c1 r3 c2 cs f2 f1 e3 e2 e1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  replace hd2 := hd2.append L
  replace hN2 := hN2.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  generalize m2 ++ L = m2 at *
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
    rintro a (ha | ha) <;> solve_by_elim)

/-- `enum { A(..), B(.., X, .., Y, ..), C(.., X', .., Y', .., Z', ..) }`, the third variant: three drops. -/
theorem glue_enum023_three {ns : DropEnum023.Names} {fs0 fs1 fs2 : List (Nat × Ty)}
    {tg0 tg1 tg2 : List (Nat × IntType × Int)} {sz toff w : Nat} {fb c1 c2 : Discriminator} {r0 r1 r2 r3 k0 : Int}
    {cs : List ((Int × Int) × Discriminator)} {f1 f2 e1 e2 e3 : Int} {o1 o2 o3 : Nat}
    (hb : DropEnum023.Body prog ns fs0 sz tg0 fs1 tg1 fs2 tg2 toff w fb r0 r1 k0 r2 c1 r3 c2 cs f2 f1 e3 e2 e1) (hp : DropEnum023.Ptrs fp ns)
    (h1 : FieldOff fs2 e1 o1) (h2 : FieldOff fs2 e2 o2) (h3 : FieldOff fs2 e3 o3)
    (hsz : sz % 8 = 0) (hsz' : sz < 4611686018427387904) (ho1 : o1 ≤ sz) (ho2 : o2 ≤ sz) (ho3 : o3 ≤ sz) (hw : 0 < w) (hto : toff + w ≤ sz) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place sz (TagIs toff ⟨.Unsigned, w⟩ fb (((r0, r1), .Known k0) :: ((r1, r2), c1) :: ((r2, r3), c2) :: cs) 2) [(ns.ptr_drop_in_place_39, o1), (ns.ptr_drop_in_place_38, o2), (ns.ptr_drop_in_place_71, o3)] := by
  rintro kx ax kd d off pre post hK hax hoff hle htag ⟨hN1, m1, hd1, hN2, m2, hd2, hN3, m3, hd3, hq⟩
  replace hq := hq.symm
  subst hq
  replace htag := htag.case hto
  rw [show off + toff = Int.toNat (ax + ↑off + ↑toff - ax) by omega] at htag
  dsimp only at hd1 hd2 hd3
  simp only [Nat.cast_add, ← Int.add_assoc] at hd1 hd2 hd3
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, (hd3.length_eq.trans (hd2.length_eq.trans hd1.length_eq)),
    DropEnum023.ptr_drop_in_place ns fs0 sz tg0 fs1 tg1 fs2 tg2 toff w fb r0 r1 k0 r2 c1 r3 c2 cs f2 f1 e3 e2 e1, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hK := getElem?_append_of_some (l₂ := L) hK
  replace hd1 := hd1.append L
  replace hN1 := hN1.append L
  replace hd2 := hd2.append L
  replace hN2 := hN2.append L
  replace hd3 := hd3.append L
  replace hN3 := hN3.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  generalize m2 ++ L = m2 at *
  generalize m3 ++ L = m3 at *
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
    rintro a (ha | ha | ha) <;> solve_by_elim)

/-! ## The drop of an enum value -/

/-- **The drop of a value of an enum with a tag of its own**, variant `d` with the fields `xs` (`VariantV`), its tag's
bytes `tb`: from the glue of that variant and the drops of its fields. -/
theorem DropsV.variant {n : FnName} {sz : Nat} {off : Offset} {it : IntType} {fb : Discriminator}
    {children : List ((Int × Int) × Discriminator)} {d t : Int} {tb : Bytes} {xs : List FG}
    (hg : GlueRuns o prog gp fp vp n sz (TagIs off it fb children d) (FG.glues xs)) (hl : tb.length = it.size)
    (ht : decodeInt it tb = .ok (some (.Int t))) (hd : branchAt children fb t = .Known d)
    (hx : ∀ x ∈ xs, x.Ok o prog gp fp vp sz) : DropsV o prog gp fp vp n sz (VariantV sz off tb (xs.map (·.f))) :=
  .fields hg hx fun _ _ _ h => ⟨⟨t, by rw [← hl, h.2.1]; exact ht, hd⟩, h.2.2⟩

end
end MiniRust.Library
