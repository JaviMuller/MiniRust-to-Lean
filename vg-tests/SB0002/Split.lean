import SB0002.SplitDrops
import SB0002.SplitEnter
import SB0002.SplitEq0
import SB0002.SplitEq1
import SB0002.SplitGt0B
import SB0002.SplitGt1B
import SB0002.SplitLeafB
import SB0002.SplitLt0
import SB0002.SplitLt1B
import SB0002.SplitReturn
import SB0002.SplitRight
import SB0002.SplitTactic
import SB0002.SplitWhole

/-! SB-0002: `Rope::split`, for every rope. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Spl.Names}

theorem seq {R I : Machine BasicMemory → Prop} {Q : Outcome → Machine BasicMemory → Prop} {M : Machine BasicMemory} {d : Nat}
    (hd : Entry.depth M = d) (h : Reaches o R Q M) (hR : ∀ M, R M → Entry.depth M = d) (k : ∀ M, R M → Reaches o I Q M) : Reaches o I Q M :=
  Reaches.bind h fun M' h' => by have := k M' h'; unfold Reaches at this; rw [hR M' h', ← hd] at this; exact this

section
variable {c : List Nat} {pre : List Allocation} {es : List (RepV × Bytes)} {b : Bytes} {i : Int} {z : Bool} {t1 t2 : T}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {ub : Option BbName} {r : Nat} {raddr : Int} {out : String} {M : Machine BasicMemory}
theorem At1.depth (h : At1 prog gp fp vp ns c pre es b i z cf callers nb ub r raddr out M) : Entry.depth M = callers.length + 2 := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ := h; rfl
theorem At3.depth (h : At3 prog gp fp vp ns c pre es b i z cf callers nb ub r raddr out M) : Entry.depth M = callers.length + 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ := h; rfl
theorem At43.depth (h : At43 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M) : Entry.depth M = callers.length + 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h; rfl
theorem At68.depth (h : At68 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M) : Entry.depth M = callers.length + 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h; rfl
theorem At60.depth (h : At60 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M) : Entry.depth M = callers.length + 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := h; rfl

/-- From the end of a case to the return. -/
theorem spl_end (hb : Spl.Body prog ns) (hp : Spl.Ptrs fp ns) (hD : ∀ v, DropsV o prog gp fp vp ns.ptr_drop_in_place_9 24 (vecR v))
    (hh : ∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) (hslot : RetSlot pre r raddr 96 8) (hr : LocalAddr raddr 8 96) (hd : Entry.depth M = callers.length + 2)
    (h : Reaches o (At43 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M) :
    Reaches o (CallExitO prog gp fp vp c pre r raddr (fun bs es => ∃ b1 b2, bs = b1 ++ b2 ∧ es = [(ropeR t1, b1), (ropeR t2, b2)]) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M :=
  seq hd h (fun _ => At43.depth) fun _ h1 => seq (At43.depth h1) (spl_kids hb hp h1) (fun _ => At68.depth) fun _ h2 =>
    seq (At68.depth h2) (spl_vec hb hp hD h2) (fun _ => At60.depth) fun _ h3 => spl_return hb hp hh hslot hr h3
end

/-- The child `t` in its box. -/
theorem Own.kid {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {t : T} {p : Option (Nat × Int)} (ht : t.isNil = false) (hO : Ok t)
    (hp : BoxTarget 48 X p) (h : Own c pre X ((optR t, optPtrBytes p) :: es)) :
    ∃ k a d, p = some (k, a) ∧ BoxAddr a 48 ∧ d.length = 48 ∧ X[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ (∃ v, TypedH X (optBoxTy 48 8) v (ptrBytes k a)) ∧
      (∃ v, TypedH X ropeTy v d) ∧ Own c pre X ((cellR k a d, []) :: (ropeR t, d) :: es) := by
  obtain ⟨_, h0⟩ := Own.has h (List.mem_cons_self ..)
  obtain ⟨k, a, d, e1, e2, e3, e4, h'⟩ := Own.unbox ht h
  have ep : p = some (k, a) := by
    have hc : ∀ a, BoxAddr a 48 → 0 ≤ a ∧ a < U64_MOD := fun a h => by simp only [BoxAddr] at h; omega
    refine Entry.optPtrBytes_inj (c' := some (k, a)) e1 ?_ (hc a e2)
    rcases p with _ | ⟨k', a'⟩
    · trivial
    · exact hc a' hp.1
  subst ep
  exact ⟨k, a, d, rfl, e2, e3, e4, optR_typed h0, Own.typed h' t d hO (.tail _ (.head _)), h'⟩

/-- **`Rope::split`** of a rope of any shape. -/
theorem split_splits {nI : OptBoxIsNone.Names} {nW : OptBoxUnwrap.Names} {nB : BoxDrop.Names} {nV : VecNew.Names} {nN : VecLen.Names}
    {nL : Leaf.Names} {nK : Cat.Names} {nU : Sub.Names} (hb : Spl.Body prog ns) (hp : Spl.Ptrs fp ns) (lib : SplLib o prog gp fp vp ns nI nW nB nV nN nL nK nU) :
    ∀ t : T, Ok t → t.str.length < TWO_POW_31 → Splits o prog gp fp vp (Spl.Rope_split ns) t := by
  have hD := lib.hD
  intro t
  induction t with
  | nil =>
    intro _ _ i _ pre c b hH
    obtain ⟨_, _, -, -, h, -⟩ := hH; exact h.elim
  | node l r v w ihl ihr =>
    intro hOk hlen i hi pre c b hH hnd hh k rr raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hra h0 h1 h2
    subst hk
    have o0 := Own.start hnd hH hh
    obtain ⟨vT, tT⟩ := Own.typed o0 _ b hOk (.head _)
    obtain ⟨cap, pv, pl, pr, rfl, -, epl, epr, hl, hr, own⟩ := Own.fields o0
    have fin := fun t1 t2 h => @spl_end o prog gp fp vp ns c pre t1 t2 cf callers nb ub rr raddr out
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 96 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(nodeB cap pv v.length pl pr w).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Spl.Rope_split ns) 104 pre.length x0 x1 x2 nb ub rr raddr :: cf :: callers) out ch) hb hp hD hh hslot hra rfl h
    by_cases hn : (l.isNil && r.isNil) = true
    · -- a leaf
      rw [Bool.and_eq_true, T.isNil_iff, T.isNil_iff] at hn; obtain ⟨rfl, rfl⟩ := hn
      have hw : w = v.length := hOk.1.2.2.2.2
      rw [T.str_node_nil] at hi hlen
      subst hw
      cases pl with
      | some _ => cases epl
      | none =>
      cases pr with
      | some _ => cases epr
      | none =>
      rw [T.split_leaf]
      refine fin _ _ (seq rfl (spl_enter hb hp lib.bI lib.pI lib.eI (Own.noChild (Own.noChild own)) tT hl i (by omega) (by omega) rr raddr x0 x1 x2 acc cf callers nb ub ch out h0 h1 h2)
        (fun _ => At1.depth) fun _ g1 => seq (At1.depth g1) (spl_to3 hb hp lib.bI lib.pI lib.eI hr g1) (fun _ => At3.depth) fun _ g3 => ?_)
      exact spl_leaf (w := 0) hb hp lib (by omega) (by omega) rfl hlen hi g3
    · have hn : (l.isNil && r.isNil) = false := by simpa using hn
      obtain ⟨rfl, hw, hsl, wl, wr, q1, q2, q3, q4⟩ := hOk.1.cases hn hi
      have hOl : Ok l := ⟨wl, by omega⟩
      have hOr : Ok r := ⟨wr, by omega⟩
      have ent := fun es (own : Own c pre pre es) => spl_enter (o := o) (gp := gp) (vp := vp) (es := es) hb hp lib.bI lib.pI lib.eI own tT hl i (by omega) (by omega) rr raddr x0 x1 x2 acc cf callers nb ub ch out h0 h1 h2
      cases hln : l.isNil
      · -- a left child
        have hw0 : w ≠ 0 := fun h => by rw [q2 h] at hln; cases hln
        cases hrn : r.isNil
        · -- and a right one
          have own := Own.front (es := [(optR l, optPtrBytes pl)]) own
          obtain ⟨kr, ar, dr, rfl, har, hdr, hkr, ⟨vor, tOr⟩, ⟨vdr, tdr⟩, own⟩ := Own.kid hrn hOr hr own
          have own := Own.front (es := [(cellR kr ar dr, []), (ropeR r, dr)]) own
          obtain ⟨kl, al, dl, rfl, hal, hdl, hkl, ⟨vol, tOl⟩, ⟨vdl, tdl⟩, own⟩ := Own.kid hln hOl hl own
          have g := ent _ own
          rcases Nat.lt_trichotomy i w with hlt | rfl | hgt
          · rw [T.split_lt1 hlt hrn]
            obtain ⟨s1, s2⟩ := T.split_short wl (i := i) (by omega)
            refine fin _ _ (seq rfl g (fun _ => At1.depth) fun _ g1 => ?_)
            exact spl_lt1 hb hp lib (by omega) (by omega) hOl (by omega) (ihl hOl (by omega)) (by omega) hOr (ok_cat (wl.split (by omega)).2.1 wr (by omega)) hkl hal hdl tOl tdl hkr har hdr tOr tdr g1
          · rw [T.split_eq1 hw0 hrn]
            refine fin _ _ (seq rfl g (fun _ => At1.depth) fun _ g1 => ?_)
            exact spl_eq1 hb hp lib (by omega) (by omega) hOl hOr rfl (by omega) hkl hal hdl tOl tdl hkr har hdr tOr tdr g1
          · rw [T.split_gt1 hgt hln]
            obtain ⟨s1, s2⟩ := T.split_short wr (i := i - w) (by omega)
            refine fin _ _ (seq rfl g (fun _ => At1.depth) fun _ g1 => ?_)
            exact spl_gt1 hb hp lib (by omega) (by omega) hOr (by omega) (by omega) (by omega) (by omega) (ihr hOr (by omega)) hOl (ok_cat wl (wr.split (by omega)).1 (by omega)) hkl hal hdl tOl tdl hkr har hdr tOr tdr g1
        · -- and no right one
          have hiw := q3 hrn
          rw [T.isNil_iff] at hrn; subst hrn
          cases pr with
          | some _ => cases epr
          | none =>
          have own := Own.noChild (Own.front (es := [(optR l, optPtrBytes pl)]) own)
          obtain ⟨kl, al, dl, rfl, hal, hdl, hkl, ⟨vol, tOl⟩, ⟨vdl, tdl⟩, own⟩ := Own.kid hln hOl hl own
          have g := ent _ own
          rcases Nat.lt_or_eq_of_le hiw with hlt | rfl
          · rw [T.split_lt0 hlt hln]
            refine fin _ _ (seq rfl g (fun _ => At1.depth) fun _ g1 => ?_)
            exact spl_lt0 hb hp lib (by omega) (by omega) hOl (by omega) (ihl hOl (by omega)) (by omega) hkl hal hdl tOl tdl g1
          · rw [T.split_eq0 hw0 hln]
            refine fin _ _ (seq rfl g (fun _ => At1.depth) fun _ g1 => ?_)
            exact spl_eq0 hb hp lib (by omega) (by omega) hOl rfl (by omega) hkl hal hdl tOl tdl g1
      · -- no left child
        have hrn : r.isNil = false := by rw [hln] at hn; simpa using hn
        have hw0 := q1 hln
        rw [T.isNil_iff] at hln; subst hln; subst hw0
        cases pl with
        | some _ => cases epl
        | none =>
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [T.split_zero hrn]
          have g := ent _ o0
          obtain ⟨kr, ar, dr, rfl, -⟩ := Own.kid hrn hOr hr (Own.noChild own)
          refine fin _ _ (seq rfl g (fun _ => At1.depth) fun _ g1 => seq (At1.depth g1) (spl_to3 hb hp lib.bI lib.pI lib.eI hr g1) (fun _ => At3.depth) fun _ g3 => ?_)
          exact spl_whole (v := []) hb hp lib (Int.le_refl 0) (by omega) hOk rfl tT g3
        · rw [T.split_gt0 hi0 hrn]
          obtain ⟨kr, ar, dr, rfl, har, hdr, hkr, ⟨vor, tOr⟩, ⟨vdr, tdr⟩, own⟩ := Own.kid hrn hOr hr (Own.noChild own)
          have g := ent _ own
          refine fin _ _ (seq rfl g (fun _ => At1.depth) fun _ g1 => seq (At1.depth g1) (spl_to3 hb hp lib.bI lib.pI lib.eI hr g1) (fun _ => At3.depth) fun _ g3 => ?_)
          exact spl_gt0 hb hp lib (Int.le_refl 0) (by omega) hOr (by omega) (by omega) (by omega) (by omega) (ihr hOr (by omega)) hkr har hdr tOr tdr g3

end MiniRust.VGTest.SB0002

#print axioms MiniRust.VGTest.SB0002.split_splits
