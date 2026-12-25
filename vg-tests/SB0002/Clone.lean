import SB0002.CloneEnd
import SB0002.CloneLeft0
import SB0002.CloneLeft1
import SB0002.CloneRight0
import SB0002.CloneRight1

/-! SB-0002: `Rope::clone`. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **`Rope::clone`**, one node. -/
theorem clo_node {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Clo.Names} (hb : Clo.Body prog ns) (hp : Clo.Ptrs fp ns)
    {nX} (lib : CloLib prog gp fp ns nX) {l r' : T} {v : List Int} {w : Nat} (hO : Ok (.node l r' v w))
    {nC : VecClone1.Names} {Mx : Int} (bC : VecClone1.Body prog nC (.Int ⟨.Unsigned, 1⟩) 1 1 1 1 Mx) (pC : VecClone1.Ptrs fp nC) (eC : nC.Vec_clone = ns.Vec_clone)
    (hC : ClonesVec o prog gp fp vp nC.Vec_clone (callFrame1 (VecClone1.Vec_clone nC (.Int ⟨.Unsigned, 1⟩) 1 1 1 1 Mx) 8))
    (hl : l.isNil = false → Clones o prog gp fp vp ns l) (hr' : r'.isNil = false → Clones o prog gp fp vp ns r') : Clones o prog gp fp vp ns (.node l r' v w) := by
  intro pre b ids k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hT hk hslot hr h0 h1 hX hax hkr
  subst hk
  have h6 : Reaches o (At6 prog gp fp vp ns l pre kx ax cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (Clo.Rope_clone ns) 16 pre.length x0 x1 nb ub r raddr :: cf :: callers) out c) := by
    cases h : l.isNil with
    | true => exact clo_left0 hb hp lib hO hT r raddr cf callers nb ub out kx ax kd hX hax x0 x1 acc c h0 h1 h
    | false => exact clo_left1 hb hp lib hO (hl h) hT r raddr cf callers nb ub out kx ax kd hX hax x0 x1 acc c h0 h1 h
  refine h6.bind fun M hM => ?_
  have e : ∀ m : Machine BasicMemory, Entry.depth (soloMachine prog gp fp vp (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
      acc (callFrame1 (Clo.Rope_clone ns) 16 pre.length x0 x1 nb ub r raddr :: cf :: callers) out c) = Entry.depth m → ReachesF o (Entry.depth m) (CallExitO prog gp fp vp [] pre r raddr
        (fun bs es => es = [(ropeR (.node l r' v w), bs)]) cf callers nb out) (fun _ _ => False) M → ReachesF o (Entry.depth (soloMachine prog gp fp vp (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
      acc (callFrame1 (Clo.Rope_clone ns) 16 pre.length x0 x1 nb ub r raddr :: cf :: callers) out c)) (CallExitO prog gp fp vp [] pre r raddr
        (fun bs es => es = [(ropeR (.node l r' v w), bs)]) cf callers nb out) (fun _ _ => False) M := fun m he hm => he ▸ hm
  refine e M (by obtain ⟨a, B, L, J, acc, c, -, -, -, -, rfl⟩ := hM; rfl) ?_
  have h11 : Reaches o (At11 prog gp fp vp ns l r' pre kx ax cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M := by
    cases h : r'.isNil with
    | true => exact clo_right0 hb hp lib hO hT r raddr cf callers nb ub out kx ax kd hX hax hM h
    | false => exact clo_right1 hb hp lib hO (hr' h) hT r raddr cf callers nb ub out kx ax kd hX hax hM h
  show Reaches _ _ _ _
  refine h11.bind fun N hN => ?_
  have hd : Entry.depth M = Entry.depth N := by
    obtain ⟨a, B, L, J, acc, c, -, -, -, -, rfl⟩ := hM
    obtain ⟨a, B, L, R, a10, a11, I, J, acc, c, -, -, -, -, -, -, -, rfl⟩ := hN
    rfl
  rw [hd]
  exact clo_end hb hp lib hO bC pC eC hC hT r raddr cf callers nb ub out kx ax kd hX hax hslot hr hkr hN

/-- **`Rope::clone`**. -/
theorem clones {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Clo.Names} (hb : Clo.Body prog ns) (hp : Clo.Ptrs fp ns)
    {nX} (lib : CloLib prog gp fp ns nX)
    {nC : VecClone1.Names} {Mx : Int} (bC : VecClone1.Body prog nC (.Int ⟨.Unsigned, 1⟩) 1 1 1 1 Mx) (pC : VecClone1.Ptrs fp nC) (eC : nC.Vec_clone = ns.Vec_clone)
    (hM : OBJECT_BYTES_SUP ≤ Mx) : ∀ t : T, Ok t → Clones o prog gp fp vp ns t
  | .nil, _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
  | .node l r v w, hO =>
    clo_node hb hp lib hO bC pC eC (clonesVec nC Mx bC pC hM) (fun _ => clones hb hp lib bC pC eC hM l hO.left) (fun _ => clones hb hp lib bC pC eC hM r hO.right)

end MiniRust.VGTest.SB0002
