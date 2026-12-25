import SB0002.SplitBase
import SB0002.SubLoop

/-! SB-0002: `vec_subrange` as `split` uses it. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library

/-- **`vec_subrange`**, as `split` uses it, from its summary. -/
theorem subs {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Sub.Names} {nV nI nR nX nP} (lib : SubLib prog fp ns nV nI nR nX nP)
    (hb : Sub.Body prog ns) (hp : Sub.Ptrs fp ns) : Subs o prog gp fp vp ns := by
  intro v P ids b dr kx ax kd s e hv hvl hse hen k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3 hX hax
  obtain ⟨cS, pv, D, ids', hc, hB, rfl, -, hs⟩ := Rep.vec_iff.mp hv
  obtain ⟨-, hD, hbd⟩ := seq_byte.mp hs
  exact sub_summary lib hb hp P kx ax kd dr v hbd hvl cS pv D hX hax hB hc (by simpa using hD) s e hse hen cf callers nb ub r raddr out hslot hr x0 x1 x2 x3 acc c k hk h0 h1 h2 h3

end MiniRust.VGTest.SB0002
