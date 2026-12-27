import MiniRustTools.Speed.Assumption
import MiniRustTools.Speed.Lazy
import MiniRustTools.Speed.ListIndex
import MiniRustTools.Speed.Obtain
import MiniRustTools.Speed.OmegaMemo
import MiniRustTools.Speed.OmegaNear
import MiniRustTools.Speed.Segment
import MiniRustTools.Speed.Step

/-!
# The fast version of symbolic execution

Importing this module makes `minirust_step` and everything built on it faster (`MiniRustCore/Step/Hooks.lean`). It adds no tactic and no rule; `obtain` on long patterns gets faster too (`Speed/Obtain.lean`), and so do `omega`
(`Speed/OmegaNear.lean`) and `assumption` (`Speed/Assumption.lean`) with many hypotheses.
-/
