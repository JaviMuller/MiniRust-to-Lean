import MiniRustTools.Speed.Lazy
import MiniRustTools.Speed.OmegaMemo
import MiniRustTools.Speed.Step

/-!
# The fast version of symbolic execution

Importing this module makes `minirust_step` and everything built on it faster (`MiniRustCore/Step/Hooks.lean`). It adds no tactic and no rule.
-/
