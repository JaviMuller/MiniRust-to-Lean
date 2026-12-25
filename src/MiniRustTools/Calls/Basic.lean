import MiniRustTools.Bundles.Open
import MiniRustTools.Calls.Apply
import MiniRustTools.Calls.Facts
import MiniRustTools.Calls.Return

/-!
# What every summary of a function with calls uses

Execute up to a call (`Steps.lean`), apply the callee's summary (`Apply.lean`, `Side.lean`), close at the return (`Return.lean`); the facts all of
these need from the hypotheses (`Facts.lean`), and the functions of a bundle (`Bundles/Open.lean`).
-/
