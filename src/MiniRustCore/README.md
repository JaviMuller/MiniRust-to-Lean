# MiniRustCore: what every proof needs

The rules and tactics to prove a theorem about `interp`, and nothing that only saves time or work. With this library, `MiniRustLean` and
`MiniRustEntry` every VerificationGym problem can be stated, and proved by stepping through all the code that runs, that of `std` included
([`docs/SETUPS.md`](../../docs/SETUPS.md)).

| Directory | What |
| --- | --- |
| `Equations/` | the interpreter as rewrite rules: the simp sets `minirust_unfold` (one equation per construct, checked by `scripts/check_constructs.sh`) and `minirust_simps` (the general lemmas that execution needs) |
| `Logic/` | what is proved: `Exec` (machine steps, loop rule), `Partial` and `Total` (partial and total correctness), `Call` (function summaries), `Fuel`, `WP` (`Std.WP`), `Angelic` (`predict`) |
| `Step/` | symbolic execution: `minirust_step`, `minirust_run`, `minirust_call`, `minirust_return` and what they are made of |
| `Values/` | bytes of integers, pointers and slices of any length; names of the integer bounds |
| `Start/` | `minirust_program`, `Machine.init` of any program, `Entry.call` from a summary of the entry function |

It imports `MiniRustLean` only. `Step/Hooks.lean` holds the places where a faster execution can plug in (`MiniRustTools.Speed.Engine`); without
it the same tactics work, slower.
