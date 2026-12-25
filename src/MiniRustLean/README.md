# MiniRustLean: the interpreter

The port of the MiniRust specification, one module per spec file, the function `interp` that tests run and theorems are about, and the
importer of `minimize`'s JSON. The [README](../../README.md#lean-modules-and-the-spec) maps modules to spec files;
[`docs/DEVIATIONS.md`](../../docs/DEVIATIONS.md) lists the differences.

This is the trusted part: the semantics, plus Lean's kernel. The proof libraries on top of it are checked by the kernel and need no trust. It
imports only core Lean and Std, no Mathlib.
