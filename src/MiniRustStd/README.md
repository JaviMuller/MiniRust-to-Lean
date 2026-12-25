# MiniRustStd: proved functions of `std`

Optional. Summaries of the functions of `std` that VerificationGym's programs call; without them a proof steps through the code of `std`.
[`docs/LIBRARY.md`](../../docs/LIBRARY.md) lists them by Rust name, with their conditions and with what is missing.

One directory per topic: `Memory`, `Option`, `Drop`, `Vec`, `Slice`, `Iter`, `Int`, `Str`, `Rc`. `import MiniRustStd.Vec` brings a whole
topic; a proof imports only the modules that it uses.

* **`Bundles/`** has the function bodies, cut out of the small programs in [`rust/`](rust/README.md). All bundles are there and no bundle
  imports a proof, so a proof waits for the bundles that it is about and for the summaries that it uses, not for every proof before it.
* **`Common.lean`** has the small definitions (bytes of integers and options, a `slice::Iter`'s layout) that several topics share.

A new summary: its bundle in `Bundles/`, the theorem in a module of its topic (one module per theorem when the proof takes minutes), a row in
`docs/LIBRARY.md`.
