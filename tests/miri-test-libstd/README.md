# miri-test-libstd: the standard library's own tests

- **Upstream:**
  - `upstream/harness/` = rust-lang/miri-test-libstd @ b19123a (the newest commit whose
    `rust-version` is nightly-2026-05-01): `run-test.sh`, `ci-test.sh` (which crates and Miri
    flags CI uses), `rust-src.diff`.
  - `upstream/library/` = rust-lang/rust `library/` @ f53b654a8, plus the `backtrace` submodule
    @ 28ec93b. It is identical to the `rust-src` component of nightly-2026-05-01, so you can
    pass it as `MIRI_LIB_SRC`. The tests are `coretests/` (~1.4k `#[test]`), `alloctests/`
    (~0.8k), unit tests in `alloc/` and `std/`, and doctests.
- **Oracle:** run under Miri with `upstream/harness/run-test.sh` (e.g.
  `MIRI_LIB_SRC=$PWD/upstream/library ./upstream/harness/run-test.sh core`). Miri comes with the
  pinned nightly (`scripts/setup_toolchain.py`). The tests check themselves with `assert!`, so
  the expected outcome is "stop" unless Miri says otherwise.
- **Export: to do, and last** (heavy; see the brief). These are `#[test]` functions run by the
  libtest harness, which minimize is unlikely to translate. A likely route is to generate one
  program per test function, with a `fn main` that calls it, and feed that to minimize. Ask Javier
  before you invest heavily here.
