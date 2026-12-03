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
- **Export:** `scripts/export_libstd_tests.py` (Javier, 2026-12-03: `coretests` and
  `alloctests` only; no `std` unit tests, no doctests). libtest is not translatable (threads,
  panic catching), so every `#[test]` becomes its own program. The upstream tree is not
  edited; a copy of `library/<crate>` under `build/libstd-export/` is adapted (its `tests/` and
  `testing/`): `#[test]` becomes `#[cfg_attr(minirust_list, test)]`, and tests and modules
  become `pub(crate)`, so that a generated `main` can call a test (a `Result` return is
  unwrapped).
- **Dependencies:** the tests' dev-dependencies `rand` and `rand_xorshift` (and `rand_core`)
  are fetched by cargo and built with `minimize` as rustc into `build/libstd-deps-target/`. The
  exporter checks every fetched package against the version and checksum of the vendored
  `upstream/library/Cargo.lock`, so nothing outside upstream's pins is used.
- **Listing:** per top-level module, a crate root with that module and the helper modules (the
  ones without tests, e.g. alloctests' `testing`) lists the tests with the test expansion of
  `minimize` as rustc (`--test -Zunpretty=expanded`, with `--cfg miri`): path, `#[ignore]`
  (Miri's `cfg_attr(miri, ignore)` included: those are `skipped`) and `#[should_panic]`.
  Macro-generated tests are included. Each test is then translated by `minimize` (with
  `--cfg miri`, as Miri runs the suite) into `json/<crate>/<path>.json`, and `minirun` runs it
  (`reference`).
- **Expected result:** `stop`, or `abort` for `#[should_panic]` (a panic aborts a MiniRust
  program: nothing catches it). stdout is not compared. Miri is not run as a second oracle.
