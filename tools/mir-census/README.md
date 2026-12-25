# mir-census: which Rust features does a program reach?

A rustc driver that compiles a program as `minimize` does (the same flags, the same sysroot, so the same MIR) and walks every function
the program can reach from `main`, the standard library included. It prints JSON: the *facts* (types, statements, casts, intrinsics,
foreign functions, constants …, as `kind:detail` strings such as `ty:float:f64`), with the place where each was first seen.

It shares no code with `minimize`. Where `minimize` stops at the first construct it cannot translate, the census lists all of them. So
`scripts/feature_filter.py` can say before a translation which features a test needs (`docs/features.toml`, `docs/FEATURES.md`), and a
disagreement with `minimize` points at a problem in one of the two.

```bash
python3 -I scripts/feature_filter.py --build                  # build it into build/mir-census-target, then census the suites
MINIRUST_SYSROOT=$PWD/build/minirust-sysroot build/mir-census-target/release/mir-census --edition=2021 file.rs
```

It needs the pinned nightly and the sysroot that `scripts/export_minirust_tests.py` builds. The second command also needs
`RUSTUP_TOOLCHAIN` and the nightly's `lib` folder on `LD_LIBRARY_PATH`, as `env_base` in `scripts/exportlib.py` sets them.
The panic entry points are not entered, as in MiniRust's translation (`PANIC_ENTRIES` in `src/main.rs`).
