# Idiom probes

Small Rust programs, one idiom each (`Vec::sort`, `BTreeMap`, `Rc<RefCell<_>>`, slice patterns,
iterator adapters, `to_string`, …), that show which Rust idioms a VerificationGym translation
may use and which missing feature each one reaches. They are part of the evidence for which features of
`minimize` come next (`docs/PROGRESS.md`). A probe is never adapted to the tools: it is plain idiomatic Rust
that passes natively.

```bash
MEM=12G SECS=3000 scripts/capped.sh python3 -I tools/idiom-probes/run.py [--filter S] [--jobs N]
```

For each `probes/<name>.rs`: native run, census (`tools/mir-census` + `docs/features.toml`), `minimize`, `minirun`, `interp`.
The results go to `results.json` (committed); build outputs go to `build/idiom-probes/`.
Add a probe when a translation uses an idiom that isn't covered yet.

## Results (2026-12-07, minimize patches 01-18)

| Result | Probes |
|---|---|
| translate, `minirun` = `interp` = stop (35 of 50) | `array_for_by_value`, `array_iter_2d`, `assert_eq`, `binary_search`, `binaryheap`, `bit_ops`, `box_list`, `box_tree`, `box_tree_no_array`, `char_ops`, `checked_arith`, `chunks_split`, `closures_dyn`, `display_format_literal`, `i128`, `isqrt_ilog`, `iter_chain_fold`, `iter_combinators`, `mem_swap_replace`, `minmax_cmp`, `option_result`, `parse_int`, `rc_refcell_list`, `rc_weak`, `slice_pattern`, `string_build`, `string_chars`, `struct_derive`, `traits_generics`, `vec2d`, `vec_extend_concat`, `vec_ops`, `vec_with_capacity_pop`, `vecdeque`, `while_loop_index` |
| translate, UB in both (3) | `display_format`, `debug_format`, `to_string_format`: formatting a run-time value (`docs/UPSTREAM-BUGS.md`, S1) |
| union constants (5) | `vec_sort`, `slice_sort_array`, `sort_by_key`, `iter_sorted_dedup_by`, `strings_sort_cmp` |
| function pointers in constants (1) | `sort_unstable` |
| `Box` built from its parts (2) | `btreemap`, `btreeset` |
| SIMD (1) | `string_split_trim` (`str::split` → `memchr`); patch 21, which adds SIMD, is newer than these results |
| operating system, panic runtime (3), not planned | `hashmap`, `println`, `panic_overflow` (`catch_unwind`) |
