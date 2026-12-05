# Idiom probes

Small Rust programs, one idiom each (`Vec::sort`, `BTreeMap`, `Rc<RefCell<_>>`, slice patterns,
iterator adapters, `to_string`, …), that show which Rust idioms a VerificationGym translation
may use and which missing feature each one reaches. They are the evidence behind the A5 order in
`docs/PLAN-VG-SUPPORT.md`. A probe is never adapted to the tools: it is plain idiomatic Rust
that passes natively.

```bash
MEM=12G SECS=3000 scripts/capped.sh python3 -I tools/idiom-probes/run.py [--filter S] [--jobs N]
```

For each `probes/<name>.rs`: native run, census (`tools/mir-census` + `docs/features.toml`, with
the features of minimize patches 11-13 counted as supported), `minimize`, `minirun`, `interp`.
The results go to `results.json` (committed); build outputs go to `build/idiom-probes/`.
Add a probe when a translation uses an idiom that isn't covered yet.

## Results (2026-12-05, minimize patches 01-14)

| Result | Probes |
|---|---|
| translate, `minirun` = `interp` = stop (25 of 50) | `array_iter_2d`, `assert_eq`, `binary_search`, `bit_ops`, `box_list`, `box_tree_no_array`, `char_ops`, `closures_dyn`, `display_format_literal`, `i128`, `isqrt_ilog`, `mem_swap_replace`, `minmax_cmp`, `option_result`, `rc_refcell_list`, `rc_weak`, `string_build`, `string_chars`, `struct_derive`, `traits_generics`, `vec2d`, `vec_extend_concat`, `vec_ops`, `vecdeque`, `while_loop_index` |
| translate, UB in both (3) | `display_format`, `debug_format`, `to_string_format`: formatting a runtime value (`docs/UPSTREAM-BUGS.md`, S1) |
| arithmetic intrinsics (`saturating_add/sub`) | `binaryheap`, `checked_arith`, `chunks_split`, `iter_chain_fold`, `iter_combinators` |
| slice patterns | `slice_pattern`, `parse_int` (`from_ascii_radix`), `vec_with_capacity_pop` (`first`, `last`) |
| custom DSTs | `array_for_by_value` and `box_tree` (`for x in [a, b, c]`: `array::IntoIter::unsize_mut`) |
| sorting: union constants + custom DSTs + arithmetic intrinsics | `vec_sort`, `slice_sort_array`, `sort_by_key`, `iter_sorted_dedup_by`, `strings_sort_cmp` |
| sorting: fn pointers in constants + custom DSTs | `sort_unstable` |
| Box built from its parts | `btreemap`, `btreeset` |
| SIMD (out of scope) | `string_split_trim` (`str::split` → `memchr`) |
| OS / panic runtime (out of scope or not planned) | `hashmap`, `println`, `panic_overflow` (`catch_unwind`) |
