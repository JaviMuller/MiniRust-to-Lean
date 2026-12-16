import MiniRustLean.Proof.Step
import MiniRustLean.Proof.Bytes

/-!
# The curated simp set `minirust_simps` (plan step 4.1)

The general lemmas symbolic execution needs, collected from every step of the example proofs with
`set_option minirust.collectSimp true` (`simp?` in `minirust_exec`), minus the definitions and
equations of `minirust_unfold` and the hypotheses. `minirust_simp` uses `simp only` with this set
instead of the whole default simp set (all of Mathlib's `@[simp]` lemmas), whose search was ~75%
of every step (`docs/PERFORMANCE.md`). The default simprocs (`Nat.reduceAdd`, `reduceIte`, …)
stay active under `simp only`.

When a proof gets stuck with this set but not with `set_option minirust.fullSimp true`, the
missing lemma belongs here (`minirust.collectSimp` on that proof shows it).
-/

namespace MiniRust

attribute [minirust_simps] u64Bytes_toList_length u64Bytes_size

attribute [minirust_simps]
  -- order/arithmetic normalisers used by factorial_spec (harvest of 2026-12-01)
  zero_lt_one sub_neg Nat.cast_one  Nat.cast_ite Nat.cast_mul
  not_le not_lt add_zero Nat.cast_zero inf_of_le_left or_true
  tsub_self lt_self_iff_false sub_self add_pos_iff lt_add_iff_pos_left mul_one
  sup_of_le_right Nat.cast_add tsub_zero add_tsub_cancel_left le_add_iff_nonneg_right lt_add_iff_pos_right
  Nat.one_lt_ofNat Int.ediv_one add_tsub_cancel_right add_lt_add_iff_left add_lt_add_iff_right le_max_iff
  UInt8.toNat_add Int.toNat_natCast_add_one UInt8.ofNat_add Nat.one_le_ofNat Nat.one_lt_cast add_lt_iff_neg_left
  add_sub_cancel_left sub_zero  Nat.toString_eq_repr forall_exists_index
  -- the integer decode/encode path (u64 loop variables; collected from factorial/fibonacci)
  Int.natCast_emod sup_of_le_left Nat.cast_ofNat dvd_refl Nat.mod_mod_of_dvd Nat.mod_mod one_mul zero_mul pow_zero zero_add Except.ok.injEq forall_eq'
  ite_true ite_false dite_true dite_false if_true if_false
  Array.set!_eq_setIfInBounds BEq.rfl Bool.and_eq_true Bool.and_self Bool.decide_and
  Bool.false_eq_true Bool.not_eq_eq_eq_not Bool.not_true Bool.or_eq_true ExceptT.stM_eq
  Functor.map_map Int.cast_ofNat_Int Int.emod_one Int.toString_eq_repr List.getElem!_eq_getElem?_getD
  List.getElem!_toArray List.length_eq_zero_iff List.length_nil List.lookup List.lookup_isSome_iff
  List.nil_append List.size_toArray MachineM.bindK_error MachineM.bindK_ite MachineM.bindK_ok
  Nat.shiftRight_eq_div_pow Nat.zero_add Option.isSome_none Prod.exists afterStep_error
  afterStep_ite and_true bind_assoc bind_map_left bind_pure_comp
  bne_iff_ne decide_eq_false_iff_not decide_eq_true_eq decide_false exists_and_right
  exists_eq_right' ge_iff_le gt_iff_lt id_map' implies_true
  ite_not map_bind ne_eq outcomeOk_noBehavior List.length_cons
  not_true_eq_false Array.size_replicate Bool.ite_false_left Bool.not_and Bool.not_false
  Int.natCast_pos Int.not_le Int.not_lt Int.toNat_natCast Int.toNat_neg_natCast
  Int.toNat_zero List.any_eq_false List.any_eq_true List.contains_eq_mem List.forIn_map
  List.getElem_cons_zero List.isEmpty_iff List.map_reverse List.mem_append List.mem_cons
  List.mem_filter List.mem_range List.not_mem_nil List.reverse_reverse MachineM.pair_ite
  Nat.lt_add_one Option.map_eq_some_iff afterStep_ok beq_iff_eq decide_true
  false_or forall_eq getElem?_pos imp_self or_false
  pure_bind List.lookup.eq_2 List.set_cons_zero List.getElem_cons_succ Nat.div_one
  Bool.true_eq_false List.cons_append List.foldl_nil ite_self and_false
  exists_const false_and List.foldl_cons Nat.mul_one Int.add_zero
  List.lookup_cons_self Nat.min_eq_left List.getElem_toArray Nat.add_one_sub_one List.mapM_nil
  Int.ofNat_toNat Nat.sub_self exists_eq_left not_and Bool.not_eq_true
  Int.max_assoc List.foldl_toArray' List.push_toArray List.setIfInBounds_toArray List.set_cons_succ
  and_imp Int.zero_add List.reverse_cons List.reverse_nil true_and
  List.map_nil Int.lt_irrefl Int.sub_self List.forIn_nil List.getElem?_toArray
  List.mapM_cons or_self Option.map_some Option.pure_def List.length_append
  List.append_assoc List.take_nil List.zip_nil_right List.drop_zero List.extract_eq_take_drop
  List.extract_toArray List.map_cons List.take_succ_cons Nat.one_mul Option.bind_eq_bind
  Option.getD_some Ty.decode.eq_2 exists_eq_or_imp List.attach_nil Nat.pow_zero
  Nat.sub_zero Nat.zero_mul List.filter Nat.add_zero map_pure
  Array.replicate_zero Ty.encode.eq_2 List.forIn_cons LocalName.mk.injEq UInt8.toNat_zero
  Nat.add_left_cancel_iff List.getElem_append_right Int.zero_mul List.all_nil List.foldlM_nil
  Ty.encode.eq_4 List.range_one List.set_append_right Nat.zero_mod Array.replicate_one
  Int.max_add_right List.replicate_zero Nat.add_sub_cancel_left Nat.le_add_right Nat.add_lt_add_iff_right
  Ty.encode.eq_1 check_abi_compatibility.eq_4 Int.natCast_add Int.natCast_ediv Int.natCast_mul
  Nat.lt_add_left_iff_pos Nat.zero_lt_succ Array.foldl_push' Array.size_push List.find?
  Bool.and_true Nat.add_lt_add_iff_left Std.le_refl Int.dvd_refl Int.emod_emod_of_dvd
  List.foldl_append List.zipIdx_cons List.zipIdx_nil List.zip_cons_cons Ty.decode.eq_1
  and_self outcomeOk_term Bool.or_self List.drop_nil List.drop_succ_cons
  List.take_zero UInt8.toNat_ofNat' bind_pure bne_self_eq_false not_false_eq_true
  Array.getElem_setIfInBounds_ne Array.size_setIfInBounds Bool.and_false Bool.true_and List.any_cons
  List.any_nil List.any_toArray' List.cons_ne_self MachineM.catchK_error MachineM.catchK_ite
  MachineM.catchK_ok Nat.left_eq_add Nat.lt_add_right_iff_pos Ordering.then_eq String.empty_append
  ThinPointer.mk.injEq Ty.beq.eq_4 Ty.decode.eq_4 check_abi_compatibility.eq_1 Int.compare_eq_lt
  Int.toNat_one Int.zero_emod List.attach_cons List.foldlM_cons Nat.zero_shiftRight
  Option.getD_none false_implies Bool.false_or Bool.or_false Bool.or_true
  Int.compare_eq_gt Int.sub_zero List.any_append Nat.div_self Nat.one_mod
  UInt8.ofNat_one imp_false not_exists
  -- pointer values (collected from swap_spec, 2026-12-02): decoding the provenance of pointer
  -- bytes (`head?`, `getLast?`), stack frames as arrays
  List.head?_cons List.head?_nil List.getLast?_cons_cons List.getLast?_nil List.getLast?_singleton
  Array.back?_push List.back?_toArray Int.zero_le_ofNat Nat.ofNat_lt_cast zero_lt_four
  -- structs and enums (collected from point_spec, option_spec): field offsets (`take`/`drop`),
  -- the discriminant written through `StateT`
  List.all_cons List.all_nil List.length_drop List.length_take id_eq inf_eq_left ite_mul
  List.append_nil List.find?_cons_of_pos List.find?_cons_of_neg StateT.run_bind StateT.run_modify
  StateT.run_get StateT.run_set StateT.run_pure StateT.run_monadLift
  -- found by scripts/proof_probe.py on suite programs (2026-12-02): array stores, failed loads,
  -- the first allocation's address hint
  List.flatten_cons List.flatten_nil List.range_zero List.isEmpty_cons Option.map_none
  not_lt_zero getElem!_neg IsEmpty.forall_iff UInt64.ofNat_one UInt64.one_mul
  AbstractByte.Init.injEq Option.isNone_some Option.isNone_none Option.isSome_some Option.isSome_none

end MiniRust
