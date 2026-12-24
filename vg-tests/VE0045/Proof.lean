import VE0045.Add
import Problems.VE0045.Problem
import Problems.VE0045.rust.Impl
import VGRustAdapterEntry.OwnedUse
import Mathlib.Tactic.ByContra

/-! VE-0045's `Impl.Correct` for `rust/add_two_numbers.rs` (plan A8, a test of the proof tools, as `vg-tests/CL0159/Proof.lean`,
which says how to check it): a recursive function on two `&[u8]` with slice patterns, which builds its result with `vec![]`,
`vec![1]` and `insert(0, _)`.

The proof is in modules, so that a check of one part does not repeat the others; `check.sh` beside this file checks them in order.

* `Defs`, `insert0_summary`: `Vec::<u8>::insert(v, 0, x)`, with spare capacity (`Library/VecInsert1.lean`) or into a full buffer
  (`Library/VecInsertGrow1.lean`).
* `Nil`, `ConsCons`, `ConsNil`, `NilCons`: the four cases of `add_aux`, each from the summary of the recursive call; `Add`,
  `addAux_summary`: all of them, by induction on the two slices. The length of the result stays below the bound of `insert`
  because every open call holds a local of 32 bytes, and the live allocations fit the address space (`Proof/Room.lean`).
* `Add`, `addTwo_summary`; and in this file the specification half, the entry function on the adapter's arguments, and `correct`. -/

namespace MiniRust.VGTest.VE0045
open MiniRust MiniRust.Entry MiniRust.Library
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## The specification -/

open Problems.VE0045 in
theorem listToNat_addAux : ∀ (l1 l2 : List Nat) (c : Nat), listToNat (addAux l1 l2 c) = listToNat l1 + listToNat l2 + c := by
  intro l1 l2 c
  fun_induction addAux l1 l2 c <;> simp_all [listToNat] <;> omega

theorem addAux_digits : ∀ (l1 l2 : List Nat) (c : Nat), c ≤ 1 → (∀ a ∈ l1, a < 10) → (∀ a ∈ l2, a < 10) → ∀ a ∈ addAux l1 l2 c, a < 10 := by
  intro l1 l2 c
  fun_induction addAux l1 l2 c with
  | case1 => intro _ _ _ a h; cases h
  | case2 c h => intro hc _ _ a h; obtain rfl := List.mem_singleton.mp h; omega
  | case3 a xs c ih =>
    intro hc h1 h2 b hb
    have := h1 a List.mem_cons_self
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih (by omega) (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2 b hb
  | case4 a xs c ih =>
    intro hc h1 h2 b hb
    have := h2 a List.mem_cons_self
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih (by omega) h1 (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) b hb
  | case5 a xs a' xs' c ih =>
    intro hc h1 h2 b hb
    have := h1 a List.mem_cons_self
    have := h2 a' List.mem_cons_self
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih (by omega) (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) b hb

/-- No leading zero but the digits' own: the last digit of the sum is not zero if every list is empty or ends in a digit that is not zero, and
something is added. -/
theorem addAux_last : ∀ (l1 l2 : List Nat) (c : Nat), c ≤ 1 → (∀ a ∈ l1, a < 10) → (∀ a ∈ l2, a < 10) →
    (l1 = [] ∨ l1.getLast? ≠ some 0) → (l2 = [] ∨ l2.getLast? ≠ some 0) → (addAux l1 l2 c).getLast? ≠ some 0 := by
  intro l1 l2 c
  fun_induction addAux l1 l2 c with
  | case1 => simp
  | case2 c h => intro _ _ _ _ _ h'; simp at h'; omega
  | case3 a xs c ih =>
    intro hc h1 h2 h3 h4
    have ha := h1 a List.mem_cons_self
    have h1' : ∀ b ∈ xs, b < 10 := fun b hb => h1 b (List.mem_cons_of_mem _ hb)
    rcases xs with _ | ⟨b, xs⟩
    · simp at h3
      by_cases hs : (a + c) / 10 = 0
      · simp [addAux, hs]; omega
      · simp [addAux, hs]
    · have := ih (by omega) h1' h2 (.inr (by simpa [List.getLast?_cons_cons] using h3)) h4
      rw [show addAux (b :: xs) [] ((a + c) / 10) = (b + (a + c) / 10) % 10 :: addAux xs [] ((b + (a + c) / 10) / 10) by rw [addAux]] at this ⊢
      rwa [List.getLast?_cons_cons]
  | case4 a xs c ih =>
    intro hc h1 h2 h3 h4
    have ha := h2 a List.mem_cons_self
    have h2' : ∀ b ∈ xs, b < 10 := fun b hb => h2 b (List.mem_cons_of_mem _ hb)
    rcases xs with _ | ⟨b, xs⟩
    · simp at h4
      by_cases hs : (a + c) / 10 = 0
      · simp [addAux, hs]; omega
      · simp [addAux, hs]
    · have := ih (by omega) h1 h2' h3 (.inr (by simpa [List.getLast?_cons_cons] using h4))
      rw [show addAux [] (b :: xs) ((a + c) / 10) = (b + (a + c) / 10) % 10 :: addAux [] xs ((b + (a + c) / 10) / 10) by rw [addAux]] at this ⊢
      rwa [List.getLast?_cons_cons]
  | case5 a xs a' xs' c ih =>
    intro hc h1 h2 h3 h4
    have ha := h1 a List.mem_cons_self
    have ha' := h2 a' List.mem_cons_self
    have h1' : ∀ b ∈ xs, b < 10 := fun b hb => h1 b (List.mem_cons_of_mem _ hb)
    have h2' : ∀ b ∈ xs', b < 10 := fun b hb => h2 b (List.mem_cons_of_mem _ hb)
    have h3' : xs = [] ∨ xs.getLast? ≠ some 0 := by
      rcases xs with _ | ⟨b, xs⟩
      · exact .inl rfl
      · exact .inr (by simpa [List.getLast?_cons_cons] using h3)
    have h4' : xs' = [] ∨ xs'.getLast? ≠ some 0 := by
      rcases xs' with _ | ⟨b, xs⟩
      · exact .inl rfl
      · exact .inr (by simpa [List.getLast?_cons_cons] using h4)
    have := ih (by omega) h1' h2' h3' h4'
    cases hR : addAux xs xs' ((a + a' + c) / 10) with
    | nil =>
      have e1 : xs = [] ∧ xs' = [] := by
        rcases xs with _ | ⟨b, xs⟩ <;> rcases xs' with _ | ⟨b', xs'⟩ <;> simp [addAux] at hR ⊢
      obtain ⟨rfl, rfl⟩ := e1
      simp at h3 h4
      have : (a + a' + c) / 10 = 0 := by
        by_contra hs
        simp [addAux, hs] at hR
      simp; omega
    | cons b R => rw [hR] at this; rwa [List.getLast?_cons_cons]

open Problems.VE0045 in
/-- The postcondition for the sum with carry `0`. -/
theorem post_addAux {l1 l2 : List Nat} (h : addTwoNumbers_precond l1 l2) : addTwoNumbers_postcond l1 l2 (addAux l1 l2 0) h := by
  obtain ⟨n1, n2, d1, d2, z1, z2⟩ := id h
  refine ⟨by rw [listToNat_addAux]; rfl, addAux_digits l1 l2 0 (by omega) d1 d2, ?_⟩
  have key : ∀ {l : List Nat}, 0 < l.length → l.getLast! ≠ 0 → l.getLast? ≠ some 0 := by
    intro l hl h0 h1
    rw [List.getLast!_eq_getLast?_getD, h1] at h0; exact h0 rfl
  have last : ∀ {l : List Nat}, l ≠ [] → l.getLast? ≠ some 0 → l.getLast! ≠ 0 := by
    intro l hl h0 h1
    rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast hl] at h1
    rw [List.getLast?_eq_some_getLast hl] at h0
    exact h0 (congrArg some h1)
  have ne : ∀ {l1 l2 : List Nat} {c : Nat}, 0 < l1.length → addAux l1 l2 c ≠ [] := by
    intro l1 l2 c hl
    rcases l1 with _ | ⟨a, xs⟩
    · cases hl
    · rcases l2 with _ | ⟨b, ys⟩ <;> simp [addAux]
  rcases z1 with z1 | rfl
  · rcases z2 with z2 | rfl
    · exact .inl (last (ne n1) (addAux_last l1 l2 0 (by omega) d1 d2 (.inr (key n1 z1)) (.inr (key n2 z2))))
    · -- `l2 = [0]`: the sum is `l1`
      left
      rcases l1 with _ | ⟨a, xs⟩
      · cases n1
      · have ha := d1 a List.mem_cons_self
        have e : addAux (a :: xs) [0] 0 = (a + 0) % 10 :: addAux xs [] ((a + 0) / 10) := by simp [addAux]
        have := addAux_last (a :: xs) [] 0 (by omega) d1 (by simp) (.inr (key n1 z1)) (.inl rfl)
        rw [show addAux (a :: xs) [] 0 = (a + 0) % 10 :: addAux xs [] ((a + 0) / 10) by rw [addAux]] at this
        rw [e]; exact last (by simp) this
  · rcases z2 with z2 | rfl
    · left
      rcases l2 with _ | ⟨a, xs⟩
      · cases n2
      · have ha := d2 a List.mem_cons_self
        have e : addAux [0] (a :: xs) 0 = (a + 0) % 10 :: addAux [] xs ((a + 0) / 10) := by simp [addAux]
        have := addAux_last [] (a :: xs) 0 (by omega) (by simp) d2 (.inl rfl) (.inr (key n2 z2))
        rw [show addAux [] (a :: xs) 0 = (a + 0) % 10 :: addAux [] xs ((a + 0) / 10) by rw [addAux]] at this
        rw [e]; exact last (by simp) this
    · exact .inr ⟨rfl, rfl, by simp [addAux]⟩
/-! ## The entry function -/

open VG.Rust Problems.VE0045.rust

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is AddTwo

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter Problems.VE0045.problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, Problems.VE0045.problem.sig⟩

abbrev V : String := "std::vec::Vec<u8>"
abbrev u8T : Ty := .Int ⟨.Unsigned, 1⟩
abbrev ptS : PointeeInfo := { layout := .Slice 1 1, inhabited := true, freeze := true, unpin := true, unsafe_cells := .Slice [] }
abbrev sliceT : Ty := .Ptr (.Ref .Immutable ptS)
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, sliceT), (⟨2⟩, sliceT)]
abbrev fe : Function := AddTwo.translation_add_two_numbers program.AddTwo_names

def natRep : Rep Nat := fun A n => Rep.int ⟨.Unsigned, 1⟩ A (n : Int)
theorem natRep_good : natRep.Good :=
  ⟨fun _ _ _ _ _ _ hr => hr, fun _ _ _ _ hr k hk => by obtain ⟨rfl, -⟩ := hr; cases hk⟩

def vt : VecTable types V := vec_table
abbrev vecR (xs : List Nat) : RepV := fun A => Rep.vec 1 1 natRep A xs
abbrev toV (xs : List Nat) : VG.Val := .seq (xs.map fun n : Nat => VG.Val.int (n : Int))

theorem toV_eq (l : List Nat) : toV l = .seq ((l.map Int.ofNat).map VG.Val.int) := by
  unfold toV; rw [List.map_map]; rfl
theorem toVal_eq (l : List Nat) : VG.toVal l = toV l := by
  first | rfl | (unfold toV; simp only [VG.toVal]) | (unfold VG.toVal; rfl)

theorem decs (xs : List Nat) : Decs types 1 none binding.ret types.ret vecTy (vecR xs) (toV xs) :=
  have h : Decs types 1 none (.vec (.int .u8)) V vecTy (vecR xs) (toV xs) :=
    decs_vec (n := 1) (ty := V) (l := .int .u8) (τ := .Int ⟨.Unsigned, 1⟩) (al := 1) (r := natRep) (xs := xs) (val := fun n : Nat => VG.Val.int (n : Int))
      vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide) fun x _ => decs_int .u8 (x : Int) (by decide +kernel)
  h

/-- The arguments, `&l1` and `&l2`. -/
abbrev es (l1 l2 : List Nat) : List SliceSpec := [.slice .u8 (l1.map Int.ofNat) false, .slice .u8 (l2.map Int.ofNat) false]

theorem facts : EntryFacts program impl.prog.types.entry fe vecTy lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem fits_digits {l : List Nat} (h : ∀ x ∈ l, x < 10) : ∀ i ∈ l.map Int.ofNat, IntTy.u8.Fits i := by
  intro i hi
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi
  have := h n hn
  simp only [IntTy.Fits, IntTy.range, Int.ofNat_eq_natCast]; omega

theorem setup (l1 l2 : List Nat) (h1 : ∀ x ∈ l1, x < 10) (h2 : ∀ x ∈ l2, x < 10) (hs : l1.length + l2.length ≤ 9223372036854775807) :
    ∃ info, EntrySetup impl (l1, l2) (es l1 l2) fe vecTy lts info := by
  refine ⟨_, ⟨facts, rfl, rfl, rfl, ?_, .cons (⟨_, _, rfl, rfl, rfl⟩) (.cons (⟨_, _, rfl, rfl, rfl⟩) .nil), ?_, ?_, rfl, rfl, ?_⟩⟩
  · have hm := toV_eq
    intro j q v e s hq hv he hs
    match j with
    | 0 =>
      obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, (toVal_eq l1).trans (hm l1), rfl, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩
    | 1 =>
      obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, (toVal_eq l2).trans (hm l2), rfl, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩
    | j + 2 => simp [impl, binding] at hq
  · simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fits_digits h1, fits_digits h2⟩
  · show (1 * (l1.map fun n : Nat => VG.Val.int (n : Int)).length + (1 * (l2.map fun n : Nat => VG.Val.int (n : Int)).length + 0) : Nat) ≤ 2 ^ 63 - 1
    rw [List.length_map, List.length_map]; omega
  · rfl

theorem encode_u8 {n : Nat} (h : n < 10) : u8T.encode (P := BasicProvenance) (.Int n) = .ok [dig n] := by
  have : ∀ n : Fin 10, u8T.encode (P := BasicProvenance) (.Int (n.val : Int)) = .ok [.Init (UInt8.ofNat n.val) none] := by decide +kernel
  have h1 := this ⟨n, h⟩
  rw [h1]; simp [dig, byteOf]

theorem flatten_digits : ∀ ys : List Nat, (ys.map fun y => [dig y]).flatten = ys.map dig
  | [] => rfl
  | y :: ys => by rw [List.map_cons, List.flatten_cons, flatten_digits ys]; rfl

/-- The bytes of an array of digits. -/
theorem encode_digits (ys : List Nat) (h : ∀ y ∈ ys, y < 10) :
    (Ty.Array u8T (ys.map Int.ofNat).length).encode (P := BasicProvenance) (.Tuple ((ys.map Int.ofNat).map .Int)) = .ok (ys.map dig) := by
  rw [encode_intArray_eq]
  have e : ((ys.map Int.ofNat).map (Value.Int (Provenance := BasicProvenance))).mapM (fun value => do
      let bytes ← (u8T).encode value
      if (bytes.length != 1) = true then do
          specPanic "encode of Type::Array: wrong element size"
          pure bytes
        else pure bytes) = (.ok (ys.map fun y => [dig y]) : Result (List (List (AbstractByte BasicProvenance)))) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hy : (u8T).encode (P := BasicProvenance) (.Int (Int.ofNat y)) = .ok [dig y] := encode_u8 (h y List.mem_cons_self)
      rw [List.map_cons, List.map_cons, List.mapM_cons, ih fun z hz => h z (List.mem_cons_of_mem _ hz), hy]
      rfl
  simp only at e ⊢
  rw [e]
  exact congrArg Except.ok (flatten_digits ys)

/-- What the call leaves: the returned `Vec` holds `ys`. -/
def Post (ys : List Nat) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  ∃ (A : List Allocation) (ids : List Nat) (bs : Bytes), (After.mk ps cells n junk).In A ∧ vecTy.encode v = .ok bs ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ vecR ys A ids bs ∧ ∀ (j : Nat) (al : Allocation), junk[j]? = some al → al.live = false ∨ n + j ∈ ids

/-- `Impl.Total` from the entry function's summary. -/
theorem total {l1 l2 ys : List Nat} (h1 : ∀ x ∈ l1, x < 10) (h2 : ∀ x ∈ l2, x < 10) (hs : l1.length + l2.length ≤ 9223372036854775807)
    (ok : VG.Val → List VG.Val → Prop) (hsum : EntrySummaryH program fe vecTy lts (sliceImage (es l1 l2)) (Post ys))
    (hok : ok (toV ys) [toV l1, toV l2]) : impl.Total (l1, l2) ok := by
  obtain ⟨_, hS⟩ := setup l1 l2 h1 h2 hs
  refine total_of_summary_owned impl (l1, l2) ok hS.shared sizeAlign_vecTy (n := 1) (by simp only [depthC]; omega) (hsum.mono ?_)
  rintro ps v cells nj junk ⟨A, ids, bs, hA, he, hnd, hids, hrep, hj⟩
  have hty : (toV ys).hasTy .unit Problems.VE0045.problem.sig.ret = true := by
    have h := VG.Abstract.toVal_hasTy (α := List Nat) ys
    rw [toVal_eq] at h
    exact h
  refine ⟨toV ys, vecR ys, fun _ => .unit, ids, decs ys, hnd,
    result_of_rep hA he hids (.of_good (Rep.vec_good natRep_good) ys) hrep, hty, ⟨fun _ => [], ?_, fun j a ha => ?_⟩, ?_⟩
  · exact trivial
  · rcases hj j a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [toV_eq l1, toV_eq l2] at hok
    exact hok
/-- The address of a global. -/
theorem glob_ok {gp : Map GlobalName (ThinPointer BasicProvenance)} {A : List Allocation} (h : GlobalsAt program gp A) {g : GlobalName}
    (hg : g ∈ program.globals.map (·.1)) : GlobOk gp g := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  obtain ⟨a, k, h1, -, hf⟩ := h x hx
  obtain ⟨-, h2, h3⟩ := AddrFit.bounds hf
  exact ⟨a, k, h1, h2, by omega⟩

theorem encode_hdr {A : List Allocation} {cap : Nat} {p : Option (Nat × Int)} {d : Bytes} {n : Nat} (h : VecBuf 1 1 A cap p d) (hn : n ≤ cap) :
    ∃ v, vecTy.encode v = .ok (vecHdr cap (vecPtr 1 p) n) := by
  have hc := h.le
  rcases p with _ | ⟨k, a⟩
  · exact ⟨_, encode_vecVal (p := ⟨1, none⟩) (encode_ptr_none (by decide) (by decide)) rfl (by omega) (by omega) (by omega) (by omega)⟩
  · obtain ⟨-, -, -, ⟨-, h1, h2⟩, h3⟩ := h
    exact ⟨_, encode_vecVal (p := ⟨a, some (⟨k⟩, ())⟩) (encode_ptr_bytes (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)⟩

theorem seq_digits (A : List Allocation) : ∀ (ys : List Nat), (∀ y ∈ ys, y < 10) → Rep.seq 1 natRep A ys [] (ys.map dig)
  | [], _ => ⟨rfl, rfl⟩
  | y :: ys, h => by
    refine ⟨by simp, [], [], rfl, ⟨rfl, ?_⟩, seq_digits A ys fun z hz => h z (List.mem_cons_of_mem _ hz)⟩
    have := encode_u8 (h y List.mem_cons_self)
    simpa only [Ty.encode, List.map_cons, List.take_succ_cons, List.take_zero] using this

/-- The slice in a cell of its own. -/
theorem sliceOf_cell {A : List Allocation} {l : List Nat} {k : Nat} {a : Int} (h : A[k]? = some ⟨(l.map dig).toArray, a, 1, .Heap, true, ()⟩)
    (ha : LocalAddr a 1 l.length) (hs : l.length ≤ 9223372036854775807) : SliceOf A l (k, a) :=
  ⟨ha.2.1, ha.2.2, hs, fun _ => ⟨a, 1, .Heap, [], [], by simpa using h, by simp, by simpa using ha⟩⟩

/-- **The entry function on the arguments' image**: the returned `Vec` holds the digits of the sum. -/
theorem entry (l1 l2 : List Nat) (h1 : ∀ x ∈ l1, x < 10) (h2 : ∀ x ∈ l2, x < 10) (hs : l1.length + l2.length ≤ 9223372036854775807) :
    EntrySummaryH program fe vecTy lts (sliceImage (es l1 l2)) (Post (addAux l1 l2 0)) := by
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xsl nb ub A hfn hgl hcells hA hAl hret h0 hxsl
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xsl = [x1, x2] ∧ Init.AddrFit 16 8 x1 ∧ Init.AddrFit 16 8 x2 := by
    rcases hxsl with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  obtain ⟨a1, a2, rfl, fa1, fa2⟩ : ∃ a1 a2, addrs = [a1, a2] ∧
      Init.AddrFit (cellSize (.Array u8T (l1.map Int.ofNat).length)) (cellAlign (.Array u8T (l1.map Int.ofNat).length)) a1 ∧
      Init.AddrFit (cellSize (.Array u8T (l2.map Int.ofNat).length)) (cellAlign (.Array u8T (l2.map Int.ofNat).length)) a2 := by
    rcases hcells with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  rw [cellSize_intArray, cellAlign_intArray, List.length_map] at fa1 fa2
  have fa1 : LocalAddr a1 1 l1.length := by have := AddrFit.bounds fa1; rwa [show IntType.size ⟨.Unsigned, 1⟩ = 1 from rfl, Nat.one_mul] at this
  have fa2 : LocalAddr a2 1 l2.length := by have := AddrFit.bounds fa2; rwa [show IntType.size ⟨.Unsigned, 1⟩ = 1 from rfl, Nat.one_mul] at this
  have hv : (sliceImage (es l1 l2)).contents (cellPtrs pre.length [a1, a2]) = [.Tuple ((l1.map Int.ofNat).map .Int), .Tuple ((l2.map Int.ofNat).map .Int)] := by
    simp only [sliceImage, specCells, List.map_cons, List.map_nil, PV.toValue, toValueL_int]
  have hA' : A = pre ++ [⟨(l1.map dig).toArray, a1, 1, .Heap, true, ()⟩, ⟨(l2.map dig).toArray, a2, 1, .Heap, true, ()⟩] := by
    rw [hA]
    simp only [imageCells, hv]
    show pre ++ [filledAlloc ⟨.Array u8T (l1.map Int.ofNat).length, .Heap, pre.length, a1, _, encBytes (.Array u8T (l1.map Int.ofNat).length) (.Tuple ((l1.map Int.ofNat).map .Int))⟩,
      filledAlloc ⟨.Array u8T (l2.map Int.ofNat).length, .Heap, pre.length + 1, a2, _, encBytes (.Array u8T (l2.map Int.ofNat).length) (.Tuple ((l2.map Int.ofNat).map .Int))⟩] = _
    simp only [filledAlloc, encBytes, encode_digits l1 h1, encode_digits l2 h2, cellAlign_intArray]
    rfl
  have hB := program.AddTwo_body
  have hAL : A.length = pre.length + 2 := by rw [hA']; simp
  have g1 : A[pre.length]? = some ⟨(l1.map dig).toArray, a1, 1, .Heap, true, ()⟩ := by rw [hA']; simp
  have g2 : A[pre.length + 1]? = some ⟨(l2.map dig).toArray, a2, 1, .Heap, true, ()⟩ := by rw [hA']; simp
  have hsum := addTwo_summary o program gp fp vp program.AddTwo_names hB (AddTwo.ptrs_of_fns hB hfn) l1 l2 (glob_ok hgl (by decide +kernel)) (glob_ok hgl (by decide +kernel)) (glob_ok hgl (by decide +kernel))
    (A ++ [⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 x2 acc cf callers nb ub ch out pre.length a1 (pre.length + 1) a2
    (by simp) (by simp [RetSlot, Array.replicate]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1) (AddrFit.bounds f2) h1 h2
    ((sliceOf_cell g1 fa1 (by omega)).append _) ((sliceOf_cell g2 fa2 (by omega)).append _) (fun _ => by omega) (fun _ => by omega)
  have hm : argLocals lts [x1, x2] ((sliceImage (es l1 l2)).args (cellPtrs pre.length [a1, a2])) =
      [⟨(ptrBytes pre.length a1 ++ (u64Bytes l1.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
       ⟨(ptrBytes (pre.length + 1) a2 ++ (u64Bytes l2.length).toList).toArray, x2, 8, .Stack, true, ()⟩] := by
    obtain ⟨-, q1, q2⟩ := fa1
    obtain ⟨-, q3, q4⟩ := fa2
    have e1 : (sliceImage (es l1 l2)).args (cellPtrs pre.length [a1, a2]) = [.Ptr ⟨⟨a1, some (⟨pre.length⟩, ())⟩, some (.ElementCount (l1.map Int.ofNat).length)⟩,
      .Ptr ⟨⟨a2, some (⟨pre.length + 1⟩, ())⟩, some (.ElementCount (l2.map Int.ofNat).length)⟩] := rfl
    have e2 := encode_slicePtr (mu := .Immutable) (pt := ptS) (es := 1) (al := 1) rfl (k := pre.length) (a := a1) (m := l1.length) (by omega) (by omega) (by omega)
    have e3 := encode_slicePtr (mu := .Immutable) (pt := ptS) (es := 1) (al := 1) rfl (k := pre.length + 1) (a := a2) (m := l2.length) (by omega) (by omega) (by omega)
    rw [e1, List.length_map, List.length_map]
    simp only [argLocals, encBytes, e2, e3]
    rfl
  rw [hm]
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨-, p, cap, d, junk, acc', c', hcap, hd, hbuf, rfl⟩
  have hset : ∀ X : Allocation, (A ++ [(⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).set A.length X = A ++ [X] := fun X => by simp
  rw [hset]
  have hAl' : (A ++ [(⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).length = A.length + 1 := by simp
  rw [hAl'] at hbuf
  have hpk := hbuf.ge
  obtain ⟨v, hv'⟩ := encode_hdr (BufIn.vecBuf (A := A ++ [(⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]) (by rw [hAl']; exact hbuf)) hcap
  have cellP : ∀ i (h1 : pre.length ≤ i) (h2 : i < A.length), (cellPtrs pre.length [a1, a2])[i - pre.length]? = some ⟨[a1, a2][i - pre.length]'(by simp; omega), some (⟨i⟩, ())⟩ := by
    intro i h1 h2
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by simp; omega)), show pre.length + (i - pre.length) = i by omega]
  have hIn : ∀ X : Allocation, (After.mk (cellPtrs pre.length [a1, a2]) (A.drop pre.length) (A.length + 1) junk).In (A ++ [X] ++ junk) := by
    intro X
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length [a1, a2] k _ (List.getElem?_eq_getElem (by simp; omega)), ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  refine ⟨v, _, A, junk, acc', out, c', rfl, fun i hi => rfl,
    ⟨_, (p.map (·.1)).toList, _, hIn ⟨(vecHdr cap (vecPtr 1 p) (addAux l1 l2 0).length).toArray, raddr, 8, .Stack, true, ()⟩, hv', ?_, ?_, ?_, hbuf.dead⟩, hv', ?_⟩
  · rcases p with _ | ⟨kb, ab⟩ <;> simp
  · intro i hi
    rcases p with _ | ⟨kb, ab⟩
    · cases hi
    · obtain hi : i = kb := by simpa using hi
      have h3 := hpk kb ab rfl
      rw [hi]
      exact .inr ⟨kb - (A.length + 1), by simp only; omega⟩
  · exact Rep.vec_iff.mpr ⟨cap, p, d, [], hcap, BufIn.vecBuf (by rw [List.length_append, List.length_singleton]; exact hbuf), rfl, by simp, by
      rw [Nat.one_mul, hd]; exact seq_digits _ _ (addAux_digits l1 l2 0 (by omega) h1 h2)⟩
  · rw [List.append_assoc]; rfl

/-- **VE-0045**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨l1, l2⟩ hpre hadm
  obtain ⟨-, -, d1, d2, -⟩ := id hpre
  have hs : l1.length + l2.length ≤ 9223372036854775807 := by
    have h := hadm.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
    have h' : (1 * (l1.map fun n : Nat => VG.Val.int (n : Int)).length + (1 * (l2.map fun n : Nat => VG.Val.int (n : Int)).length + 0) : Nat) ≤ 2 ^ 63 - 1 := h
    rw [List.length_map, List.length_map] at h'; omega
  refine total d1 d2 hs _ (entry l1 l2 d1 d2 hs)
    ⟨addAux l1 l2 0, (l1, l2), VG.Abstract.ofVal_toVal _, Problems.VE0045.problem.args.ofVals_toVals (l1, l2), ?_, post_addAux hpre⟩
  intro j q hj' hm hobs _
  match j with
  | 0 => cases hj'; cases hm; rfl
  | 1 => cases hj'; cases hm; rfl
  | j + 2 => simp [Problems.VE0045.problem] at hj'

end MiniRust.VGTest.VE0045
#print axioms MiniRust.VGTest.VE0045.correct
