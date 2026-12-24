import Problems.SV0004.Problem
import Problems.SV0004.rust.Impl
import MiniRustLean.Frontend.Elab
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Library.BundlesRc
import MiniRustLean.Library.BundlesRcDrop
import MiniRustLean.Library.BundlesRcWeak
import MiniRustLean.Library.DropRc
import MiniRustLean.Proof.EntryCall
import VGRustAdapterEntry.RcCursor
import SV0004.Empty
import SV0004.Head4
import SV0004.Mid13

/-! SV-0004's `Impl.Correct` for `rust/insert_before.rs` (plan A8, a test of the proof tools, as `vg-tests/CL0159/Proof.lean`, where the statement is explained): a value is inserted before the cursor of a doubly linked list of `Rc<RefCell<Node>>` with `Weak` back links.

* The bytes of a node and what the drops of its links do; the library's functions that `insert_before` calls (`Lib`).
* `ins_empty`, `ins_head`, `ins_mid`: `insert_before` on an empty list, before the first node and in the middle, for any program and caller: what
  each writes to the nodes it touches, and the new node.
* `Dll`, a list of nodes in memory, and the list with a node more (`Dll.insert`); `insert_list`: the three cases over a whole list. `ptr_eq` compares
  addresses: that the nodes lie apart is a hypothesis.
* The entry function on the adapter's arguments, the specification half, the translation's functions matched with the library's bundles, and
  `correct`.

The proof is a chain of modules, so that no part needs more than 8 GB, but for this file (20 GB: the program as a term): `Base`, `Stage`, `Empty`,
`Head1` to `Head4`, `Mid1` to `Mid13`; this file. They are named `SV0004.<file>`: from the Rust adapter's folder of a VerificationGym checkout, with
`vg-tests` in `LEAN_SRC_PATH` and a folder `out` in `LEAN_PATH`, check them in this order with `lean -o out/SV0004/<file>.olean`. -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## `insert_before` on a whole list -/

/-- What the proof of `insert_before` needs of the program: the library's functions it calls and the glue of its nodes. -/
structure Env (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Ins.Names) : Prop where
  lib : ∃ nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT, Lib prog fp ns nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT ∧
    ∃ (ag : Int) (kg : Nat), List.lookup nN.BoxNewRcInner.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < 18446744073709551616
  glue : RcGlue o prog gp fp vp links 48 ns.ptr_drop_in_place_26 ns.ptr_drop_in_place ns.ptr_drop_in_place_18
  body : Ins.Body prog ns
  ptrs : Ins.Ptrs fp ns
  f8 : ∃ ls bl st, FnIn prog ns.ptr_drop_in_place (glueFn ls bl st)
  q8 : ∃ p, FnAt fp ns.ptr_drop_in_place p
  f26 : ∃ ls bl st, FnIn prog ns.ptr_drop_in_place_26 (glueFn ls bl st)
  q26 : ∃ p, FnAt fp ns.ptr_drop_in_place_26 p
  f18 : ∃ ls bl st, FnIn prog ns.ptr_drop_in_place_18 (glueFn ls bl st)
  q18 : ∃ p, FnAt fp ns.ptr_drop_in_place_18 p

/-- The strong handles held by a list and a cursor at its node `p`. -/
abbrev held (nds : List (Nat × Int)) (p : Nat) : List Nat := nds.head?.toList.map (·.1) ++ nds.getLast?.toList.map (·.1) ++ nodesAt nds [p]

theorem count_opt (o : Option (Nat × Int)) (k : Nat) : (o.toList.map (·.1)).count k ≤ 1 := by
  cases o with
  | none => simp
  | some x => exact List.count_le_length

theorem nodesAt_one {nds : List (Nat × Int)} {p : Nat} : nodesAt nds [p] = nds[p]?.toList.map (·.1) := by
  cases h : nds[p]? <;> simp [nodesAt, h]

/-- **`insert_before(self, v)`, the cursor `self` at the node `p` of the list `xs`** (nodes `nds`): the memory `B` with the new node `(kh, ah)` that the call
leaves holds the list with `v` before position `p`, the cursor at `v`. `hA`: the nodes have different addresses. -/
theorem insert_list {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Ins.Names}
    (E : Env o prog gp fp vp ns) {A : List Allocation} {nds : List (Nat × Int)} {xs : List Int} {p kx kl : Nat} {ax al v : Int} (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808)
    (hD : Dll A nds xs (held nds p)) (hp : if xs = [] then p = 0 else p < xs.length)
    (hX : A[kx]? = some (cursor kl al nds[p]? ax)) (bx : LocalAddr ax 8 16) (hL : A[kl]? = some (list nds.head? nds.getLast? al)) (bL : LocalAddr al 8 16) (hxl : kx ≠ kl)
    (hA : ∀ n ∈ nds, ∀ m ∈ nds, n.2 = m.2 → n.1 = m.1) :
    ∃ (post : Nat → Int → List Allocation) (s w : Nat) (nx pv : Option (Nat × Int)), InsTo o prog gp fp vp ns kx ax v A post s w nx pv ∧
      ∀ (kh : Nat) (ah : Int) (B : List Allocation), A.length ≤ kh → BoxAddr ah 48 → B[kh]? = some (node s w 0 v nx pv ah) → (∀ i, i < A.length → B[i]? = (post kh ah)[i]?) →
        ∃ nds', nds' = nds.take p ++ (kh, ah) :: nds.drop p ∧ B[kx]? = some (cursor kl al nds'[p]? ax) ∧ B[kl]? = some (list nds'.head? nds'.getLast? al) ∧
          Dll B nds' (xs.take p ++ v :: xs.drop p) (held nds' p) ∧
          ∀ i, i < A.length → i ≠ kx → i ≠ kl → i ∉ nds.map (·.1) → B[i]? = A[i]? := by
  obtain ⟨⟨nI, nC, nN, nK, nO, nU, nA, nV, nE, nW, nD, nM, nX, nY, nB, nF, nR, nZ, nH, nG, nT, lib, hg⟩, G, hb, hp', ⟨ls, bl, st, f8⟩, q8, ⟨_, _, _, f26⟩, q26, ⟨_, _, _, f18⟩, q18⟩ := E
  have hlx := List.lt_length_of_getElem?_some hX
  have hll := List.lt_length_of_getElem?_some hL
  have hlen := hD.len
  have hkx : ∀ (i : Nat) (n : Nat × Int), nds[i]? = some n → n.1 ≠ kx ∧ n.1 ≠ kl ∧ n.1 < A.length := fun i n hn => by
    have h1 := (hD.at_ i n hn).1
    refine ⟨fun h => ?_, fun h => ?_, List.lt_length_of_getElem?_some h1⟩
    · rw [h, hX] at h1; simp at h1
    · rw [h, hL] at h1; simp at h1
  by_cases h0 : xs = []
  · subst h0
    simp only [ite_true] at hp
    subst hp
    obtain rfl : nds = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    refine ⟨_, _, _, _, _, ins_empty lib hb hp' G hg f8 q8 hv hX bx hL bL hxl, fun kh ah B hk bh hN hB => ⟨[(kh, ah)], rfl, ?_, ?_, ⟨rfl, by simp, fun i n hn => ?_⟩, fun i hi h1 h2 _ => ?_⟩⟩
    · rw [hB _ hlx]; exact List.getElem?_set_self (by simpa using hlx)
    · rw [hB _ hll, List.getElem?_set_ne hxl]; exact List.getElem?_set_self hll
    · cases i with
      | zero => obtain rfl : (kh, ah) = n := by simpa using hn
                exact ⟨by rw [hN]; simp [nodesAt], bh⟩
      | succ i => simp at hn
    · rw [hB _ hi, List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h2)]
  · simp only [h0, ite_false] at hp
    obtain ⟨⟨kc, ac⟩, hc⟩ : ∃ y, nds[p]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨⟨kz, az⟩, hz⟩ : ∃ y, nds[0]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hh : nds.head? = some (kz, az) := by rw [List.head?_eq_getElem?]; exact hz
    obtain ⟨gc, bc⟩ := hD.at_ p _ hc
    obtain ⟨c1, c2, c3⟩ := hkx p _ hc
    simp only at gc bc c1 c2 c3
    rw [hc] at hX
    rw [hh] at hL
    have hcnt : ∀ k, (held nds p).count k = [kz].count k + ((nds.getLast?.toList.map (·.1)).count k + [kc].count k) := fun k => by
      simp only [held, hh, nodesAt_one, hc, Option.toList_some, List.map_cons, List.map_nil, List.count_append, Nat.add_assoc]
    rw [hcnt] at gc
    have hlast := count_opt nds.getLast?
    cases p with
    | zero =>
      obtain ⟨rfl, rfl⟩ : kc = kz ∧ ac = az := by rw [hz] at hc; simpa [eq_comm] using hc
      simp only [ite_true, List.count_singleton_self, Nat.zero_add] at gc
      have key := ins_head (o := o) (gp := gp) (vp := vp) (t := 1 + (nds.getLast?.toList.map (·.1)).count kc) (v := v) lib hb hp' G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl
        gc bc (by omega) (by have := hlast kc; omega) (by split <;> omega) (by split <;> omega)
      refine ⟨_, _, _, _, _, key, fun kh ah B hk bh hN hB => ⟨(kh, ah) :: nds, rfl, ?_, ?_, ?_, fun i hi h1 h2 h3 => ?_⟩⟩
      · rw [hB _ hlx]; exact List.getElem?_set_self (by simpa using hlx)
      · rw [hB _ hll, List.getElem?_set_ne hxl]
        have : ((kh, ah) :: nds).getLast? = nds.getLast? := by
          cases nds with
          | nil => simp at hz
          | cons y ys => rw [List.getLast?_cons_cons]
        rw [this]; exact List.getElem?_set_self (by simpa using hll)
      · have hl' : ((kh, ah) :: nds).getLast? = nds.getLast? := by
          cases nds with
          | nil => simp at hz
          | cons y ys => rw [List.getLast?_cons_cons]
        have hnk : kh ∉ nds.map (·.1) := fun h => by
          obtain ⟨n, hn, e⟩ := List.mem_map.mp h
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
          have := (hkx i n hi).2.2; omega
        have hlk : (nds.getLast?.toList.map (·.1)).count kh = 0 := List.count_eq_zero.mpr fun h => hnk (by
          obtain ⟨n, hn, e⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨n, List.mem_of_getLast? (by simpa using hn), e⟩)
        have hc' : ∀ k, (held ((kh, ah) :: nds) 0).count k = [kh].count k + ((nds.getLast?.toList.map (·.1)).count k + [kh].count k) := fun k => by
          simp only [held, List.head?_cons, hl', nodesAt_one, List.getElem?_cons_zero, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.count_cons, List.count_append, List.count_nil, Nat.add_assoc]; omega
        have hne : ∀ (i : Nat) (n : Nat × Int), nds[i]? = some n → n.1 ≠ kh := fun i n hn => by have := (hkx i n hn).2.2; omega
        have h4 : ∀ {a b : Nat}, a ≠ b → [b].count a = 0 := fun h => List.count_eq_zero.mpr (by simpa using h)
        refine hD.insert (p := 0) (n := (kh, ah)) hc hnk bh ?_ ?_ (fun q m h => by omega) (fun j m hj h1 h2 => ⟨?_, ?_⟩)
        · rw [hN, hc']; simp [hlk]
        · rw [hB _ c3, List.getElem?_set_ne (Ne.symm c1), List.getElem?_set_ne (Ne.symm c2), List.getElem?_set_self c3, hc', h4 (hne 0 _ hc)]
          simp
        · have hjc : m.1 ≠ kc := fun e => h1 (hD.inj hj hc e)
          obtain ⟨m1, m2, m3⟩ := hkx j m hj
          rw [hB _ m3, List.getElem?_set_ne (Ne.symm m1), List.getElem?_set_ne (Ne.symm m2), List.getElem?_set_ne (Ne.symm hjc)]
        · have hjc : m.1 ≠ kc := fun e => h1 (hD.inj hj hc e)
          rw [hc', hcnt, h4 (hne j m hj), h4 hjc]
      · have h4 : i ≠ kc := fun h => h3 (h ▸ List.mem_map.mpr ⟨_, List.mem_of_getElem? hc, rfl⟩)
        rw [hB _ hi, List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h4)]
    | succ p =>
      obtain ⟨⟨kp, ap⟩, hq⟩ : ∃ y, nds[p]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨gp', bp⟩ := hD.at_ p _ hq
      obtain ⟨p1, p2, p3⟩ := hkx p _ hq
      obtain ⟨-, bz⟩ := hD.at_ 0 _ hz
      simp only at gp' bp p1 p2 p3 bz
      have hcp : kc ≠ kp := fun e => by have := hD.inj hc hq e; omega
      have hcz : kc ≠ kz := fun e => by have := hD.inj hc hz e; omega
      have h4 : ∀ {a b : Nat}, a ≠ b → [b].count a = 0 := fun h => List.count_eq_zero.mpr (by simpa using h)
      have h5 : ∀ a b : Nat, [b].count a ≤ 1 := fun a b => List.count_le_length
      rw [hc, hcnt, h4 (Ne.symm hcp)] at gp'
      rw [h4 hcz] at gc
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hq, List.count_singleton_self, Nat.zero_add, Nat.add_zero] at gc gp'
      rw [ite_eq_left (by omega : p + 1 < nds.length)] at gp'
      have haz : ac ≠ az := fun e => hcz (hA _ (List.mem_of_getElem? hc) _ (List.mem_of_getElem? hz) e)
      have hs1 : 1 ≤ (if p = 0 then 0 else 1) + ([kz].count kp + (nds.getLast?.toList.map (·.1)).count kp) := by
        by_cases h : p = 0
        · subst h; rw [hz] at hq; obtain ⟨rfl, -⟩ : kz = kp ∧ az = ap := by simpa using hq
          rw [List.count_singleton_self]; omega
        · rw [ite_eq_right h]; omega
      have key := ins_mid (o := o) (gp := gp) (vp := vp) (t := 1 + (nds.getLast?.toList.map (·.1)).count kc) (v := v) lib hb hp' G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl
        gc bc (by omega) (by have := hlast kc; omega) (by split <;> omega) (by split <;> omega)
        gp' bp hs1 (by have := hlast kp; have := h5 kp kz; split <;> omega) (by omega) (by omega) hcp bz haz
      have hlt : p + 1 < nds.length := by omega
      have hh' : ∀ y : Nat × Int, (nds.take (p + 1) ++ y :: nds.drop (p + 1)).head? = some (kz, az) := fun y => by
        rw [List.head?_eq_getElem?, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]; exact hz
      have hl' : ∀ y : Nat × Int, (nds.take (p + 1) ++ y :: nds.drop (p + 1)).getLast? = nds.getLast? := fun y => by
        obtain ⟨u, us, hu⟩ : ∃ u us, nds.drop (p + 1) = u :: us := by
          cases h : nds.drop (p + 1) with
          | nil => have := congrArg List.length h; simp at this; omega
          | cons u us => exact ⟨u, us, rfl⟩
        rw [List.getLast?_append, hu, List.getLast?_cons_cons, ← hu]
        conv => rhs; rw [← List.take_append_drop (p + 1) nds, List.getLast?_append]
      have hm' : ∀ y : Nat × Int, (nds.take (p + 1) ++ y :: nds.drop (p + 1))[p + 1]? = some y := fun y => by
        rw [List.getElem?_append_right (by simp)]
        simp [Nat.min_eq_left (Nat.le_of_lt hlt)]
      refine ⟨_, _, _, _, _, key, fun kh ah B hk bh hN hB => ⟨_, rfl, ?_, ?_, ?_, fun i hi h1 h2 h3 => ?_⟩⟩
      · rw [hB _ hlx, hm']; exact List.getElem?_set_self (by simpa using hlx)
      · rw [hB _ hll, List.getElem?_set_ne hxl, List.getElem?_set_ne c2, List.getElem?_set_ne p2, hh', hl']; exact hL
      · have hnk : kh ∉ nds.map (·.1) := fun h => by
          obtain ⟨n, hn, e⟩ := List.mem_map.mp h
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
          have := (hkx i n hi).2.2; omega
        have hlk : (nds.getLast?.toList.map (·.1)).count kh = 0 := List.count_eq_zero.mpr fun h => hnk (by
          obtain ⟨n, hn, e⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨n, List.mem_of_getLast? (by simpa using hn), e⟩)
        have hc' : ∀ k, (held (nds.take (p + 1) ++ (kh, ah) :: nds.drop (p + 1)) (p + 1)).count k = [kz].count k + ((nds.getLast?.toList.map (·.1)).count k + [kh].count k) := fun k => by
          simp only [held, hh', hl', nodesAt_one, hm', List.count_append, Nat.add_assoc]; rfl
        have hne : ∀ (i : Nat) (n : Nat × Int), nds[i]? = some n → n.1 ≠ kh := fun i n hn => by have := (hkx i n hn).2.2; omega
        refine hD.insert (p := p + 1) (n := (kh, ah)) hc hnk bh ?_ ?_ (fun q m h hm => ?_) (fun j m hj h1 h2 => ⟨?_, ?_⟩)
        · rw [hN, hc']; simp [hlk, h4 (Ne.symm (hne 0 _ hz)), hq]
        · rw [hB _ c3, List.getElem?_set_ne (Ne.symm c1), List.getElem?_set_self (by simpa using c3), hc', h4 hcz, h4 (hne _ _ hc)]
          simp
        · obtain rfl : q = p := by omega
          rw [hq] at hm
          obtain rfl := Option.some.inj hm
          rw [hB _ p3, List.getElem?_set_ne (Ne.symm p1), List.getElem?_set_ne hcp, List.getElem?_set_self p3, hc', h4 (hne _ _ hq)]
          rfl
        · have hjc : m.1 ≠ kc := fun e => h1 (hD.inj hj hc e)
          have hjp : m.1 ≠ kp := fun e => h2 (by rw [hD.inj hj hq e])
          obtain ⟨m1, m2, m3⟩ := hkx j m hj
          rw [hB _ m3, List.getElem?_set_ne (Ne.symm m1), List.getElem?_set_ne (Ne.symm hjc), List.getElem?_set_ne (Ne.symm hjp)]
        · have hjc : m.1 ≠ kc := fun e => h1 (hD.inj hj hc e)
          rw [hc', hcnt, h4 (hne j m hj), h4 hjc]
      · have h4 : i ≠ kc := fun h => h3 (h ▸ List.mem_map.mpr ⟨_, List.mem_of_getElem? hc, rfl⟩)
        have h5 : i ≠ kp := fun h => h3 (h ▸ List.mem_map.mpr ⟨_, List.mem_of_getElem? hq, rfl⟩)
        rw [hB _ hi, List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h4), List.getElem?_set_ne (Ne.symm h5)]
end MiniRust.VGTest.SV0004

namespace MiniRust.VGTest.SV0004.Enc
open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
open Problems.SV0004 Problems.SV0004.rust
set_option maxRecDepth 100000
minirust_types tt from "types.json"

abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev C : String := "translation::Cursor<'_, i64>"
abbrev D : String := "translation::List<i64>"
abbrev N : String := "translation::Node<i64>"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node<i64>>>>"

/-- `Node { data: i64, next, prev }`, as rustc lays it out. -/
abbrev K : NodeCfg := ⟨24, 0, i64, [], [(8, false), (16, true)], rcLty⟩
theorem hK : RcNodeTy K 8 (some 16) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H N K "data" "next" (some "prev") := rc_dchain_ty

/-- `List { head, tail }`. -/
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "head" (some "tail") none fs := hdr_ty
abbrev dTy : MTy := holdTy 16 fs (hdrCont none 0)

/-- `Cursor { list, current }`. -/
def cursorT : CursorTy tt C "list" "current" D H dTy := cursor_ty
/-- The type of `list`, `&mut List`. -/
abbrev lp : MiniRust.PtrType := .Ref .Mutable ⟨.Sized 16 8, true, .Sized [], true, true⟩
theorem hlp : SafePtr lp 16 8 := MiniRust.Entry.safePtr_ref rfl rfl
abbrev cTy : MTy := cursorTy 16 0 8 lp

abbrev cursR : Rep (List Int × Nat) := Rep.rcCursor (MiniRust.RcHeaderL (K.rc 8 (some 16)) intR 16 0 (some 8) none) 16 0 8 16 8
abbrev cursV (xs : List Int) (p : Nat) : VG.Val := .tuple [.seq (xs.map .int), .int p]
abbrev es (xs : List Int) : List EE := EE.of .int intR intPl xs
abbrev cursPl (xs : List Int) (p : Nat) : Pl := chainPlX K false (payIts K (es xs)) 1
  (fun N L => .tuple [.ptr L 0, (Cont.link (curPos (es xs).length p)).pv N])
  fun N _ => [(dTy, .Stack, .tuple (fs.map fun x => (hdrCont none (es xs).length x.2).pv N))]
abbrev cursCh (xs : List Int) (N : Nat) : List (List Nat) := [List.range' N (es xs).length]
abbrev Ly : Layout := .cursor "Cursor<i64>" "list" "current" Problems.SV0004.rust.list

/-- A cursor's invariant. -/
abbrev PosOk (xs : List Int) (p : Nat) : Prop := if xs = [] then p = 0 else p < xs.length

theorem encs (xs : List Int) (p : Nat) (hp : PosOk xs p) (h : ∀ i ∈ xs, IntTy.i64.Fits i) :
    EncsC tt 0 none Ly C cTy (fun A => cursR A (xs, p)) (cursV xs p) (cursPl xs p) (cursCh xs) :=
  encsC_cursor_of (n := 0) (hsz := 16) (ho := 0) (lto := some 8) (lo := none) (obj := false) hK node hdr cursorT (by decide) rfl rfl (by decide) (by decide)
    (by simp) (by decide) hlp rfl (by decide) hp fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) (p : Nat) : DecsN tt 3 none Ly C cTy (fun A => cursR A (xs, p)) (cursV xs p) :=
  decsN_cursor_of (n := 1) (hsz := 16) (ho := 0) (lto := some 8) (lo := none) (obj := false) hK rfl node hdr cursorT (by decide) rfl (by decide) hlp rfl
    (by decide +kernel) (by decide +kernel) fun i _ => (decs_int .i64 i (by decide +kernel)).toN

theorem sizeAlign_c : sizeAlign cTy = .ok (cTy.sizeN, 8) := rfl

/-- `Cursor`, as `&mut self` points to it. -/
abbrev ptC : PointeeInfo := { layout := .Sized 16 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
abbrev tyC : MiniRust.Ty := .Ptr (.Ref .Mutable ptC)
abbrev lts : List (LocalName × MiniRust.Ty) := [(⟨1⟩, tyC), (⟨2⟩, i64)]
theorem safeC : SafePtr (.Ref .Mutable ptC) 16 8 := MiniRust.Entry.safePtr_ref rfl rfl

/-- The arguments, `&mut self` and `value`. -/
def args (xs : List Int) (p : Nat) (hp : PosOk xs p) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) : List SliceSpec :=
  [.obj (rcRefArg tt 3 Ly C cTy (cursV xs p) (cursPl xs p) (counted_ref safeC sizeAlign_c (by decide) (encs xs p hp h).good) (cursCh xs)), .scalar (.int x)]

/-- The translation `prog` as the Rust adapter runs it. -/
def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- What a call of the entry function leaves: the argument's cell holds a cursor over the list `ys`, at its node `q`. -/
def Post (ys : List Int) (q : Nat) (ps : List (ThinPointer BasicProvenance)) (v : MiniRust.Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  v = .Tuple [] ∧ ∃ (A : List Allocation) (a : Int) (k : Nat) (bs : Bytes) (ids : List Nat),
    (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
    ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ cursR A (ys, q) ids bs ∧ ∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids

theorem setup {prog : MiniRust.Program} {fe : MiniRust.Function} (hF : EntryFacts prog tt.entry fe MiniRust.unit_type lts) (xs : List Int) (p : Nat) (hp : PosOk xs p)
    (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) (hx : IntTy.i64.Fits x) :
    SharedSetup (impl prog) (⟨xs, p⟩, x) (args xs p hp h x) fe MiniRust.unit_type lts { ty := MiniRust.unit_type } := by
  refine EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (rcArg_localOk (sizeAlign_thin safeC)) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i64 x hx⟩) .nil), ?_, ?_, rfl, rfl, rfl⟩
  · intro k p' v e t hp' hv he ht
    match k with
    | 0 =>
      cases hp'; cases hv; cases he; cases ht
      exact rcRefArg_matches (mu := true) rfl rfl rfl rfl rfl rfl rfl (m := 0) (by decide) (by decide) (encs xs p hp h)
    | 1 => cases hp'; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rcArg_fits, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)

/-- **`Impl.Total` from a summary of `insert_before`.** -/
theorem total {prog : MiniRust.Program} {fe : MiniRust.Function} (hF : EntryFacts prog tt.entry fe MiniRust.unit_type lts)
    (xs : List Int) (p : Nat) (hp : PosOk xs p) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) (hx : IntTy.i64.Fits x) (ok : VG.Val → List VG.Val → Prop) {ys : List Int} {q : Nat}
    (hsum : EntrySummaryH prog fe MiniRust.unit_type lts (sliceImage (args xs p hp h x)) (Post ys q)) (hok : ok .unit [cursV ys q, .int x]) :
    (impl prog).Total (⟨xs, p⟩, x) ok := by
  refine total_of_summary_unit_slices (impl prog) (⟨xs, p⟩, x) ok (setup hF xs p hp h x hx) (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  rintro ps v cells n junk ⟨rfl, A, a, k, bs, ids, hA, hp', ha, hc, hnd, hids, hrep, hj⟩
  refine ⟨rfl, fun _ => cursV ys q, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, hok⟩
  · exact rcRefArg_final (n := 3) (al := 8) (decs ys q) sizeAlign_c
      (Left.of_rep hA hp' hc ha hnd hids (.of_good (MiniRust.Rep.rcCursor_good (fun at_ => MiniRust.rcHeaderL_good (MiniRust.Rep.pure_good _) _ _ _ _ at_) _ _ _ _ _) (ys, q)) hrep)
  · intro r hr
    cases hr
    exact Abstract.toVal_hasTy (α := Cursor) ⟨ys, q⟩
  · intro j a h
    simpa [specIds, args, rcArg] using hj j a h

/-! ## The arguments' cells -/

theorem encode_ref {m : Mutability} {pt : PointeeInfo} {n : Nat} {al : Align} (hlay : pt.layout = .Sized n al) {k : Nat} {a : Int} (h0 : 0 ≤ a)
    (h1 : a < 18446744073709551616) :
    (Ty.Ptr (.Ref m pt)).encode (P := BasicProvenance) (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩) = .ok (ptrBytes k a) := by
  have e : (PtrType.Ref m pt).meta_kind = .None := by obtain ⟨_, _, _, _, _⟩ := pt; cases hlay; rfl
  simp [Ty.encode, encodePtr, PtrType.as_wide_pair, e, encode_ptr_bytes h0 h1]

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : MiniRust.Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

/-- The size of a placed cell. -/
theorem size_of_placed {ss : List CellSpec} {n : Nat} {addrs : List Int} {A : List Allocation} (h : CellsPlaced ss n addrs A) (hl : A.length = n + addrs.length)
    {i : Nat} {d : Bytes} {a : Int} {al : Align} {kd : AllocationKind} (hi : n ≤ i) (hA : A[i]? = some ⟨d.toArray, a, al, kd, true, ()⟩) :
    ∃ s, ss[i - n]? = some s ∧ addrs[i - n]? = some a ∧ cellSize s.cell.1 = d.length ∧ al = cellAlign s.cell.1 ∧ kd = s.cell.2 := by
  have hi' := (List.getElem?_eq_some_iff.mp hA).1
  have hlt : i - n < addrs.length := by omega
  have hls : i - n < ss.length := by rw [← h.addrsOk.len]; exact hlt
  have g1 := List.getElem?_eq_getElem hlt
  have g2 := List.getElem?_eq_getElem hls
  have g := h.cells _ _ _ g2 g1
  rw [show n + (i - n) = i by omega, hA] at g
  simp only [Option.some.injEq, Allocation.mk.injEq] at g
  obtain ⟨e1, e2, e3, e4, -⟩ := g
  refine ⟨_, g2, by rw [g1, e2], ?_, e3, e4⟩
  obtain ⟨bs, w1, w2⟩ := CellSpec.encodeOk n h.addrsOk _ (h.ok _ (List.getElem_mem hls)) (h.kids _ (List.getElem_mem hls))
  have hd' := congrArg Array.size e1
  simp only [encBytes, w1, List.size_toArray] at hd'
  exact w2.symm.trans hd'.symm

/-- Two placed cells of `m` bytes that start at the same address are one. -/
theorem same_of_placed {ss : List CellSpec} {n : Nat} {addrs : List Int} {A : List Allocation} (h : CellsPlaced ss n addrs A) (hl : A.length = n + addrs.length)
    {m : Nat} (hm : 0 < m) {i j : Nat} {di dj : Bytes} {a : Int} {al : Align} {ki kj : AllocationKind} (hi : n ≤ i) (hj : n ≤ j) (li : di.length = m) (lj : dj.length = m)
    (hAi : A[i]? = some ⟨di.toArray, a, al, ki, true, ()⟩) (hAj : A[j]? = some ⟨dj.toArray, a, al, kj, true, ()⟩) : i = j := by
  obtain ⟨s, hs, ha, z1, -⟩ := size_of_placed h hl hi hAi
  obtain ⟨t, ht, hb, w1, -⟩ := size_of_placed h hl hj hAj
  rcases Nat.lt_trichotomy (i - n) (j - n) with hlt | he | hgt
  · have := (h.addrsOk.apart _ _ _ _ _ _ hlt hs ht ha hb).1
    rw [z1, w1] at this; omega
  · omega
  · have := (h.addrsOk.apart _ _ _ _ _ _ hgt ht hs hb ha).1
    rw [z1, w1] at this; omega

theorem sizes_ints (xs : List Int) : It.sizes (payIts K (es xs)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [It.sizes, EE.of, EE.it, Pl.leaf] using ih

theorem goods_ints {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∀ i ∈ payIts K (es xs), i.Good := by
  intro i hi
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact (encs_int (types := tt) (o := none) (ty := "i64") (h x hx)).good

theorem size_curs (xs : List Int) (p : Nat) : (cursPl xs p).size = xs.length + 1 := by
  show (payIts K (es xs)).length + It.sizes (payIts K (es xs)) + 1 = _
  rw [sizes_ints]; simp [EE.of]

/-- The list's own cell is the last one of the arguments' cells. -/
theorem list_cell (xs : List Int) (p : Nat) (hp : PosOk xs p) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) (ps : List (ThinPointer BasicProvenance)) :
    ∃ s, (specSS (args xs p hp h x) 0)[1 + xs.length]? = some s ∧ s.cell = (dTy, .Stack) := by
  obtain ⟨S, W, -, hH⟩ := sliceImage_argN (args xs p hp h x) 0 _ rfl ps
  obtain ⟨-, h2⟩ := refd_holds (S := _) (W := _) hH
  have e : ((cursPl xs p).pcs (specN (args xs p hp h x) 0 + 1)).length = xs.length + 1 := by
    rw [← size_curs xs p]; exact (encs xs p hp h).good.len _
  have key : ∀ S W, ∃ s, (((cursPl xs p).pcs (specN (args xs p hp h x) 0 + 1)).map (cellC S W))[xs.length]? = some s ∧ s.cell = (dTy, .Stack) := by
    intro S W
    refine ⟨cellC S W (dTy, .Stack, .tuple (fs.map fun y : Nat × Nat => (hdrCont none (es xs).length y.2).pv (specN (args xs p hp h x) 0 + 1))), ?_, rfl⟩
    rw [List.getElem?_map]
    show Option.map _ ((chainPcs K false (payIts K (es xs)) _ ++ [_])[xs.length]?) = _
    rw [List.getElem?_append_right (by rw [length_chainPcs (goods_ints h), sizes_ints]; simp [EE.of]), length_chainPcs (goods_ints h), sizes_ints]
    simp only [List.length_map, Nat.add_zero, Nat.sub_self, List.getElem?_cons_zero, Option.map_some]
  obtain ⟨s, hs, hs'⟩ := key _ _
  exact ⟨s, h2 _ _ hs, hs'⟩

theorem split16 {d : Bytes} (h : d.length = 16) : d = at8 d 0 ++ at8 d 8 := by
  rw [at8, at8, List.drop_zero, List.take_of_length_le (l := d.drop 8) (by simp [h]), List.take_append_drop]

theorem encode_unit : unit_type.encode (P := BasicProvenance) (.Tuple []) = .ok [] := by
  simp [unit_type, Ty.encode]; rfl

/-- The list's cell among the ones a cursor reaches: `kl` and its nodes are as many as the argument's cells after the cursor's own. -/
theorem cell_mem {ids : List Nat} {lo n : Nat} (hnd : ids.Nodup) (hr : ∀ k ∈ ids, lo ≤ k ∧ k < lo + (n + 1)) (hl : ids.length = n + 1) : lo + n ∈ ids := by
  have hsub : ids ⊆ List.range' lo (n + 1) := fun k hk => by have := hr k hk; rw [List.mem_range'_1]; omega
  have hp := (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [hl])
  exact hp.mem_iff.mpr (by rw [List.mem_range'_1]; omega)

/-- **The entry function on the arguments' image**: the cursor's cell then holds a cursor at the new node, before the node it was at. -/
theorem insert_entry {prog : MiniRust.Program} {ns : Ins.Names}
    (hE : ∀ o gp fp vp pre, (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre → Env o prog gp fp vp ns)
    (hF : EntryFacts prog tt.entry (Ins.Cursor_insert_before ns) MiniRust.unit_type lts) (xs : List Int) (p : Nat) (hp : PosOk xs p)
    (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) (hx : IntTy.i64.Fits x) :
    EntrySummaryH prog (Ins.Cursor_insert_before ns) MiniRust.unit_type lts (sliceImage (args xs p hp h x)) (Post (xs.take p ++ x :: xs.drop p) p) := by
  have hS := setup hF xs p hp h x hx
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 lxs nb ub A hfn hgl hcells hA hAl hret h0 hxs
  have E := hE o gp fp vp pre hfn hgl
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, lxs = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxs with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) prog gp fp vp cf (Ins.Cursor_insert_before ns) pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (args xs p hp h x)).cells.length := hcells.length_eq.symm
  have hAl' : A.length = pre.length + addrs.length := by rw [hAl, hla]
  obtain ⟨ax, bs, ids, g1, g2, g3, g4, g5, g6, ⟨nds, q1, q2, q3, kl, base, off, d, al, kd, ids', rfl, q4, q5, q6, q7, q8, q9, q10⟩, g8⟩ :=
    rcRef_placedIn (R := fun _ _ _ A => cursR A (xs, p)) (encs xs p hp h).good.placed sizeAlign_c hP (j := 0) rfl
  rw [show specN (args xs p hp h x) 0 = 0 from rfl, Nat.add_zero] at g1 g6 g8
  rw [show argIdx (args xs p hp h x) 0 = 0 from rfl] at g1
  have hkl := (List.getElem?_eq_some_iff.mp g6).1
  have h0l : 0 < addrs.length := by omega
  rw [size_curs] at g8
  -- the list's cell
  obtain ⟨r1, r2, r3, -, r5⟩ := q10
  obtain ⟨hD, rfl⟩ := dll_of_chain r5
  have hcnt : (kl :: nds.map (·.1)).length = xs.length + 1 := by simp [hD.len]
  have hd16 : d.length = 16 := by
    obtain ⟨s, hs, hsc⟩ := list_cell xs p hp h x (cellPtrs pre.length addrs)
    have hm := cell_mem g8.1 (fun k hk => g8.2 k hk) hcnt
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨t, ht, -, z, -⟩ := size_of_placed hP hAl' (by omega) q5
      rw [show kl - pre.length = 1 + xs.length by omega, hs] at ht
      obtain rfl := Option.some.inj ht
      rw [← z, hsc]; rfl
    · exfalso
      obtain ⟨n, hn, e⟩ := List.mem_map.mp hm
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
      obtain ⟨t, ht, -, z, -⟩ := size_of_placed hP hAl' (by omega) (hD.at_ i n hi).1
      rw [show n.1 - pre.length = 1 + xs.length by omega, hs] at ht
      obtain rfl := Option.some.inj ht
      rw [hsc, nodeB_length] at z
      exact absurd z (by decide)
  obtain rfl : off = 0 := by omega
  obtain ⟨t, ht, -, -, hal, hkd⟩ := size_of_placed hP hAl' (by have := (g8.2 kl List.mem_cons_self).1; omega) q5
  have htc : t.cell = (dTy, .Stack) := by
    obtain ⟨s, hs, hsc⟩ := list_cell xs p hp h x (cellPtrs pre.length addrs)
    have hm := cell_mem g8.1 (fun k hk => g8.2 k hk) hcnt
    rcases List.mem_cons.mp hm with hm | hm
    · rw [show kl - pre.length = 1 + xs.length by omega, hs] at ht
      obtain rfl := Option.some.inj ht
      exact hsc
    · exfalso
      obtain ⟨n, hn, e⟩ := List.mem_map.mp hm
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
      obtain ⟨t, ht, -, z, -⟩ := size_of_placed hP hAl' (by omega) (hD.at_ i n hi).1
      rw [show n.1 - pre.length = 1 + xs.length by omega, hs] at ht
      obtain rfl := Option.some.inj ht
      rw [hsc, nodeB_length] at z
      exact absurd z (by decide)
  rw [htc] at hal hkd
  obtain rfl : al = 8 := hal
  simp only at hkd
  subst hkd
  rw [show (List.drop 0 d).take 16 = d by rw [List.drop_zero, List.take_of_length_le (by omega)]] at r2 r3
  have hL : A[kl]? = some (list nds.head? nds.getLast? base) := by rw [q5, split16 hd16, r2, r3 8 rfl]
  have hX : A[pre.length]? = some (cursor kl base nds[p]? ax) := by rw [g6, split16 (d := bs) g5, q4, q2]; simp
  have bL : LocalAddr base 8 16 := ⟨by simpa using q6, q7, by rw [hd16] at q8; exact q8⟩
  have bx : LocalAddr ax 8 16 := ⟨g3, g2, by rw [show ((16 : Nat) : Int) = (cTy.sizeN : Int) from rfl]; exact g4⟩
  have hxl : pre.length ≠ kl := fun e => by have := (g8.2 kl List.mem_cons_self).1; omega
  have hge : ∀ n ∈ nds, pre.length + 1 ≤ n.1 ∧ n.1 < A.length := fun n hn => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
    exact ⟨(g8.2 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hn))).1, (List.getElem?_eq_some_iff.mp (hD.at_ i n hi).1).1⟩
  have hdis : ∀ n ∈ nds, ∀ m ∈ nds, n.2 = m.2 → n.1 = m.1 := fun n hn m hm e => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    have h2 := (hD.at_ j m hj).1
    have b1 := hge n hn; have b2 := hge m hm
    rw [← e] at h2
    exact same_of_placed hP hAl' (m := 48) (by omega) (by omega) (by omega) nodeB_length nodeB_length (hD.at_ i n hi).1 h2
  have hargs : (sliceImage (args xs p hp h x)).args (cellPtrs pre.length addrs) = [.Ptr ⟨⟨ax, some (⟨pre.length⟩, ())⟩, none⟩, .Int x] := by
    have hl : (sliceImage (args xs p hp h x)).args (cellPtrs pre.length addrs) = [((sliceImage (args xs p hp h x)).args (cellPtrs pre.length addrs)).headD (.Int 0), .Int x] := rfl
    rw [hl] at g1 ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq] at g1
    rw [g1]
  have hps : addrs[0]? = some ax := by
    have := (List.cons.inj hargs).1
    change (PV.ptr 0 0).toValue (cellPtrs pre.length addrs) _ _ = _ at this
    simp only [PV.toValue, thinAt_zero, cellPtrs_getD pre.length addrs 0 _ (List.getElem?_eq_getElem h0l), Value.Ptr.injEq, Pointer.mk.injEq, ThinPointer.mk.injEq] at this
    rw [List.getElem?_eq_getElem h0l, this.1.1]
  rw [hargs]
  have hx' : -9223372036854775808 ≤ x ∧ x < 9223372036854775808 := by
    have := hx; simp only [IntTy.Fits, IntTy.range] at this; omega
  obtain ⟨post, s, w, nx, pv, ⟨hpl, hrun⟩, hfin⟩ := insert_list E hx' hD hp hX bx hL bL hxl hdis
  have c1 : cellSize MiniRust.unit_type = 0 := rfl
  have c2 : cellAlign MiniRust.unit_type = 1 := rfl
  rw [c1, c2] at hret h0
  have hrun := hrun [⟨#[], raddr, 1, .Stack, true, ()⟩] (A.length + 1) A.length raddr x0 x1 x2 acc cf callers nb ub c out (by simp)
    (by simp [RetSlot]) (Nat.le_refl _) (by simpa [LocalAddr] using AddrFit.bounds hret) (by simpa [LocalAddr] using AddrFit.bounds h0)
    (by simpa [LocalAddr] using AddrFit.bounds f1) (by simpa [LocalAddr] using AddrFit.bounds f2)
  have hm : argLocals lts [x1, x2] [.Ptr ⟨⟨ax, some (⟨pre.length⟩, ())⟩, none⟩, .Int x] =
      [⟨(ptrBytes pre.length ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes x).toArray, x2, 8, .Stack, true, ()⟩] := by
    have e1 : tyC.encode (P := BasicProvenance) (.Ptr ⟨⟨ax, some (⟨pre.length⟩, ())⟩, none⟩) = .ok (ptrBytes pre.length ax) := encode_ref rfl (Int.le_of_lt g2) (by have := bx.2.2; omega)
    have e2 : i64.encode (P := BasicProvenance) (.Int x) = .ok (i64Bytes x) := by simp only [MiniRust.Ty.encode]; exact encodeInt_i64 (by unfold I64; omega)
    simp only [argLocals, encBytes, e1, e2]; rfl
  rw [hm]
  refine Reaches.mono hrun ?_ (fun _ _ h => h)
  rintro m ⟨kh, ah, hkh, bh, junk, acc', c', hj, hN, rfl⟩
  have e : ∀ v : Allocation, (post kh ah ++ [(⟨#[], raddr, 1, .Stack, true, ()⟩ : Allocation)]).set A.length v = post kh ah ++ [v] := fun v => by
    rw [← hpl kh ah, List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [e] at hN ⊢
  obtain ⟨nds', hn', w1, w2, w3, w4⟩ := hfin kh ah _ (by omega) bh hN fun i hi => by
    rw [List.append_assoc, List.getElem?_append_left (by rw [hpl]; exact hi)]
  have hB0 : ∀ i, i < A.length → (post kh ah ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] ++ junk)[i]? = (post kh ah)[i]? := fun i hi => by
    rw [List.append_assoc, List.getElem?_append_left (by rw [hpl]; exact hi)]
  have hIn : (After.mk (cellPtrs pre.length addrs) ((post kh ah).drop pre.length) (A.length + 1) junk).In (post kh ah ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] ++ junk) := by
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by have := hpl kh ah; omega)), ?_⟩
      rw [List.append_assoc]; exact getElem?_append_of_some hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by have := hpl kh ah; simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; have := hpl kh ah; simp only [List.length_append, List.length_singleton]; omega
  have hmem : ∀ k, k ∈ nds'.map (·.1) ↔ k = kh ∨ k ∈ nds.map (·.1) := fun k => by
    have e := List.take_append_drop p nds
    subst hn'
    conv => rhs; rw [← e]
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  have hklA : kl < A.length := (List.getElem?_eq_some_iff.mp hL).1
  have hkh' : kh < A.length + 1 + junk.length := by
    have := (List.getElem?_eq_some_iff.mp hN).1
    have := hpl kh ah
    simp only [List.length_append, List.length_singleton] at *; omega
  refine ⟨.Tuple [], [], post kh ah, junk, acc', out, c', hpl kh ah, fun i hi => ?_, ⟨rfl, _, ax, pre.length, ptrBytes kl base ++ optPtrBytes nds'[p]?, kl :: nds'.map (·.1), hIn, ?_, g3, ?_, ?_, ?_, ?_, fun j a ha => ?_⟩, ?_, ?_⟩
  · rw [← hB0 i (by omega)]
    refine w4 i (by omega) (by omega) (fun e => by have := (g8.2 kl List.mem_cons_self).1; omega) fun hm => ?_
    have := (g8.2 i (List.mem_cons_of_mem _ hm)).1; omega
  · rw [cellPtrs_getElem? _ _ _ _ hps]; rfl
  · rw [List.getElem?_drop, Nat.add_zero, ← hB0 _ hkl]; exact w1
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, w3.nd⟩
    rcases (hmem kl).mp hm with h | h
    · omega
    · exact (List.nodup_cons.mp g8.1).1 h
  · intro i hi
    have key : ∀ i, pre.length ≤ i → i < A.length → (After.mk (cellPtrs pre.length addrs) ((post kh ah).drop pre.length) (A.length + 1) junk).Has i := fun i h1 h2 =>
      .inl ⟨i - pre.length, addrs[i - pre.length]'(by omega), by have := hpl kh ah; simp only [List.length_drop]; omega, by
        simp only; rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact key _ (by have := (g8.2 i List.mem_cons_self).1; omega) hklA
    · rcases (hmem i).mp hi with rfl | hi
      · exact .inr ⟨i - (A.length + 1), by simp only; omega⟩
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi
        exact key _ (by have := (hge n hn).1; omega) (hge n hn).2
  · have u8 : ∀ (k : Nat) (a : Int), (ptrBytes k a).length = 8 := ptrBytes_length
    refine ⟨nds', by simp [ptrBytes_length, optPtrBytes_length], (at8_add (u8 _ _) 0).trans (at8_all (by simp [optPtrBytes_length])), ?_,
      kl, base, 0, optPtrBytes nds'.head? ++ optPtrBytes nds'.getLast?, 8, .Stack, nds'.map (·.1), rfl, ?_, w2, by simpa using q6, q7, ?_, ?_, ?_⟩
    · have : (xs.take p ++ x :: xs.drop p) ≠ [] := by simp
      simp only [this, ite_false]
      unfold PosOk at hp
      split at hp
      · next h => subst h; subst hp; simp
      · simp; omega
    · rw [at8_zero (u8 _ _)]; simp
    · simp [optPtrBytes_length]; have := bL.2.2; omega
    · simp [optPtrBytes_length]
    · rw [List.drop_zero, List.take_of_length_le (l := optPtrBytes nds'.head? ++ optPtrBytes nds'.getLast?) (by simp [optPtrBytes_length])]
      refine ⟨by simp [optPtrBytes_length], at8_zero (optPtrBytes_length _), fun o ho => ?_, by simp, ?_⟩
      · obtain rfl := Option.some.inj ho
        exact (at8_add (optPtrBytes_length _) 0).trans (at8_all (optPtrBytes_length _))
      · refine chain_of_dll w3 fun i hi => ?_
        have hf : IntTy.i64.Fits i := by
          rcases List.mem_append.mp hi with h' | h'
          · exact h i (List.mem_of_mem_take h')
          · rcases List.mem_cons.mp h' with rfl | h'
            · exact hx
            · exact h i (List.mem_of_mem_drop h')
        simp only [IntTy.Fits, IntTy.range] at hf; unfold I64; omega
  · rcases hj j a ha with h | ⟨-, h⟩
    · exact .inl h.1
    · refine .inr (List.mem_cons_of_mem _ ((hmem _).mpr (.inl ?_)))
      have h' : (post kh ah).length + 1 + j = kh := by simpa using h
      have := hpl kh ah; omega
  · exact encode_unit
  · rw [List.append_assoc]; rfl


/-! ## The specification half -/

theorem admits_param {P : VG.Problem} (i : VG.Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : VG.Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (true, b))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { shapes := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_left _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

theorem admits_shape {P : VG.Problem} (i : VG.Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : VG.Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (b, true))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { ints := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_right _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

/-- `Impl.Admits` gives the values their Rust range, and the cursor its invariant. -/
theorem fits_cursor (prog : MiniRust.Program) {xs : List Int} {pos x : Int} (hx : (impl prog).Admits (⟨xs, pos⟩, x)) :
    (∀ i ∈ xs, IntTy.i64.Fits i) ∧ IntTy.i64.Fits x ∧ (if xs = [] then pos = 0 else 0 ≤ pos ∧ pos < xs.length) := by
  have h1 : Layout.admits { shapes := false } none Ly (.tuple [.seq (xs.map .int), .int pos]) = true :=
    admits_param (impl prog) (⟨xs, pos⟩, x) hx (k := 0) (b := true) rfl rfl rfl rfl
  have h2 : Layout.admits { shapes := false } none (.int .i64) (.int x) = true :=
    admits_param (impl prog) (⟨xs, pos⟩, x) hx (k := 1) (b := false) rfl rfl rfl rfl
  have h3 : Layout.admits { ints := false } none Ly (.tuple [.seq (xs.map .int), .int pos]) = true :=
    admits_shape (impl prog) (⟨xs, pos⟩, x) hx (k := 0) (b := true) rfl rfl rfl rfl
  clear hx
  refine ⟨?_, by simp only [Layout.admits, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2, ?_⟩
  · simp only [Problems.SV0004.rust.list, Layout.chainOf, Layout.admits, Bool.and_eq_true] at h1
    replace h1 := h1.1
    clear h2 h3
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, Layout.admits, Layout.admitsAll, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1 ih
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h1.1
      · exact ih h1.2 i hi
  · simp only [Problems.SV0004.rust.list, Layout.chainOf, Layout.admits, Bool.and_eq_true] at h3
    replace h3 := h3.2
    cases xs with
    | nil => simpa using h3
    | cons y ys => simpa using h3

/-- The specification half, for any program with the bodies and the entry facts. -/
theorem correct_of (prog : MiniRust.Program) (ns : Ins.Names)
    (hE : ∀ o gp fp vp pre, (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre → Env o prog gp fp vp ns)
    (hF : EntryFacts prog tt.entry (Ins.Cursor_insert_before ns) MiniRust.unit_type lts) : (impl prog).Correct := by
  rintro ⟨⟨xs, pos⟩, x⟩ hpre hadm
  obtain ⟨h, hx, hpos⟩ := fits_cursor prog hadm
  obtain ⟨p, rfl⟩ : ∃ p : Nat, pos = p := ⟨pos.toNat, by split at hpos <;> omega⟩
  have hp : PosOk xs p := by
    unfold PosOk; split at hpos <;> simp_all
  refine total hF xs p hp h x hx _ (insert_entry hE hF xs p hp h x hx) ⟨(), (⟨xs.take p ++ x :: xs.drop p, p⟩, x), rfl, problem.args.ofVals_toVals (⟨xs.take p ++ x :: xs.drop p, p⟩, x), ?_, ?_⟩
  · intro k q hk hm _ _
    match k with
    | 0 => cases hk; cases hm
    | 1 => rfl
    | k + 2 => simp [problem] at hk
  · show post ⟨xs, p⟩ x ⟨xs.take p ++ x :: xs.drop p, p⟩
    unfold PosOk at hp
    refine ⟨fun _ => ?_, ?_⟩
    · split at hp
      · next h => subst h; subst hp; simp
      · simp; omega
    · by_cases h0 : xs = []
      · subst h0; simp at hp; subst hp; simp
      · simp [h0, add_at]
end MiniRust.VGTest.SV0004.Enc

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library MiniRust.Entry
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## The translation -/

minirust_program program from "program.json"
minirust_generic_library_in program from "program.json" fn 3 is Ins
minirust_generic_library_in program from "program.json" fn 4 is OptRcIsNone
minirust_generic_library_in program from "program.json" fn 5 is RefCellNew
minirust_generic_library_in program from "program.json" fn 6 is RcNew
minirust_generic_library_in program from "program.json" fn 7 is RcClone
minirust_generic_library_in program from "program.json" fn 8 is DropOptRc
minirust_generic_library_in program from "program.json" fn 9 is OptRcClone
minirust_generic_library_in program from "program.json" fn 10 is OptRcUnwrap
minirust_generic_library_in program from "program.json" fn 11 is OptRcAsRef
minirust_generic_library_in program from "program.json" fn 12 is OptRcUnwrapRef
minirust_generic_library_in program from "program.json" fn 13 is RcPtrEq
minirust_generic_library_in program from "program.json" fn 14 is RcDowngrade
minirust_generic_library_in program from "program.json" fn 15 is RcDeref
minirust_generic_library_in program from "program.json" fn 16 is RefCellBorrowMut
minirust_generic_library_in program from "program.json" fn 17 is RefMutDeref
minirust_generic_library_in program from "program.json" fn 18 is OptWeakDrop
minirust_generic_library_in program from "program.json" fn 19 is RefMutDrop
minirust_generic_library_in program from "program.json" fn 20 is RefCellBorrow
minirust_generic_library_in program from "program.json" fn 21 is RefDeref
minirust_generic_library_in program from "program.json" fn 22 is OptWeakClone
minirust_generic_library_in program from "program.json" fn 23 is RefDrop
minirust_generic_library_in program from "program.json" fn 24 is OptWeakUnwrap
minirust_generic_library_in program from "program.json" fn 25 is WeakUpgrade
minirust_generic_library_in program from "program.json" fn 26 is DropRc
minirust_generic_library_in program from "program.json" fn 27 is WeakDropOwned
minirust_generic_library_in program from "program.json" fn 64 is DropFields2

/-- **What the proof needs holds in the translation**: the library's bundles, matched by the kernel above. -/
theorem env (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (pre : List Allocation) (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) (hgl : GlobalsAt program gp pre) : Env o program gp fp vp program.Ins_names := by
  have bO := program.DropOptRc_body; have bW := program.OptWeakDrop_body
  have pO := DropOptRc.ptrs_of_fns bO hfn
  have hS : RcSizes 24 32 48 := by constructor <;> decide
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 
      { bI := program.OptRcIsNone_body, pI := OptRcIsNone.ptrs_of_fns program.OptRcIsNone_body hfn, eI := rfl
        bC := program.RefCellNew_body, pC := RefCellNew.ptrs_of_fns program.RefCellNew_body hfn, eC := rfl
        bN := program.RcNew_body, pN := RcNew.ptrs_of_fns program.RcNew_body hfn, eN := rfl
        bK := program.RcClone_body, pK := RcClone.ptrs_of_fns program.RcClone_body hfn, eK := rfl
        bO := program.OptRcClone_body, pO := OptRcClone.ptrs_of_fns program.OptRcClone_body hfn, eO := rfl
        bU := program.OptRcUnwrap_body, pU := OptRcUnwrap.ptrs_of_fns program.OptRcUnwrap_body hfn, eU := rfl
        bA := program.OptRcAsRef_body, pA := OptRcAsRef.ptrs_of_fns program.OptRcAsRef_body hfn, eA := rfl
        bV := program.OptRcUnwrapRef_body, pV := OptRcUnwrapRef.ptrs_of_fns program.OptRcUnwrapRef_body hfn, eV := rfl
        bE := program.RcPtrEq_body, pE := RcPtrEq.ptrs_of_fns program.RcPtrEq_body hfn, eE := rfl
        bW := program.RcDowngrade_body, pW := RcDowngrade.ptrs_of_fns program.RcDowngrade_body hfn, eW := rfl
        bD := program.RcDeref_body, pD := RcDeref.ptrs_of_fns program.RcDeref_body hfn, eD := rfl
        bM := program.RefCellBorrowMut_body, pM := RefCellBorrowMut.ptrs_of_fns program.RefCellBorrowMut_body hfn, eM := rfl
        bX := program.RefMutDeref_body, pX := RefMutDeref.ptrs_of_fns program.RefMutDeref_body hfn, eX := rfl
        bY := program.RefMutDrop_body, pY := RefMutDrop.ptrs_of_fns program.RefMutDrop_body hfn, eY := rfl
        bB := program.RefCellBorrow_body, pB := RefCellBorrow.ptrs_of_fns program.RefCellBorrow_body hfn, eB := rfl
        bF := program.RefDeref_body, pF := RefDeref.ptrs_of_fns program.RefDeref_body hfn, eF := rfl
        bR := program.RefDrop_body, pR := RefDrop.ptrs_of_fns program.RefDrop_body hfn, eR := rfl
        bZ := program.OptWeakClone_body, pZ := OptWeakClone.ptrs_of_fns program.OptWeakClone_body hfn, eZ := rfl
        bH := program.OptWeakUnwrap_body, pH := OptWeakUnwrap.ptrs_of_fns program.OptWeakUnwrap_body hfn, eH := rfl
        bG := program.WeakUpgrade_body, pG := WeakUpgrade.ptrs_of_fns program.WeakUpgrade_body hfn, eG := rfl
        bT := program.WeakDropOwned_body, pT := WeakDropOwned.ptrs_of_fns program.WeakDropOwned_body hfn, eT := rfl }, ?_⟩,
    ?_, program.Ins_body, Ins.ptrs_of_fns program.Ins_body hfn, ⟨_, _, _, bO.ptr_drop_in_place⟩, pO.ptr_drop_in_place,
    ⟨_, _, _, program.DropRc_body.ptr_drop_in_place⟩, (DropRc.ptrs_of_fns program.DropRc_body hfn).ptr_drop_in_place, ⟨_, _, _, bW.ptr_drop_in_place⟩, (OptWeakDrop.ptrs_of_fns bW hfn).ptr_drop_in_place⟩
  · obtain ⟨y, hy, hy'⟩ : ∃ y ∈ program.globals, y.1 = program.RcNew_names.BoxNewRcInner.BoxNewUninit.g0 := by decide
    obtain ⟨ag, kg, h1, -, h2⟩ := hgl y hy
    rw [hy'] at h1
    obtain ⟨-, h2, h3⟩ := AddrFit.bounds h2
    exact ⟨ag, kg, h1, h2, by omega⟩
  · refine rcGlue (fo := links) (nr := program.DropRc_names) program.DropRc_body (DropRc.ptrs_of_fns program.DropRc_body hfn) bO pO rfl hS (by decide) ?_ ?_
    · intro kn an pre post han h
      exact valueGlue2 (ns := program.DropFields2_names) program.DropFields2_body (DropFields2.ptrs_of_fns program.DropFields2_body hfn) ⟨by decide, by decide, ⟨_, rfl⟩⟩ ⟨by decide, by decide, ⟨_, rfl⟩⟩ hS (by decide) (by decide) rfl rfl kn an pre post han h
    · intro _
      exact ⟨program.OptWeakDrop_names, _, _, _, rfl, bW, OptWeakDrop.ptrs_of_fns bW hfn, by constructor <;> decide⟩

/-- The program's facts the entry lemma needs (computations). -/
theorem facts : EntryFacts program Enc.tt.entry (Ins.Cursor_insert_before program.Ins_names) unit_type Enc.lts := by
  refine ⟨by rfl, by decide, by decide, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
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
    rcases hc with rfl | rfl | rfl <;> simp [check_abi_compatibility, unit_type]

/-- **SV-0004**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : (Enc.impl program).Correct := Enc.correct_of program _ env facts

end MiniRust.VGTest.SV0004
#print axioms MiniRust.VGTest.SV0004.correct
