import MiniRustLean.Frontend.Elab
import MiniRustLean.Library.BundlesRc
import MiniRustLean.Library.BundlesRcDrop
import MiniRustLean.Library.BundlesRcWeak
import MiniRustLean.Library.DropRc
import MiniRustLean.Library.RcClone
import MiniRustLean.Library.RcDowngrade
import MiniRustLean.Library.RcDropChain
import MiniRustLean.Library.RcMemDrop
import MiniRustLean.Library.RcNew
import MiniRustLean.Library.RcOption
import MiniRustLean.Library.RcRef
import MiniRustLean.Library.RcUpgrade
import MiniRustLean.Library.RcWeakClone
import MiniRustLean.Library.RcWeakDropOwned
import MiniRustLean.Library.RefCellNew
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.DropGlue
import MiniRustLean.Proof.LayoutRc
import MiniRustLean.Proof.PayloadLayouts
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy

/-! SV-0004: the bytes of a node, the library's functions that `insert_before` calls (`Lib`), and lists of nodes in memory (`Dll`). -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Ins from "program.json" fn 3 leaving 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27

/-- The bytes of a link, kept folded while the code around it runs. -/
def lnk (p : Option (Nat × Int)) : Bytes := optPtrBytes p

@[minirust_simps, minirust_length] theorem lnk_length (p : Option (Nat × Int)) : (lnk p).length = 8 := by simp [lnk, optPtrBytes_length]

/-- The bytes of a node: the counts, the borrow flag, `data`, `next`, `prev`. -/
abbrev nodeB (s w : Nat) (f v : Int) (nx pv : Option (Nat × Int)) : Bytes :=
  (u64Bytes s).toList ++ ((u64Bytes w).toList ++ (i64Bytes f ++ (i64Bytes v ++ (lnk nx ++ lnk pv))))

/-- A node's allocation. -/
abbrev node (s w : Nat) (f v : Int) (nx pv : Option (Nat × Int)) (a : Int) : Allocation := ⟨(nodeB s w f v nx pv).toArray, a, 8, .Heap, true, ()⟩

/-- An allocation that starts with a strong count. -/
abbrev counted (s : Nat) (dn : Bytes) (a : Int) : Allocation := ⟨((u64Bytes s).toList ++ dn).toArray, a, 8, .Heap, true, ()⟩

/-- The list's allocation: `head`, `tail`. -/
abbrev list (h t : Option (Nat × Int)) (a : Int) : Allocation := ⟨(optPtrBytes h ++ optPtrBytes t).toArray, a, 8, .Stack, true, ()⟩

/-- The cursor's allocation: the pointer to the list, `current`. -/
abbrev cursor (kl : Nat) (al : Int) (c : Option (Nat × Int)) (a : Int) : Allocation := ⟨(ptrBytes kl al ++ optPtrBytes c).toArray, a, 8, .Stack, true, ()⟩

/-- `Node`'s links, `next` and `prev`. -/
abbrev links : List (Nat × Bool) := [(8, false), (16, true)]

theorem nodeB_length {s w : Nat} {f v : Int} {nx pv : Option (Nat × Int)} : (nodeB s w f v nx pv).length = 48 := by
  simp [u64Bytes_size, i64Bytes_length, lnk_length]

/-- The type of a node's `prev` link, `Option<Weak<RefCell<_>>>`. -/
def optWeakTy : Ty :=
  Ty.Enum
    [(0, Variant.mk (Ty.Tuple [] { «end» := 8, align := 8, packed_align := none } none)
        [(0, { signed := Signedness.Unsigned, size := 8 }, 0)]),
     (1, Variant.mk
        (Ty.Tuple
          [(0, Ty.Tuple
              [(0, Ty.Tuple [(0, Ty.Ptr (PtrType.Raw PointerMetaKind.None))]
                  { «end» := 8, align := 8, packed_align := none } none),
               (8, Ty.Tuple [] { «end» := 0, align := 1, packed_align := none } none)]
              { «end» := 8, align := 8, packed_align := none } none)]
          { «end» := 8, align := 8, packed_align := none } none)
        [])]
    { signed := Signedness.Signed, size := 8 }
    (Discriminator.Branch 0 { signed := Signedness.Unsigned, size := 8 } (Discriminator.Known 1)
      [((0, 1), Discriminator.Known 0)])
    8 8

/-- The value of a weak link. -/
def optWeakVal : Option (Nat × Int) → Val BasicMemory
  | none => .Variant 0 (.Tuple [])
  | some (k, a) => .Variant 1 (.Tuple [.Tuple [.Tuple [.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩], .Tuple []]])

/-- The fields of `struct Node { data: i64, next: Option<Rc<RefCell<Node>>>, prev: Option<Weak<RefCell<Node>>> }`. -/
def nodeFs : List (Offset × Ty) := [(0, .Int ⟨.Signed, 8⟩), (8, optRcTy), (16, optWeakTy)]

/-- The bytes of a node's value are those of a value of its type. -/
theorem typedBytes_node (v : Int) (h0 : -9223372036854775808 ≤ v) (h1 : v < 9223372036854775808)
    (nx pv : Option (Nat × Int)) (h : ∀ p ∈ nx, 0 < p.2 ∧ p.2 < 18446744073709551616) (h' : ∀ p ∈ pv, 0 < p.2 ∧ p.2 < 18446744073709551616) :
    TypedBytes (.Tuple nodeFs ⟨24, 8, none⟩ none) (.Tuple [.Int v, optRcVal nx, optWeakVal pv])
      (i64Bytes v ++ (optPtrBytes nx ++ optPtrBytes pv)) := by
  rcases nx with _ | ⟨k, a⟩ <;> rcases pv with _ | ⟨k', a'⟩
  all_goals try (obtain ⟨h0, h1⟩ := h _ rfl; simp only at h0 h1)
  all_goals try (obtain ⟨h0', h1'⟩ := h' _ rfl; simp only at h0' h1')
  all_goals minirust_typed_bytes [nodeFs, optRcTy, optRcVal, optWeakTy, optWeakVal]

/-- What a call of the drop glue `f` (start block `st`) on the pointer `(kz, az)` does, in summary form. -/
abbrev GlueRun (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (st : Nat)
    (kz : Nat) (az : Int) (pre post : List Allocation) : Prop :=
  ∀ (k : Nat) (x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (bb : BbName) (ub : Option BbName) (c : Nat) (out : String), pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
    Reaches o (CallExitZ prog gp fp vp post cf callers bb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kz az).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 f st k x0 x1 bb ub :: cf :: callers) out c)

/-- The drop glue `n` of the program, whose runs are `GlueRun`s. -/
def Glue (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (n : FnName) (f : Function) (st : Nat) : Prop :=
  FnIn prog n f ∧ (∃ p, FnAt fp n p) ∧ ∃ ls bl, f = glueFn ls bl st

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {nR nO nW : FnName} {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat}

theorem run_of {n : FnName} {kz : Nat} {az : Int} {pre post : List Allocation} (h : DropsTo o prog gp fp vp n kz az pre post)
    (hf : FnIn prog n (glueFn ls bl st)) : GlueRun o prog gp fp vp (glueFn ls bl st) st kz az pre post := by
  obtain ⟨-, -, f, ls', bl', st', rfl, hf', H⟩ := h
  have e := Option.some.inj (hf.symm.trans hf')
  obtain rfl : st = st' := by have := congrArg Function.start e; simpa [glueFn] using this
  rw [← e] at H
  intro k x0 x1 acc cf callers bb ub c out hk h0 h1
  simpa using H [] k x0 x1 acc cf callers bb ub c out (by simpa using hk) h0 h1

/-- `drop_in_place::<Option<Rc<_>>>` of `None`. -/
theorem drop_none (G : RcGlue o prog gp fp vp links 48 nR nO nW) (hf : FnIn prog nO (glueFn ls bl st)) {kz : Nat} {az : Int} {kd : AllocationKind} (dl dr : Bytes)
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ (optPtrBytes none ++ dr)).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) : GlueRun o prog gp fp vp (glueFn ls bl st) st kz (az + dl.length) m m :=
  run_of (G.optNone kz az kd dl dr m (by rw [List.append_assoc]; exact hZ) hdl bz) hf

/-- `drop_in_place::<Rc<_>>` of a handle whose node keeps others. -/
theorem drop_rc (G : RcGlue o prog gp fp vp links 48 nR nO nW) (hf : FnIn prog nR (glueFn ls bl st)) {kz kn : Nat} {az an : Int} {kd : AllocationKind} (dl dr dn : Bytes) (s : Nat)
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ (ptrBytes kn an ++ dr)).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) (hne : kn ≠ kz) (hN : m[kn]? = some (counted (s + 1) dn an)) (hdn : dn.length = 40)
    (bN : BoxAddr an 48) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    GlueRun o prog gp fp vp (glueFn ls bl st) st kz (az + dl.length) m (m.set kn (counted s dn an)) :=
  run_of (G.shared kz kn az an kd kd .Heap dl dr dl dr dn s m (by rw [List.append_assoc]; exact hZ) hdl bz hN (by omega) bN hs hs'
    (by rw [List.getElem?_set_ne hne, List.append_assoc]; exact hZ) rfl rfl) hf

/-- `drop_in_place::<Option<Rc<_>>>` of a handle whose node keeps others. -/
theorem drop_some (G : RcGlue o prog gp fp vp links 48 nR nO nW) (hf : FnIn prog nO (glueFn ls bl st)) {kz kn : Nat} {az an : Int} {kd : AllocationKind} (dl dr dn : Bytes) (s : Nat)
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ (ptrBytes kn an ++ dr)).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) (hne : kn ≠ kz) (hN : m[kn]? = some (counted (s + 1) dn an)) (hdn : dn.length = 40)
    (bN : BoxAddr an 48) (hs : 1 ≤ s) (hs' : s + 1 < 18446744073709551616) :
    GlueRun o prog gp fp vp (glueFn ls bl st) st kz (az + dl.length) m (m.set kn (counted s dn an)) :=
  run_of (G.optSome kz kn az an kd dl dr m _ (by rw [List.append_assoc]; exact hZ) hdl bz bN
    (G.shared kz kn az an kd kd .Heap dl dr dl dr dn s m (by rw [List.append_assoc]; exact hZ) hdl bz hN (by omega) bN hs hs'
      (by rw [List.getElem?_set_ne hne, List.append_assoc]; exact hZ) rfl rfl)) hf

/-- `drop_in_place::<Option<Weak<_>>>` of `None`. -/
theorem drop_weakNone (G : RcGlue o prog gp fp vp links 48 nR nO nW) (hf : FnIn prog nW (glueFn ls bl st)) {kz : Nat} {az : Int} {kd : AllocationKind} (dl dr : Bytes)
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ (optPtrBytes none ++ dr)).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) : GlueRun o prog gp fp vp (glueFn ls bl st) st kz (az + dl.length) m m :=
  run_of (G.weakNone (by decide) kz az kd dl dr m (by rw [List.append_assoc]; exact hZ) hdl bz) hf

/-- `drop_in_place::<Option<Weak<_>>>` of a weak link that is not the last. -/
theorem drop_weakSome (G : RcGlue o prog gp fp vp links 48 nR nO nW) (hf : FnIn prog nW (glueFn ls bl st)) {kz kn : Nat} {az an : Int} {kd : AllocationKind} (dl dr dn : Bytes) (s w : Nat)
    {m : List Allocation} (hZ : m[kz]? = some ⟨(dl ++ (ptrBytes kn an ++ dr)).toArray, az, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (bz : BoxAddr az (dl.length + 8 + dr.length)) (hne : kz ≠ kn)
    (hN : m[kn]? = some ⟨((u64Bytes s).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩) (hdn : dn.length = 32)
    (bN : BoxAddr an 48) (hs : s < 18446744073709551616) (hw : 1 ≤ w) (hw' : w + 1 < 18446744073709551616) :
    GlueRun o prog gp fp vp (glueFn ls bl st) st kz (az + dl.length) m
      (m.set kn ⟨((u64Bytes s).toList ++ ((u64Bytes w).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩) := by
  have h := run_of (G.weakSome (by decide) kz kn az an kd dl dr dn s w m (by rw [List.append_assoc]; exact hZ) hdl bz hne hN (by omega) bN (by omega) hs hw') hf
  rwa [show decide (w ≠ 0) = true from decide_eq_true (by omega)] at h
end


-- The types of a node's fields, compared with a callee's parameter.
attribute [minirust_simps] nodeFs optRcTy optWeakTy

/-- The library's functions that `insert_before` calls. -/
structure Lib (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (ns : Ins.Names)
    (nI : OptRcIsNone.Names) (nC : RefCellNew.Names) (nN : RcNew.Names) (nK : RcClone.Names) (nO : OptRcClone.Names) (nU : OptRcUnwrap.Names) (nA : OptRcAsRef.Names) (nV : OptRcUnwrapRef.Names) (nE : RcPtrEq.Names) (nW : RcDowngrade.Names) (nD : RcDeref.Names) (nM : RefCellBorrowMut.Names) (nX : RefMutDeref.Names) (nY : RefMutDrop.Names) (nB : RefCellBorrow.Names) (nF : RefDeref.Names) (nR : RefDrop.Names) (nZ : OptWeakClone.Names) (nH : OptWeakUnwrap.Names) (nG : WeakUpgrade.Names) (nT : WeakDropOwned.Names) : Prop where
  bI : OptRcIsNone.Body prog nI
  pI : OptRcIsNone.Ptrs fp nI
  eI : nI.Option_is_none = ns.Option_is_none
  bC : RefCellNew.Body prog nC nodeFs 24 32
  pC : RefCellNew.Ptrs fp nC
  eC : nC.RefCell_new = ns.RefCell_new
  bN : RcNew.Body prog nN nodeFs 24 32 48 48
  pN : RcNew.Ptrs fp nN
  eN : nN.Rc_new = ns.Rc_new
  bK : RcClone.Body prog nK nodeFs 24 32 48
  pK : RcClone.Ptrs fp nK
  eK : nK.Rc_clone = ns.Rc_clone
  bO : OptRcClone.Body prog nO nodeFs 24 32 48
  pO : OptRcClone.Ptrs fp nO
  eO : nO.Option_clone = ns.Option_clone
  bU : OptRcUnwrap.Body prog nU
  pU : OptRcUnwrap.Ptrs fp nU
  eU : nU.Option_unwrap = ns.Option_unwrap
  bA : OptRcAsRef.Body prog nA
  pA : OptRcAsRef.Ptrs fp nA
  eA : nA.Option_as_ref = ns.Option_as_ref
  bV : OptRcUnwrapRef.Body prog nV
  pV : OptRcUnwrapRef.Ptrs fp nV
  eV : nV.Option_unwrap = ns.Option_unwrap_12
  bE : RcPtrEq.Body prog nE
  pE : RcPtrEq.Ptrs fp nE
  eE : nE.Rc_ptr_eq = ns.Rc_ptr_eq
  bW : RcDowngrade.Body prog nW nodeFs 24 32 48
  pW : RcDowngrade.Ptrs fp nW
  eW : nW.Rc_downgrade = ns.Rc_downgrade
  bD : RcDeref.Body prog nD nodeFs 24 32 48
  pD : RcDeref.Ptrs fp nD
  eD : nD.Rc_deref = ns.Rc_deref
  bM : RefCellBorrowMut.Body prog nM nodeFs 24 32
  pM : RefCellBorrowMut.Ptrs fp nM
  eM : nM.RefCell_borrow_mut = ns.RefCell_borrow_mut
  bX : RefMutDeref.Body prog nX nodeFs 24
  pX : RefMutDeref.Ptrs fp nX
  eX : nX.RefMut_deref_mut = ns.RefMut_deref_mut
  bY : RefMutDrop.Body prog nY
  pY : RefMutDrop.Ptrs fp nY
  eY : nY.ptr_drop_in_place = ns.ptr_drop_in_place_19
  bB : RefCellBorrow.Body prog nB nodeFs 24 32
  pB : RefCellBorrow.Ptrs fp nB
  eB : nB.RefCell_borrow = ns.RefCell_borrow
  bF : RefDeref.Body prog nF nodeFs 24
  pF : RefDeref.Ptrs fp nF
  eF : nF.Ref_deref = ns.Ref_deref
  bR : RefDrop.Body prog nR
  pR : RefDrop.Ptrs fp nR
  eR : nR.ptr_drop_in_place = ns.ptr_drop_in_place_23
  bZ : OptWeakClone.Body prog nZ nodeFs 24 32 48
  pZ : OptWeakClone.Ptrs fp nZ
  eZ : nZ.Option_clone = ns.Option_clone_22
  bH : OptWeakUnwrap.Body prog nH
  pH : OptWeakUnwrap.Ptrs fp nH
  eH : nH.Option_unwrap = ns.Option_unwrap_24
  bG : WeakUpgrade.Body prog nG nodeFs 24 32 48
  pG : WeakUpgrade.Ptrs fp nG
  eG : nG.Weak_upgrade = ns.Weak_upgrade
  bT : WeakDropOwned.Body prog nT nodeFs 24 32 48
  pT : WeakDropOwned.Ptrs fp nT
  eT : nT.ptr_drop_in_place = ns.ptr_drop_in_place_27

/-- **`insert_before(self, v)`**, `self` the cursor in the allocation `kx`, turns the memory `pre` into `post kh ah` and a new node `kh` at `ah`
with the counts `s` and `w` and the links `nx`, `pv`. -/
def InsTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Ins.Names)
    (kx : Nat) (ax : Int) (v : Int) (pre : List Allocation) (post : Nat → Int → List Allocation) (s w : Nat) (nx pv : Option (Nat × Int)) : Prop :=
  (∀ kh ah, (post kh ah).length = pre.length) ∧ ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      (pre ++ L).length = k → RetSlot (pre ++ L) r raddr 0 1 → pre.length ≤ r →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ BoxAddr ah 48 ∧
          CallExitH prog gp fp vp (post kh ah ++ L) r raddr 1 #[] [kh] (fun allocs => allocs[kh]? = some (node s w 0 v nx pv ah)) cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes v).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (Ins.Cursor_insert_before ns) 101 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

-- An allocation below the locals, as a summary's side condition states it.
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine getElem?_append_of_some ?_
      repeat (apply getElem?_set_of_ne_some (by omega))
      first
        | assumption
        | (rw [List.getElem?_set_self (by first | omega | (simp only [List.length_set]; omega))]
           (try rfl)
           done)))

/-- Lengths and offsets in the instances of the library's summaries. -/
macro "node_simp" "at" h:Lean.Parser.Tactic.locationHyp : tactic => `(tactic| simp only [List.length_append, Array.length_toList, u64Bytes_size,
  i64Bytes_length, lnk_length, List.length_nil, Nat.reduceAdd, Nat.reduceMod, Nat.cast_ofNat, Int.natCast_zero, Int.add_zero, Nat.zero_add, Nat.add_zero, List.append_assoc,
  List.nil_append, List.append_nil, Int.add_assoc, Int.reduceAdd, Option.map_some, optPtrBytes_some, ptrBytes_length, optPtrBytes_length] at $h)

/-- The bytes of a new node's value, literal for the validation of the value. -/
macro "node_lit" : tactic => `(tactic| simp only [i64Bytes, i64LE, lnk, optPtrBytes_none, optPtrBytes_some, ptrBytes, List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil,
  List.cons_append, List.nil_append, List.append_nil] at ⊢)

theorem box16 {a : Int} (h : LocalAddr a 8 16) {dl dr : Bytes} (e : dl.length + 8 + dr.length = 16) : BoxAddr a (dl.length + 8 + dr.length) := by
  obtain ⟨h1, h2, h3⟩ := h; rw [e]; exact ⟨h1, h2, by omega⟩

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

theorem links_ok {p : Option (Nat × Int)} (h : ∀ q ∈ p, BoxAddr q.2 48) : ∀ q ∈ p, 0 < q.2 ∧ q.2 < 18446744073709551616 := fun q hq => by
  obtain ⟨h1, h2, h3⟩ := h q hq; exact ⟨by omega, by omega⟩

/-- `RefCell::new(Node { data, next, prev })`. -/
theorem cell_new (nC : RefCellNew.Names) (bC : RefCellNew.Body prog nC nodeFs 24 32) (pC : RefCellNew.Ptrs fp nC) {v : Int} (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808)
    (nx pv : Option (Nat × Int)) (h : ∀ q ∈ nx, BoxAddr q.2 48) (h' : ∀ q ∈ pv, BoxAddr q.2 48) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 32 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 32 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 32 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 24 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes 0 ++ (i64Bytes v ++ (lnk nx ++ lnk pv))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes v ++ (lnk nx ++ lnk pv)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (refCellNewFrame nC nodeFs 24 32 k x0 x1 nb ub r raddr :: cf :: callers) out c) :=
  refCellNew_summary o prog gp fp vp nC nodeFs 24 32 bC pC rfl rfl (by decide) (by decide) _ (i64Bytes v ++ (lnk nx ++ lnk pv))
    (by simp [i64Bytes_length, lnk_length]) (typedBytes_node v hv.1 hv.2 nx pv (links_ok h) (links_ok h'))

/-- `Rc::new(RefCell::new(Node { data, next, prev }))`. -/
theorem node_new (nN : RcNew.Names) (bN : RcNew.Body prog nN nodeFs 24 32 48 48) (pN : RcNew.Ptrs fp nN)
    (hg : ∃ (ag : Int) (kg : Nat), List.lookup nN.BoxNewRcInner.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < 18446744073709551616)
    {v : Int} (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808)
    (nx pv : Option (Nat × Int)) (h : ∀ q ∈ nx, BoxAddr q.2 48) (h' : ∀ q ∈ pv, BoxAddr q.2 48) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 32 < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (BoxAddr ah 48 ∧ Fresh pre ah 48) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? = some (node 1 1 0 v nx pv ah)) cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes 0 ++ (i64Bytes v ++ (lnk nx ++ lnk pv))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rcNewFrame nN nodeFs 24 32 48 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨ag, kg, g1, g2, g3⟩ := hg
  have key := rcNew_summary o prog gp fp vp nN nodeFs 24 32 48 bN pN rfl rfl rfl (by decide) (by decide) ag kg g1 g2 g3 _ (i64Bytes v ++ (lnk nx ++ lnk pv))
    (by simp [i64Bytes_length, lnk_length]) (typedBytes_node v hv.1 hv.2 nx pv (links_ok h) (links_ok h'))
  exact key
end


/-! ## The list, node by node -/

/-- **A list of nodes in memory**: node `i` holds `xs[i]`, links to the nodes `i + 1` and `i - 1`, and counts the link to it,
the handles `ext`, and its successor's back link. -/
structure Dll (A : List Allocation) (ns : List (Nat × Int)) (xs : List Int) (ext : List Nat) : Prop where
  len : ns.length = xs.length
  nd : (ns.map (·.1)).Nodup
  at_ : ∀ i n, ns[i]? = some n → A[n.1]? = some (node ((if i = 0 then 0 else 1) + ext.count n.1) (if i + 1 < ns.length then 2 else 1) 0 (xs.getD i 0)
    ns[i + 1]? (if i = 0 then none else ns[i - 1]?) n.2) ∧ BoxAddr n.2 48

theorem Dll.inj {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) {i j : Nat} {m n : Nat × Int}
    (hi : ns[i]? = some m) (hj : ns[j]? = some n) (e : m.1 = n.1) : i = j := by
  have h1 : (ns.map (·.1))[i]? = some m.1 := by simp [hi]
  have h2 : (ns.map (·.1))[j]? = some m.1 := by simp [hj, e]
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  exact (List.Nodup.getElem_inj h.nd).mp (e1.trans e2.symm)

/-- **The list with a new node `n` before node `p`**, from what the memory `B` holds. -/
theorem Dll.insert {A B : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext ext' : List Nat} (h : Dll A ns xs ext) {p : Nat} {c n : Nat × Int} {v : Int}
    (hc : ns[p]? = some c) (hk : n.1 ∉ ns.map (·.1)) (bn : BoxAddr n.2 48)
    (hn : B[n.1]? = some (node ((if p = 0 then 0 else 1) + ext'.count n.1) 2 0 v (some c) (if p = 0 then none else ns[p - 1]?) n.2))
    (hB : B[c.1]? = some (node (1 + ext'.count c.1) (if p + 1 < ns.length then 2 else 1) 0 (xs.getD p 0) ns[p + 1]? (some n) c.2))
    (hq : ∀ q m, q + 1 = p → ns[q]? = some m → B[m.1]? = some (node ((if q = 0 then 0 else 1) + ext'.count m.1) 2 0 (xs.getD q 0) (some n) (if q = 0 then none else ns[q - 1]?) m.2))
    (ho : ∀ j m, ns[j]? = some m → j ≠ p → j + 1 ≠ p → B[m.1]? = A[m.1]? ∧ ext'.count m.1 = ext.count m.1) :
    Dll B (ns.take p ++ n :: ns.drop p) (xs.take p ++ v :: xs.drop p) ext' := by
  have hpl := (List.getElem?_eq_some_iff.mp hc).1
  have hxl := h.len
  have g : ∀ {α : Type} (l : List α) (a : α), p < l.length → ∀ i, (l.take p ++ a :: l.drop p)[i]? = if i < p then l[i]? else if i = p then some a else l[i - 1]? := by
    intro α l a hl i
    rw [List.getElem?_append]
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hl)]
    split
    · rw [List.getElem?_take_of_lt (by assumption)]
    · by_cases e : i = p
      · subst e; simp
      · obtain ⟨j, rfl⟩ : ∃ j, i = p + 1 + j := ⟨i - p - 1, by omega⟩
        rw [ite_eq_right e, show p + 1 + j - p = j + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop, show p + 1 + j - 1 = p + j by omega]
  have hl : (ns.take p ++ n :: ns.drop p).length = ns.length + 1 := by simp; omega
  refine ⟨by simp; omega, ?_, fun i m hi => ?_⟩
  · have := (List.nodup_cons.mpr ⟨hk, h.nd⟩)
    refine (List.Perm.nodup_iff ?_).mpr this
    rw [List.map_append, List.map_cons]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [← List.map_append, List.take_append_drop]
  · rw [hl]
    simp only [List.getD_eq_getElem?_getD, g ns n hpl, g xs v (by omega)] at hi hn hB hq ⊢
    by_cases h1 : i < p
    · rw [ite_eq_left h1] at hi
      obtain ⟨g1, g2⟩ := h.at_ i m hi
      refine ⟨?_, g2⟩
      by_cases h2 : i + 1 = p
      · rw [hq i m h2 hi]
        simp [h1, h2, show ¬ p < p by omega, show i - 1 < p by omega, show p < ns.length + 1 by omega]
      · obtain ⟨e1, e2⟩ := ho i m hi (by omega) h2
        rw [e1, g1, e2]
        simp [h1, show i + 1 < p by omega, show i - 1 < p by omega, show i + 1 < ns.length by omega, show i < ns.length by omega, List.getD_eq_getElem?_getD]
    · by_cases h2 : i = p
      · subst h2
        simp only [Nat.lt_irrefl, ite_false, ite_true, Option.some.injEq] at hi
        subst hi
        refine ⟨?_, bn⟩
        rw [hn]
        have h3 : ¬ i + 1 < i := by omega
        by_cases h0 : i = 0
        · subst h0; simp [hpl, (List.getElem?_eq_some_iff.mp hc).2]
        · simp [h3, h0, hpl, (List.getElem?_eq_some_iff.mp hc).2, show i - 1 < i by omega]
      · simp only [h1, h2, ite_false] at hi
        by_cases h3 : i = p + 1
        · subst h3
          rw [Nat.add_sub_cancel, hc] at hi
          obtain rfl := Option.some.inj hi
          refine ⟨?_, (h.at_ p c hc).2⟩
          rw [hB]
          simp [show ¬ p + 1 < p by omega, show ¬ p + 1 + 1 < p by omega, show p + 1 + 1 ≠ p by omega]
        · obtain ⟨g1, g2⟩ := h.at_ (i - 1) m hi
          obtain ⟨e1, e2⟩ := ho (i - 1) m hi (by omega) (by omega)
          refine ⟨?_, g2⟩
          rw [e1, g1, e2]
          simp [h1, h2, show ¬ i + 1 < p by omega, show i + 1 ≠ p by omega, show i - 1 ≠ 0 by omega, show i ≠ 0 by omega, show ¬ i - 1 < p by omega, show i - 1 ≠ p by omega,
            show i - 1 + 1 = i by omega, show i - 1 + 1 < ns.length ↔ i + 1 < ns.length + 1 by omega, List.getD_eq_getElem?_getD]

/-! ## In the predicates of `Proof/LayoutRc.lean` -/

abbrev cfg : RcCfg := ⟨48, 24, 8, 32, some 40⟩

theorem at8_split {d : Bytes} (h : d.length = 48) :
    d = at8 d 0 ++ (at8 d 8 ++ (at8 d 16 ++ (at8 d 24 ++ (at8 d 32 ++ at8 d 40)))) := by
  have e : ∀ n, d.drop n = at8 d n ++ d.drop (n + 8) := fun n => by rw [at8, ← List.drop_drop, List.take_append_drop]
  have e0 : d = d.drop 0 := rfl
  rw [e, e, e, e, e, e] at e0
  rw [List.drop_of_length_le (by omega), List.append_nil] at e0
  exact e0

theorem at8_zero {a b : Bytes} (h : a.length = 8) : at8 (a ++ b) 0 = a := by simp [at8, ← h]

theorem at8_add {a b : Bytes} (h : a.length = 8) (n : Nat) : at8 (a ++ b) (n + 8) = at8 b n := by
  rw [at8, Nat.add_comm, ← List.drop_drop, List.drop_left' h]; rfl

theorem at8_all {a : Bytes} (h : a.length = 8) : at8 a 0 = a := by simp [at8, ← h]

theorem rcNode_iff {A : List Allocation} {k : Nat} {a : Int} {s : RcState} {x : Int} {nx pv : Option (Nat × Int)} {ids : List Nat} :
    RcNode cfg (Rep.int ⟨.Signed, 8⟩) A k a s x nx pv ids ↔
      ids = [] ∧ I64 x ∧ A[k]? = some (node s.strong s.weak s.flag x nx pv a) ∧ BoxAddr a 48 := by
  constructor
  · rintro ⟨d, h0, h1, h2, h3, h4, h5, ⟨rfl, h6⟩, h7, h8⟩
    have hx := encodeInt_i64_inv h6
    have h6 := Except.ok.inj (h6.symm.trans (encodeInt_i64 hx))
    refine ⟨rfl, hx, ?_, h1⟩
    rw [h0, at8_split h2, h3, h4, h5, show at8 d 24 = i64Bytes x from h6, show at8 d 32 = optPtrBytes nx from h7, show at8 d 40 = optPtrBytes pv from h8 40 rfl]
    rfl
  · rintro ⟨rfl, hx, h0, h1⟩
    have hu : ∀ n : Int, (u64Bytes n).toList.length = 8 := fun n => by simp [u64Bytes_size]
    have hi : ∀ n : Int, (i64Bytes n).length = 8 := i64Bytes_length
    refine ⟨_, h0, h1, nodeB_length .., at8_zero (hu _), ?_, ?_, ⟨rfl, ?_⟩, ?_, ?_⟩
    · exact (at8_add (hu _) 0).trans (at8_zero (hu _))
    · exact (at8_add (hu _) 8).trans ((at8_add (hu _) 0).trans (at8_zero (hi _)))
    · refine (encodeInt_i64 hx).trans (congrArg Except.ok (Eq.symm ?_))
      exact (at8_add (hu _) 16).trans ((at8_add (hu _) 8).trans ((at8_add (hi _) 0).trans (at8_zero (hi _))))
    · exact (at8_add (hu _) 24).trans ((at8_add (hu _) 16).trans ((at8_add (hi _) 8).trans ((at8_add (hi _) 0).trans (at8_zero (lnk_length _)))))
    · intro o ho
      obtain rfl := Option.some.inj ho
      exact (at8_add (hu _) 32).trans ((at8_add (hu _) 24).trans ((at8_add (hi _) 16).trans ((at8_add (hi _) 8).trans ((at8_add (lnk_length _) 0).trans (at8_all (lnk_length _))))))

/-- A segment, node by node. -/
theorem seg_iff {A : List Allocation} {st : Nat → RcState} : ∀ {ns : List (Nat × Int)} {xs : List Int} {pv : Option (Nat × Int)} {ids : List Nat},
    Seg cfg (Rep.int ⟨.Signed, 8⟩) A st pv ns xs none ids ↔ ns.length = xs.length ∧ ids = ns.map (·.1) ∧
      ∀ i n, ns[i]? = some n → I64 (xs.getD i 0) ∧ A[n.1]? = some (node (st n.1).strong (st n.1).weak (st n.1).flag (xs.getD i 0) ns[i + 1]? (if i = 0 then pv else ns[i - 1]?) n.2) ∧ BoxAddr n.2 48
  | [], [], _, _ => by simp [Seg]
  | [], _ :: _, _, _ => by simp [Seg]
  | _ :: _, [], _, _ => by simp [Seg]
  | (k, a) :: ns, x :: xs, pv, ids => by
    simp only [Seg, rcNode_iff, seg_iff (ns := ns)]
    have hh : headOr ns none = ns[0]? := by cases ns <;> rfl
    constructor
    · rintro ⟨i₀, i₁, rfl, ⟨rfl, hx, h0, h1⟩, h2, rfl, h3⟩
      refine ⟨by simp [h2], by simp, fun i n hn => ?_⟩
      cases i with
      | zero => obtain rfl : (k, a) = n := by simpa using hn
                exact ⟨hx, by rw [hh] at h0; simpa using h0, h1⟩
      | succ i =>
        have := h3 i n (by simpa using hn)
        cases i with
        | zero => simpa using this
        | succ i => simpa using this
    · rintro ⟨h2, rfl, h3⟩
      refine ⟨[], ns.map (·.1), by simp, ⟨rfl, ?_⟩, by simpa using h2, rfl, fun i n hn => ?_⟩
      · have := h3 0 (k, a) rfl
        rw [hh]; simpa using this
      · have := h3 (i + 1) n (by simpa using hn)
        cases i with
        | zero => simpa using this
        | succ i => simpa using this

theorem dll_of_chain {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext ids : List Nat}
    (h : RcChainAt cfg (Rep.int ⟨.Signed, 8⟩) A false ns xs ext ids) : Dll A ns xs ext ∧ ids = ns.map (·.1) := by
  obtain ⟨st, hnd, hs, hc⟩ := h
  obtain ⟨h1, h0, h2⟩ := seg_iff.mp hs
  refine ⟨⟨h1, hnd, fun i n hn => ?_⟩, h0⟩
  obtain ⟨-, h3, h4⟩ := h2 i n hn
  refine ⟨?_, h4⟩
  have e := hc n (List.mem_of_getElem? hn)
  rw [show (if false = true then ns.getLast? else none) = none from rfl, show (if false = true then ns.head? else none) = none from rfl,
    List.count_append, count_linkTargets_none hnd hn, count_prevTargets rfl hnd hn] at e
  rw [h3, e]
  simp only [Bool.false_eq_true, ite_false]
  congr 2
  split <;> rfl

theorem chain_of_dll {A : List Allocation} {ns : List (Nat × Int)} {xs : List Int} {ext : List Nat} (h : Dll A ns xs ext) (hx : ∀ i ∈ xs, I64 i) :
    RcChainAt cfg (Rep.int ⟨.Signed, 8⟩) A false ns xs ext (ns.map (·.1)) := by
  refine ⟨fun k => ⟨(linkTargets ns none ++ ext).count k, (prevTargets cfg ns none).count k + 1, 0⟩, h.nd, seg_iff.mpr ⟨h.len, rfl, fun i n hn => ?_⟩, fun n _ => rfl⟩
  obtain ⟨h3, h4⟩ := h.at_ i n hn
  have hl := (List.getElem?_eq_some_iff.mp hn).1
  refine ⟨hx _ ?_, ?_, h4⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← h.len]; exact hl)]
    exact List.getElem_mem _
  · rw [h3]
    simp only [Bool.false_eq_true, ite_false]
    rw [List.count_append, count_linkTargets_none h.nd hn, count_prevTargets rfl h.nd hn]
    congr 2
    split <;> rfl
end MiniRust.VGTest.SV0004
