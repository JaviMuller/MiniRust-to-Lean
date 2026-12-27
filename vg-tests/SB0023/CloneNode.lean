import SB0023.Base

/-!
# SB-0023: `<Tree as Clone>::clone`, one node

The derived `clone` calls `usize::clone`, `i64::clone` and `Vec::<Tree>::clone` on the fields. Given the clone of the children
(`RefCloneTo` of the forest), it returns a new representation of the same tree.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

minirust_generic_library TreeClone from "program.json" fn 82 leaving 14, 123, 124

set_option hygiene false in
/-- Side conditions of the calls: the caller's value under the function's own locals, and its footprint below them. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | (refine hvA _ ?_
         intro i hi
         minirust_lookup
         done)
      | exact fun h => absurd (hidk _ h) (by (try simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]); omega)
      | (unfold RetSlot; minirust_lookup; (try rfl); done))

/-- The exit's bytes, written differently. -/
theorem exit_bytes {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {al : Nat}
    {b b' : Array (AbstractByte BasicProvenance)} {ids : List Nat} {post : List Allocation → Prop}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : CallExitH prog gp fp vp pre r raddr al b ids post cf callers nb out m) (e : b = b') :
    CallExitH prog gp fp vp pre r raddr al b' ids post cf callers nb out m := e ▸ h

/-- **`<Tree as Clone>::clone`** of one node, given the clone of its children. -/
theorem treeClone_node (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : TreeClone.Names) (hb : TreeClone.Body prog ns) (hp : TreeClone.Ptrs fp ns) (rk : Nat) (x : Int) (ts : List Tr)
    (hcu : (rk : Int) < 18446744073709551616 → RefCallTo o prog gp fp vp ns.impls_clone 8 8 u64Ty 8 8 (u64Bytes rk).toList (u64Bytes rk).toList)
    (hci : I64 x → RefCallTo o prog gp fp vp ns.impls_clone_124 8 8 i64Ty 8 8 (i64Bytes x) (i64Bytes x))
    (hcv : RefCloneTo o prog gp fp vp ns.Vec_clone vecTy 24 8 forestR ts) :
    RefCloneTo o prog gp fp vp ns.Tree_clone treeTy 40 8 trR (.node rk x ts) := by
  refine ⟨hp.Tree_clone, TreeClone.Tree_clone ns, _, _, _, rfl, hb.Tree_clone, ?_⟩
  intro pre k rr raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl pl dr ids hk hslot hr h0 h1 hX hax0 hax hkr hrp hpl hrid
  subst hk
  have hidk : ∀ i ∈ ids, i < pre.length := trR_good.bound _ _ _ _ hrp
  obtain ⟨vb, rfl, hvl, hv, hrk, hx⟩ := trR_node.mp hrp
  clear hrp hpl
  obtain ⟨⟨pu, hpu⟩, _, lsu, blu, stu, rfl, hfu, hcu⟩ := hcu hrk
  obtain ⟨⟨pi, hpi⟩, _, lsi, bli, sti, rfl, hfi, hci⟩ := hci hx
  obtain ⟨⟨pv, hpv⟩, _, lsv, blv, stv, rfl, hfv, hcv⟩ := hcv
  have eu : (u64Bytes rk).toList.length = 8 := by simp [u64Bytes]
  have ei : (i64Bytes x).length = 8 := i64Bytes_length x
  -- the caller's bytes once as an opaque array, with the three fields as its parts
  obtain ⟨D, hD⟩ : ∃ D, D = (dl ++ (vb ++ ((u64Bytes rk).toList ++ i64Bytes x)) ++ dr).toArray := ⟨_, rfl⟩
  rw [← hD] at hX
  have d1 : ((dl ++ vb) ++ (u64Bytes rk).toList ++ (i64Bytes x ++ dr)).toArray = D := by rw [hD]; simp only [List.append_assoc]
  have d2 : ((dl ++ (vb ++ (u64Bytes rk).toList)) ++ i64Bytes x ++ dr).toArray = D := by rw [hD]; simp only [List.append_assoc]
  have d3 : (dl ++ vb ++ ((u64Bytes rk).toList ++ (i64Bytes x ++ dr))).toArray = D := by rw [hD]; simp only [List.append_assoc]
  have hDs : D.size = dl.length + 40 + dr.length := by
    rw [hD]; simp only [List.size_toArray, List.length_append]; omega
  have hDl : D.toList.length = dl.length + 40 + dr.length := by rw [Array.length_toList]; exact hDs
  have hlen : (vb ++ ((u64Bytes rk).toList ++ i64Bytes x)).length = 40 := by simp only [List.length_append]; omega
  rw [hlen] at hax
  clear hD hlen
  obtain ⟨hx1, hx2, hx3⟩ := hax
  have l1 : (dl ++ vb).length = dl.length + 24 := by rw [List.length_append, hvl]
  have l2 : (dl ++ (vb ++ (u64Bytes rk).toList)).length = dl.length + 32 := by simp only [List.length_append]; omega
  have hU := fun pre k r raddr x0 x1 acc cf callers nb ub c out e1 e2 e3 e4 e5 e6 e9 =>
    hcu pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd (dl ++ vb) (i64Bytes x ++ dr) e1 e2 e3 e4 e5 e6
      (by rw [l1]; omega) ⟨by omega, by omega, by simp only [List.length_append]; omega⟩ e9
  have hI := fun pre k r raddr x0 x1 acc cf callers nb ub c out e1 e2 e3 e4 e5 e6 e9 =>
    hci pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd (dl ++ (vb ++ (u64Bytes rk).toList)) dr e1 e2 e3 e4 e5 e6
      (by rw [l2]; omega) ⟨by omega, by omega, by simp only [List.length_append]; omega⟩ e9
  have hV := fun pre k r raddr x0 x1 acc cf callers nb ub c out e1 e2 e3 e4 e5 e6 e9 e10 e11 =>
    hcv pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd dl vb ((u64Bytes rk).toList ++ (i64Bytes x ++ dr)) ids e1 e2 e3 e4 e5 e6
      hax0 ⟨by omega, by omega, by simp only [List.length_append]; omega⟩ e9 e10 hvl e11
  clear hcu hci hcv
  simp only [d1, l1, Nat.cast_add, Nat.cast_ofNat, ← Int.add_assoc] at hU
  simp only [d2, l2, Nat.cast_add, Nat.cast_ofNat, ← Int.add_assoc] at hI
  simp only [d3] at hV
  have hvA : ∀ L : List Allocation, (∀ i < pre.length, L[i]? = pre[i]?) → forestR L ts ids vb := fun L h =>
    forestR_good.local_ pre L ts ids vb (fun i hi => h i (hidk i hi)) hv
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hrl, hR, hR'⟩ := hslot.elim40
  simp only [FnIn, FnAt, Map.get?] at hpu hfu hpi hfi hpv hfv
  minirust_open hb hp
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 hU entering 2
  clear hU
  simp only [soloMachine, u64Bytes, List.toList_toArray] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 hI entering 2
  clear hI
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call_h hV entering 2
  clear hV
  obtain ⟨ids', res, hge, hnd', hrl', junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  have hbd := forestR_good.bound _ _ _ _ hpost
  obtain ⟨cap', q', hres, hc1, hc2, hc3, hc4⟩ := forestR_hdr hpost
  simp only [hres] at ⊢
  have hx' := hx
  simp only [I64] at hx'
  obtain ⟨hx1', hx2'⟩ := hx'
  rcases q' with _ | ⟨kq, aq⟩ <;>
  · simp only [vecAddr] at hc3 hc4
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_store
    minirust_run 40
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨ids', res ++ ((u64Bytes rk).toList ++ i64Bytes x), ?_, hnd', ?_, ?_⟩
    rotate_left 2
    · refine exit_bytes ⟨_, _, _, ?_, trR_node.mpr ⟨res, rfl, hrl', ?_, hrk, hx⟩, rfl⟩ ?_
      · simp only [List.length_append, List.length_cons, List.length_nil] at hcj ⊢
        minirust_call_junk hcj
      · refine forestR_good.local_ _ _ _ _ _ (fun i hi => ?_) hpost
        have h1 := hge i hi
        have h2 := hbd i hi
        simp only [List.length_append, List.length_cons, List.length_set, List.length_nil] at h1 h2
        minirust_lookup
        first | done | (congr 1; omega)
      · rw [hres]
        simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.toList_toArray, List.cons_append, List.nil_append]
        minirust_bytes_eq
    · intro i hi
      have := hge i hi
      omega
    · simp only [List.length_append, hrl', eu, ei]

end MiniRust.VGTest.SB0023
