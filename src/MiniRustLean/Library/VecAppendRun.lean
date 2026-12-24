import MiniRustLean.Library.BundlesExtend
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Library.VecExtendGrow
import MiniRustLean.Library.CopyFromSlice
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.ClosureCall
import MiniRustLean.Library.Slices
import MiniRustLean.Proof.HeapRun
import MiniRustLean.Library.VecAppend
import MiniRustLean.Library.VecAppendGrow

/-!
# `Vec::append_elements` as a `HeapRun`

The three summaries in the one form `spec_extend` and `extend` pass on, and the memories they leave (`appendSpare`, `appendGrow`).
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- The memory after `append_elements` of `n > 0` elements with room for them (`appendElements_summary`). -/
def appendSpare (sz al : Nat) (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (kb : Nat) (ab : Int) (cap len n : Nat)
    (d s : Bytes) : List Allocation :=
  (pre.set kb ⟨(d.take (sz * len) ++ (s ++ d.drop (sz * len + sz * n))).toArray, ab, al, .Heap, true, ()⟩).set kx
    ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) (len + n : Nat) ++ dr).toArray, ax, 8, kd, true, ()⟩

/-- The memory after `append_elements` that moved the elements to a new buffer `kn` at `an` (`appendElements_grow_summary`): the old buffer freed, the
header new. -/
def appendGrow (sz al : Nat) (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap len n : Nat)
    (d : Bytes) (kn : Nat) (an : Int) : List Allocation :=
  (vecFree pre al p d).set kx ⟨(dl ++ vecHdr (growCap sz cap (len + n)) (ptrBytes kn an) (len + n) ++ dr).toArray, ax, 8, kd, true, ()⟩

/-- The new buffer of `appendGrow`: the `len` old elements, the `n` new ones `s`, the rest. -/
def growBuf (sz al cap len n : Nat) (d s : Bytes) (an : Int) : Allocation :=
  ⟨(d.take (sz * len) ++ (s ++ (d ++ List.replicate ((sz * growCap sz cap (len + n)).toNat - d.length)
    (AbstractByte.Uninit : AbstractByte BasicProvenance)).drop (sz * len + sz * n))).toArray, an, al, .Heap, true, ()⟩

/-- `append_elements` of no elements. -/
theorem appendElements_zeroRun (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AppendElements.Names) (sz al : Nat) (M M2 : Int) (hb : AppendElements.Body prog ns M sz al M2) (hp : AppendElements.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (len : Nat) (hlM : (len : Int) ≤ M)
    (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (p : Option (Nat × Int)) (cap : Nat) (q : Option (Nat × Int))
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length))
    (hp0 : 0 < vecAddr al p) (hp1 : vecAddr al p < 18446744073709551616) (hq0 : 0 < vecAddr al q) (hq1 : vecAddr al q < 18446744073709551616)
    (hc2 : (cap : Int) ≤ 9223372036854775807) (hle : len ≤ cap) :
    HeapRun o prog gp fp vp (AppendElements.Vec_append_elements ns M sz al M2) 10 16 (ptrBytes kx (ax + dl.length)) (vecPtr al q ++ (u64Bytes (0 : Nat)).toList) [kx] pre (fun _ : Unit => True) (fun _ => pre) (fun _ => []) := by
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrt hslot hr h0 h1 h2
  exact (appendElements_zero o prog gp fp vp ns sz al M M2 hb hp hsz hsz2 hal hsa len hlM (pre ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap q
    hk hslot hr h0 h1 h2 ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hX).1).trans hX) hdl hax (by simpa [eq_comm] using hrt) hp0 hp1 hq0 hq1 hc2 hle).mono
    (fun m hm => ⟨(), trivial, fun _ h => absurd h List.not_mem_nil, hm.exitH⟩) (fun _ _ h => h)

/-- `append_elements` with spare capacity. -/
theorem appendElements_spareRun (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AppendElements.Names) (sz al : Nat) (M M2 : Int) (hb : AppendElements.Body prog ns M sz al M2) (hp : AppendElements.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (len n : Nat) (hn : 0 < n) (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2)
    (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (cap : Nat) (d : Bytes)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length))
    (hxb : kx ≠ kb) (hB : VecBuf sz al pre cap (some (kb, ab)) d) (hnc : len + n ≤ cap)
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (ps : Int) (hS : pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩)
    (hps : ps = sa + a) (hsl : a + sz * n ≤ ds.length) (hsm : ps % al = 0) (hsa2 : LocalAddr sa 1 ds.length) (hsx : ks ≠ kx)
    (hsb : ks ≠ kb) (hov : ab + sz * len + sz * n ≤ ps ∨ ps + sz * n ≤ ab + sz * len) :
    HeapRun o prog gp fp vp (AppendElements.Vec_append_elements ns M sz al M2) 10 16 (ptrBytes kx (ax + dl.length)) (ptrBytes ks ps ++ (u64Bytes n).toList) [kx, kb, ks] pre (fun _ : Unit => True) (fun _ => appendSpare sz al pre kx ax kd dl dr kb ab cap len n d ((ds.drop a).take (sz * n))) (fun _ => []) := by
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrt hslot hr h0 h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrt
  have hkx := (List.getElem?_eq_some_iff.mp hX).1
  have hkb := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have hB' : VecBuf sz al (pre ++ L) cap (some (kb, ab)) d := ⟨hB.1, hB.2.1, ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hB.2.2.1).1).trans hB.2.2.1), hB.2.2.2⟩
  have := appendElements_summary o prog gp fp vp ns sz al M M2 hb hp hsz hsz2 hal hsa len n hn hlM hnM (pre ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr
    kb ab cap d ks sa als kks ds a ps hk hslot hr h0 h1 h2 ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hX).1).trans hX) hdl hax (Ne.symm hrt.1) hxb hB' hnc ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hS).1).trans hS) hps hsl hsm hsa2 hsx (Ne.symm hrt.2.2) hsb hov
  rw [List.set_append_left _ _ hkb, List.set_append_left _ _ (by simpa using hkx)] at this
  exact this.mono
    (fun m hm => ⟨(), trivial, fun _ h => absurd h List.not_mem_nil, hm.exitH⟩) (fun _ _ h => h)

/-- `append_elements` into a new buffer. -/
theorem appendElements_growRun (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AppendElements.Names) (sz al : Nat) (M M2 : Int) (hb : AppendElements.Body prog ns M sz al M2) (hp : AppendElements.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (len n : Nat) (hn : 0 < n) (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2)
    (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (p : Option (Nat × Int)) (cap : Nat) (d : Bytes)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length))
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (ps : Int) (hS : pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩)
    (hps : ps = sa + a) (hsl : a + sz * n ≤ ds.length) (hsm : ps % al = 0) (hsa2 : LocalAddr sa 1 ds.length) (hsx : ks ≠ kx)
    (hxb : ∀ kb ab, p = some (kb, ab) → kx ≠ kb ∧ ks ≠ kb) (hB : VecBuf sz al pre cap p d) (hlc : len ≤ cap) (hlt : cap < len + n)
    (hsg : sz * growCap sz cap (len + n) ≤ 9223372036854775800)
    :
    HeapRun o prog gp fp vp (AppendElements.Vec_append_elements ns M sz al M2) 10 16 (ptrBytes kx (ax + dl.length)) (ptrBytes ks ps ++ (u64Bytes n).toList) ([kx, ks] ++ (p.map (·.1)).toList) pre (fun i : Nat × Int => i.2 % al = 0 ∧ 0 < i.2 ∧
        i.2 + sz * growCap sz cap (len + n) < 18446744073709551616 ∧ Fresh pre i.2 (sz * growCap sz cap (len + n))) (fun i => appendGrow sz al pre kx ax kd dl dr p cap len n d i.1 i.2) (fun i => [(i.1, growBuf sz al cap len n d ((ds.drop a).take (sz * n)) i.2)]) := by
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrt hslot hr h0 h1 h2
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrt
  have hkx := (List.getElem?_eq_some_iff.mp hX).1
  have hB' : VecBuf sz al (pre ++ L) cap p d := by
    rcases p with _ | ⟨kb, ab⟩
    · exact hB
    · exact ⟨hB.1, hB.2.1, ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hB.2.2.1).1).trans hB.2.2.1), hB.2.2.2⟩
  have := appendElements_grow_summary o prog gp fp vp ns sz al M M2 hb hp hsz hsz2 hal hsa len n hn hlM hnM (pre ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr
    p cap d ks sa als kks ds a ps hk hslot hr h0 h1 h2 ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hX).1).trans hX) hdl hax (Ne.symm hrt.1.1) hxb hB' hlc hlt hsg ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hS).1).trans hS) hps hsl hsm hsa2 hsx (Ne.symm hrt.1.2)
  simp only [vecFree_append hB.lt_length] at this
  refine this.mono ?_ (fun _ _ h => h)
  rintro m ⟨kn, an, hkn, ⟨g1, g2, g3, g4⟩, h⟩
  rw [List.set_append_left _ _ (by rw [vecFree_length]; exact hkx)] at h
  obtain ⟨junk, accs, chs, hcj, hpost, rfl⟩ := h
  refine ⟨(kn, an), ⟨g1, g2, g3, g4.of_append⟩, by simpa using hkn, junk, accs, chs, hcj, ?_, rfl⟩
  intro x hx
  obtain rfl : x = _ := List.mem_singleton.mp hx
  exact hpost

theorem appendSpare_touches {sz al : Nat} {pre : List Allocation} {kx : Nat} {ax : Int} {kd : AllocationKind} {dl dr : Bytes} {kb : Nat} {ab : Int}
    {cap len n : Nat} {d s : Bytes} (ks : Nat) (hkx : kx < pre.length) (hkb : kb < pre.length) (hks : ks < pre.length) :
    Touches [kx, kb, ks] pre (fun _ : Unit => True) (fun _ => appendSpare sz al pre kx ax kd dl dr kb ab cap len n d s) := by
  refine ⟨by simp [hkx, hkb, hks], fun _ _ => ⟨by simp [appendSpare], fun j hj => ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  unfold appendSpare
  rw [List.getElem?_set_ne (Ne.symm hj.1), List.getElem?_set_ne (Ne.symm hj.2.1)]

theorem appendGrow_touches {sz al : Nat} {pre : List Allocation} {kx : Nat} {ax : Int} {kd : AllocationKind} {dl dr : Bytes} {p : Option (Nat × Int)}
    {cap len n : Nat} {d : Bytes} {G : Nat × Int → Prop} (ks : Nat) (hkx : kx < pre.length) (hks : ks < pre.length) (hp : ∀ kb ab, p = some (kb, ab) → kb < pre.length) :
    Touches ([kx, ks] ++ (p.map (·.1)).toList) pre G (fun i => appendGrow sz al pre kx ax kd dl dr p cap len n d i.1 i.2) := by
  refine ⟨?_, fun i _ => ⟨by simp [appendGrow], fun j hj => ?_⟩⟩
  · rcases p with _ | ⟨kb, ab⟩
    · simp [hkx, hks]
    · simp [hkx, hks, hp kb ab rfl]
  · unfold appendGrow
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [List.getElem?_set_ne (Ne.symm hj.1.1), vecFree_get]
    rintro kb ab rfl rfl
    simp at hj

end MiniRust.Library
