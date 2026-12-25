import MiniRustTools.Types.Literals
import MiniRustStd.Str.WindowsDefs
import MiniRustTools.Calls.Walk

/-!
# The search for a needle: the end of the haystack

Fewer bytes are left than the needle has.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Library.Rules.SliceHas

/-- The loop's exit: fewer bytes are left than the needle has. -/
theorem winLoop_short (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WinLoop.Names) (hb : WinLoop.Body prog ns) (hp : WinLoop.Ptrs fp ns)
    (r : Nat) (raddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int)
    (hr : LocalAddr raddr 1 1) (hx0 : LocalAddr x0 1 1) (hx1 : LocalAddr x1 8 8) (hx2 : LocalAddr x2 1 0) (hx3 : LocalAddr x3 8 8) (ha6 : LocalAddr a6 1 0)
    (ha9 : LocalAddr a9 8 8) (ha18 : LocalAddr a18 8 8) (ha20 : LocalAddr a20 1 0) (ha23 : LocalAddr a23 1 0) (ha25 : LocalAddr a25 1 0) (ha27 : LocalAddr a27 1 1)
    (ha4 : LocalAddr a4 1 0) (ha5 : LocalAddr a5 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (kx : Nat) (ax : Int) (hax : LocalAddr ax 8 24) (ke : Nat) (ae : Int) (hae : LocalAddr ae 8 16) (kn : Nat) (pn : Int) (nd : List UInt8) (hnd : 0 < nd.length)
    (kh : Nat) (ah : Int) (alh : Align) (kdh : AllocationKind) (dl dr : Bytes) (Hl : Nat) (hah : LocalAddr ah 1 (dl.length + Hl + dr.length)) (hHl : Hl < 9223372036854775808)
    (hxr : kx ≠ r) (hhr : kh ≠ r) (her : ke ≠ r) (hnr : kn ≠ r) (hxh : kx ≠ kh) (hxe : kx ≠ ke) (hxn : kx ≠ kn) :
    ∀ (ht hl : List UInt8) (pre : List Allocation) (p : Int) (d9 d18 : Array (AbstractByte BasicProvenance)) (J : List Allocation) (accs : List Access) (c : Nat),
      RetSlot pre r raddr 1 1 → hl.length + ht.length = Hl → p = ah + dl.length + hl.length →
      pre[kx]? = some ⟨(winBytes kh p ht.length nd.length).toArray, ax, 8, .Stack, true, ()⟩ →
      pre[ke]? = some ⟨(ptrBytes kn pn ++ (u64Bytes nd.length).toList).toArray, ae, 8, .Stack, true, ()⟩ →
      pre[kh]? = some ⟨(dl ++ strBytes (hl ++ ht) ++ dr).toArray, ah, alh, kdh, true, ()⟩ →
      SliceHas 1 1 pre nd.length nd (some (kn, pn)) →
      d9.size = 8 → d18.size = 8 → (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) →
      ht.length < nd.length →
      ReachesF o (callers.length + 2)
        (CallExit prog gp fp vp (pre.set kx ⟨(winBytes kh (p + winUsed nd ht) (ht.length - winUsed nd ht : Nat) nd.length).toArray, ax, 8, .Stack, true, ()⟩)
          r raddr 1 #[.Init (if hasSub nd ht then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ winLocals kx ax ke ae x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 d9 d18 J) accs
          (winFrame ns pre.length r raddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub :: cf :: callers) out c) := by
  intro ht hl pre p d9 d18 J accs c hslot hlen hpp hW hE hH hN s9 s18 hj hs
  rw [hasSub_short hs, winUsed_short hs, Nat.sub_zero, List.set_of_getElem?_eq (by simpa using hW)]
  simp only [Bool.false_eq_true, if_false]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ := Bytes.eightArray s9
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := Bytes.eightArray s18
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have hkx := List.lt_length_of_getElem?_some hW
  have hs' : (ht.length : Int) < nd.length := by omega
  have hm : (ht.length : Int) < 9223372036854775808 := by omega
  have hm' : (nd.length : Int) < 9223372036854775808 := by have := hN.ref.count (by decide); omega
  have hp0 : 0 < p := by have := hah.2.1; omega
  have hp1 : p + ht.length < 18446744073709551616 := by have := hah.2.2; omega
  have hsb : (strBytes (hl ++ ht)).length = hl.length + ht.length := by simp [strBytes]
  subst hpp
  simp only [winBytes, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hW hE
  minirust_facts
  simp only [winFrame, winLocals, winBytes, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24
  all_goals minirust_return_junk

#print axioms winLoop_short

end MiniRust.Library
