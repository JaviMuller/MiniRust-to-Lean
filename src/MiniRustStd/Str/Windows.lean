import MiniRustStd.Str.WindowsLoop

/-!
# The search for a needle: `windows(n).try_fold(..)`

The call as a whole.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Library.Rules.SliceHas

/-- **`windows(n).try_fold((), any::check(|w| w == needle))`** over the windows of a haystack: `Break` when one of them is the needle. -/
theorem winTryFold_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WinLoop.Names) (hb : WinLoop.Body prog ns) (hp : WinLoop.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (ke : Nat) (ae : Int) (kn : Nat) (pn : Int) (nd : List UInt8)
      (kh : Nat) (ah p : Int) (alh : Align) (kdh : AllocationKind) (dl dr : Bytes) (hs : List UInt8),
      pre.length = k →
      RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 1 0 → LocalAddr x3 8 8 →
      0 < nd.length → LocalAddr ax 8 24 → LocalAddr ae 8 16 → p = ah + dl.length →
      pre[kx]? = some ⟨(winBytes kh p hs.length nd.length).toArray, ax, 8, .Stack, true, ()⟩ →
      pre[ke]? = some ⟨(ptrBytes kn pn ++ (u64Bytes nd.length).toList).toArray, ae, 8, .Stack, true, ()⟩ →
      pre[kh]? = some ⟨(dl ++ strBytes hs ++ dr).toArray, ah, alh, kdh, true, ()⟩ →
      LocalAddr ah 1 (dl.length + hs.length + dr.length) → hs.length < 9223372036854775808 →
      SliceHas 1 1 pre nd.length nd (some (kn, pn)) →
      kx ≠ r → kh ≠ r → ke ≠ r → kn ≠ r → kx ≠ kh → kx ≠ ke → kx ≠ kn →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(winBytes kh (p + winUsed nd hs) (hs.length - winUsed nd hs : Nat) nd.length).toArray, ax, 8, .Stack, true, ()⟩)
          r raddr 1 #[.Init (if hasSub nd hs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩, ⟨(ptrBytes ke ae).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := WinLoop.Windows_try_fold ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax ke ae kn pn nd kh ah p alh kdh dl dr hs hk hslot hr h0 h1 h2 h3 hnd hax hae hpp hW hE hH hah hHl hN hxr hhr her hnr hxh hxe hxn
  subst hk
  have hb0 := hb
  have hp0 := hp
  have hslot0 := hslot
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have key := winLoop o prog gp fp vp ns hb0 hp0 r raddr x0 x1 x2 x3
  have keep : Unit → _ := fun _ => And.intro hW (And.intro hE (And.intro hH hN))
  simp only [winBytes, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hW hE
  minirust_facts
  simp only [winBytes, soloMachine, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
  minirust_steps_to_block 1 0
  obtain ⟨hW, hE, hH, hN⟩ := keep ()
  rw [hpp] at hW
  have h := fun a6 a9 a18 a20 a23 a25 a27 a4 a5 ha6 ha9 ha18 ha20 ha23 ha25 ha27 ha4 ha5 acc' c' => key a6 a9 a18 a20 a23 a25 a27 a4 a5 hr h0 h1 h2 h3 ha6 ha9 ha18 ha20 ha23 ha25 ha27 ha4 ha5
    cf callers nb ub out kx ax hax ke ae hae kn pn nd hnd
    kh ah alh kdh dl dr hs.length hah hHl hxr hhr her hnr hxh hxe hxn hs [] pre _ (Array.replicate 8 .Uninit) (Array.replicate 8 .Uninit) [] acc' c' hslot0
    (by simp) (by simp) hW hE hH hN (by simp) (by simp) (by simp)
  simp only [winFrame, winLocals, winBytes, soloMachine, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.toList_toArray, Int.toNat_natCast] at h
  exact h _ _ _ _ _ _ _ _ _ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ _ _

end MiniRust.Library
