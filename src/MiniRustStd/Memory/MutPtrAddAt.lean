import MiniRustStd.Bundles.VecGrow
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Types.Append
import MiniRustTools.Types.DecodeFields

/-!
# `<*mut T>::add` of a pointer into an allocation, for every element type

`mutPtrAdd_summary` (`MiniRustStd/Vec/Push.lean`) is the case of a buffer's first element.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- **`<*mut T>::add(self, n)`** of a pointer at offset `s` of its allocation. -/
theorem mutPtrAddAt_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MutPtrAdd.Names) (sz : Nat)  (hb : MutPtrAdd.Body prog ns sz) (hp : MutPtrAdd.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (n off : Int) (hn0 : 0 ≤ n) (hn1 : n < TWO_POW_63)
    (hsz2 : sz ≤ I64_MAX) (ho0 : 0 ≤ off) (ho : n * sz = off) (s : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kb : Nat) (ab : Int) (kd : AllocationKind) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kb]? = some ⟨d.toArray, ab, al, kd, true, ()⟩ →
      LocalAddr ab al d.length →
      s + off ≤ d.length →
      d.length ≤ I64_MAX →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + s + off)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb (ab + s)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩])
          acc ({ func := MutPtrAdd.mut_ptr_add ns sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨1⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab kd d hk hslot hr h0 h1 h2 hK hab hod hd
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  obtain ⟨hab1, hab2, hab3⟩ := hab
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then minirust_return

end MiniRust.Library
