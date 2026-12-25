import MiniRustStd.Bundles.Memory
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Types.Append
import MiniRustTools.Types.DecodeFields

/-!
# `MaybeUninit::<T>::write`, for every element type of alignment 8

How `Vec<T>::clone` stores a cloned element in the new buffer (`rust/vec11.rs`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- **`MaybeUninit::<T>::write(&mut self, x)`**: the argument's bytes `pl` (the value `v` of type `pt`) at `off` bytes into the
allocation `kb`; the result is the pointer to them. -/
theorem maybeUninitWrite_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MaybeUninitWrite.Names) (pt : Ty) (sz : Nat) (hb : MaybeUninitWrite.Body prog ns pt sz) (hp : MaybeUninitWrite.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (hsz2 : sz ≤ I64_MAX)
    (hsa : sz % 8 = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (off : Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kb : Nat) (ab : Int) (kd : AllocationKind) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 sz →
      TypedAt pre pt v pl →
      pre[kb]? = some ⟨d.toArray, ab, 8, kd, true, ()⟩ →
      LocalAddr ab 8 d.length →
      off + sz ≤ d.length →
      off % 8 = 0 →
      kb ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kb ⟨(d.take off ++ (pl ++ d.drop (off + sz))).toArray, ab, 8, kd, true, ()⟩) r raddr 8 (ptrBytes kb (ab + off)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb (ab + off)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := MaybeUninitWrite.MaybeUninit_write ns pt sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab kd d hk hslot hr h0' h1 h2 hT hK hab hod hoa hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  subst hl
  have hr8 : ((pl.length : Int) + 7) / 8 * 8 = pl.length := by omega
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [T, x86_64] at hpt
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hab1, hab2, hab3⟩ := hab
  have e2 : (ab + off) % 8 = 0 := by
    have h : ((off : Nat) : Int) % 8 = 0 := by exact_mod_cast hoa
    omega
  minirust_facts
  simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)
  all_goals omega

end MiniRust.Library
