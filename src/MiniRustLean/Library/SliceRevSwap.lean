import MiniRustLean.Library.SliceRevSwapLoop

/-!
# `<[T]>::reverse`'s inner function `revswap`

`revswap(a, b, n)`: the elements of two slices of equal length change places, each half in reverse order.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix

/-- **`revswap(a, b, n)`**: the elements `xs` of one slice and `ys` of another behind it, in the same allocation, change places, each
half in reverse order. -/
theorem revSwap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevSwap.Names) (pt : Ty) (sz al : Nat) (hb : RevSwap.Body prog ns pt sz al sz al) (hp : RevSwap.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (pa pb N : Int) (Tl : Nat) (xs ys : List Bytes) (L Md R : Bytes),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 16 → LocalAddr x2 8 16 →
      LocalAddr x3 8 8 → kx ≠ r → LocalAddr ax 1 Tl → N = xs.length → ys.length = xs.length →
      (∀ x ∈ xs, x.length = sz ∧ ∃ v, TypedBeside pre kx none pt v x) →
      (∀ x ∈ ys, x.length = sz ∧ ∃ v, TypedBeside pre kx none pt v x) →
      pre[kx]? = some ⟨(L ++ (xs.flatten ++ (Md ++ (ys.flatten ++ R)))).toArray, ax, alx, kdx, true, ()⟩ →
      Tl = L.length + sz * xs.length + Md.length + sz * xs.length + R.length →
      pa = ax + L.length → pb = ax + L.length + sz * xs.length + Md.length → pa % al = 0 → pb % al = 0 →
      sz * xs.length < 9223372036854775808 →
      Reaches o
        (CallExit prog gp fp vp (pre.set kx ⟨(L ++ (ys.reverse.flatten ++ (Md ++ (xs.reverse.flatten ++ R)))).toArray, ax, alx, kdx, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx pa ++ (u64Bytes N).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx pb ++ (u64Bytes N).toList).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes N, x3, 8, .Stack, true, ()⟩])
          acc ({ func := RevSwap.reverse_revswap ns pt sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨21⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax alx kdx pa pb N Tl xs ys L Md R hk hslot hr h0 h1 h2 h3 hrx hax hN hyl hxt hyt hX hTl hpa hpb hpaa hpba hszn
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hkx := List.lt_length_of_getElem?_some hX
  have hxf : xs.flatten.length = sz * xs.length := flatten_length fun a ha => (hxt a ha).1
  have hyf : ys.flatten.length = sz * xs.length := by rw [flatten_length fun a ha => (hyt a ha).1, hyl]
  obtain ⟨oN, hoN⟩ : ∃ oN : Int, oN = sz * N := ⟨_, rfl⟩
  have hoN' : oN = ((sz * xs.length : Nat) : Int) := by rw [hoN, hN]; push_cast; rfl
  have hNl : xs.length < 9223372036854775808 := by
    have := Nat.le_mul_of_pos_left xs.length hsz
    omega
  have hQa : SliceRef sz al pre xs.length (some (kx, pa)) :=
    ⟨ax, alx, kdx, L, xs.flatten, Md ++ (ys.flatten ++ R), by simpa only [List.append_assoc] using hX, hxf, hpa, hpaa,
      by simp only [List.length_append, hxf, hyf]; rwa [show L.length + sz * xs.length + (Md.length + (sz * xs.length + R.length)) = Tl by omega], by omega⟩
  have hQb : SliceRef sz al pre xs.length (some (kx, pb)) :=
    ⟨ax, alx, kdx, L ++ (xs.flatten ++ Md), ys.flatten, R, by simpa only [List.append_assoc] using hX, hyf,
      by simp only [List.length_append, hxf]; push_cast; omega, hpba,
      by simp only [List.length_append, hxf, hyf]; rwa [show L.length + (sz * xs.length + Md.length) + sz * xs.length + R.length = Tl by omega], by omega⟩
  have hN0 : 0 ≤ N := by omega
  have hN1 : N < 9223372036854775808 := by omega
  have hNc : N * (sz : Int) = oN := by rw [hoN]; exact Int.mul_comm _ _
  have hoN0 : 0 ≤ oN := by omega
  have hoN1 : oN < 9223372036854775808 := by omega
  have hoNa : (pa + oN) % al = 0 := by
    have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
    rw [hoN, Int.add_emod, hpaa, Int.mul_emod, hsaI]; simp
  have hoNb : (pb + oN) % al = 0 := by
    have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
    rw [hoN, Int.add_emod, hpba, Int.mul_emod, hsaI]; simp
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have ep := hal.pow2
  have hxe : (xs.flatten.length : Int) = oN := by rw [hoN', hxf]
  have hye : (ys.flatten.length : Int) = oN := by rw [hoN', hyf]
  have hTe : (Tl : Int) = L.length + oN + Md.length + oN + R.length := by rw [hoN', hTl]; push_cast; rfl
  have hpe : pb = ax + L.length + oN + Md.length := by rw [hoN', hpb]; push_cast; (try omega)
  have hCa := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => splitAtMut_full o prog gp fp vp ns.SplitAtMut pt sz al h_SplitAtMut p_SplitAtMut hpt hsz hsa hal
    xs.length kx pa N oN hN hoN pre k r raddr x0 x1 x2 acc cf callers nb ub c out
  have hCb := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => splitAtMut_full o prog gp fp vp ns.SplitAtMut pt sz al h_SplitAtMut p_SplitAtMut hpt hsz hsa hal
    xs.length kx pb N oN hN hoN pre k r raddr x0 x1 x2 acc cf callers nb ub c out
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have keep : Unit → _ := fun _ => And.intro hTl (And.intro hpa (And.intro hpb (And.intro hN hszn)))
  have hpe1 : pb ≤ ax + L.length + oN + Md.length := Int.le_of_eq hpe
  have hpe2 : ax + L.length + oN + Md.length ≤ pb := Int.le_of_eq hpe.symm
  have hpa1 : pa ≤ ax + L.length := Int.le_of_eq hpa
  have hpa2 : ax + L.length ≤ pa := Int.le_of_eq hpa.symm
  have hNt : ((N.toNat * sz : Nat) : Int) = oN := by rw [← hNc]; push_cast; rw [Int.toNat_of_nonneg hN0]
  have hNz : N.toNat * sz < 9223372036854775808 := by omega
  have hma : max pa 0 = pa := by omega
  have hmb : max pb 0 = pb := by omega
  have hNc2 : (sz : Int) * N = oN := hoN.symm
  have keep2 : Unit → _ := fun _ => And.intro hX (And.intro hxt hyt)
  clear hTl hpa hpb hoN hoN' hxf hyf hN hpe
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = pre.set kx ⟨(L ++ (ys.reverse.flatten ++ (Md ++ (xs.reverse.flatten ++ R)))).toArray, ax, alx, kdx, true, ()⟩ := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : Unit → _ := fun _ => hQ
  clear hQ
  minirust_facts
  simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_call_at [SplitAtMut.slice_split_at_mut] hCa entering 3
  try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_call_at [SplitAtMut.slice_split_at_mut] hCb entering 3
  try simp only [soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_block 15 0
  obtain ⟨hTl, hpa, hpb, hN, hszn⟩ := keep ()
  obtain ⟨hX, hxt, hyt⟩ := keep2 ()
  rw [hQ0 ()]
  exact revSwap_loop o prog gp fp vp ns pt sz al hb0 hp0 hpt0 hsz hsa hal r raddr x0 x1 x2 x3 _ _ _ _ _ _ _ _ _ _ _ _ 
    hr h0 h1 h2 h3 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    cf callers nb ub out pre.length _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _) (_ :: _ :: _ :: _)
    (by first | minirust_junk_parts | minirust_junk_dead) (by first | minirust_junk_parts | minirust_junk_dead)
    (by simp only [List.length_cons]; (try omega)) (by simp only [List.length_cons]; (try omega)) (by simp only [List.length_cons]; (try omega))
    kx ax alx kdx hrx pa pb N Tl hax hpaa hpba (by omega) (by rw [hNc2]; omega) (by omega) (by rw [hNc2]; omega) (by omega) (by rw [hNc2]; omega) Md
    xs ys.reverse pre L R 0 _ _ _ _ _ _ [] _ _ rfl hslot (Int.le_refl _) (by rw [hN]; omega) (by rw [List.length_reverse]; exact hyl)
    hxt (fun a ha => hyt a (List.mem_reverse.mp ha)) (by rw [List.reverse_reverse]; exact hX) hTl (by rw [Int.mul_zero, Int.add_zero]; exact hpa)
    (by rw [hpb]; (try push_cast); (try omega)) rfl rfl rfl rfl rfl rfl (fun _ h => nomatch h)

end MiniRust.Library
