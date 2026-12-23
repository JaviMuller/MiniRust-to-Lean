import MiniRustLean.Library.SliceSplitAtMut
import MiniRustLean.Library.MemSwapIn
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.IntPow
import MiniRustLean.Library.StrContains

/-!
# The loop of `revswap`, the inner function of `<[T]>::reverse`

The bundle of `Library/SliceRevSwap.lean` and its loop, by induction on the elements left.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix

-- `<[T]>::reverse`'s loop over the two halves.
minirust_generic_library RevSwap from "rust/vec5.json" fn 139 also 164, 189 uses SplitAtMut, MemSwap

theorem _root_.MiniRust.RetSlot.set {pre : List Allocation} {r : Nat} {addr : Int} {size align : Nat} (h : RetSlot pre r addr size align)
    {kx : Nat} (hne : kx ≠ r) (e : Allocation) : RetSlot (pre.set kx e) r addr size align := by
  unfold RetSlot at *; rw [List.getElem?_set_ne hne]; exact h

theorem flatten_length {sz : Nat} : ∀ {xs : List Bytes}, (∀ x ∈ xs, x.length = sz) → xs.flatten.length = sz * xs.length
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatten_cons, List.length_append, flatten_length fun a ha => h a (List.mem_cons_of_mem _ ha), h x (List.mem_cons_self ..), List.length_cons, Nat.mul_add]
    omega

/-- `revswap`'s frame at the head of its loop (block 15): the slices at `x1` and `x2`, their reborrows of length `n` at `a20` and `a24`, the
index at `a28`. -/
def revFrame (ns : RevSwap.Names) (pt : Ty) (sz al k r i20 i24 i28 : Nat) (raddr x0 x1 x2 x3 a29 a37 a38 a39 a46 a47 a48 a49 a51 a20 a24 a28 : Int)
    (nb : BbName) (ub : Option BbName) : StackFrame BasicMemory :=
  { func := RevSwap.reverse_revswap ns pt sz al sz al
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨29⟩, ⟨a29, some (⟨k + 4⟩, ())⟩), (⟨37⟩, ⟨a37, some (⟨k + 5⟩, ())⟩), (⟨38⟩, ⟨a38, some (⟨k + 6⟩, ())⟩), (⟨39⟩, ⟨a39, some (⟨k + 7⟩, ())⟩), (⟨46⟩, ⟨a46, some (⟨k + 8⟩, ())⟩), (⟨47⟩, ⟨a47, some (⟨k + 9⟩, ())⟩), (⟨48⟩, ⟨a48, some (⟨k + 10⟩, ())⟩), (⟨49⟩, ⟨a49, some (⟨k + 11⟩, ())⟩), (⟨51⟩, ⟨a51, some (⟨k + 12⟩, ())⟩),
      (⟨20⟩, ⟨a20, some (⟨i20⟩, ())⟩), (⟨24⟩, ⟨a24, some (⟨i24⟩, ())⟩), (⟨28⟩, ⟨a28, some (⟨i28⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨15⟩
    next_stmt := 0
    extra := () }

/-- Its allocations there: `J1`, `J2` and `J3` are dead; `I` is the index; `d37` to `d48` hold what the last iteration left. -/
def revLocals (kx : Nat) (pa pb N I x0 x1 x2 x3 a29 a37 a38 a39 a46 a47 a48 a49 a51 a20 a24 a28 : Int)
    (d37 d38 d39 d46 d47 d48 : Array (AbstractByte BasicProvenance)) (J1 J2 J3 : List Allocation) : List Allocation :=
  [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx pa ++ (u64Bytes N).toList).toArray, x1, 8, .Stack, true, ()⟩,
   ⟨(ptrBytes kx pb ++ (u64Bytes N).toList).toArray, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes N, x3, 8, .Stack, true, ()⟩,
   ⟨#[], a29, 1, .Stack, true, ()⟩, ⟨d37, a37, 8, .Stack, true, ()⟩, ⟨d38, a38, 8, .Stack, true, ()⟩, ⟨d39, a39, 1, .Stack, true, ()⟩,
   ⟨d46, a46, 8, .Stack, true, ()⟩, ⟨d47, a47, 8, .Stack, true, ()⟩, ⟨d48, a48, 1, .Stack, true, ()⟩, ⟨#[], a49, 1, .Stack, true, ()⟩,
   ⟨#[], a51, 1, .Stack, true, ()⟩] ++ (J1 ++ (⟨(ptrBytes kx pa ++ (u64Bytes N).toList).toArray, a20, 8, .Stack, true, ()⟩ ::
   (J2 ++ (⟨(ptrBytes kx pb ++ (u64Bytes N).toList).toArray, a24, 8, .Stack, true, ()⟩ ::
     ⟨u64Bytes I, a28, 8, .Stack, true, ()⟩ :: J3))))

/-- **The loop of `revswap`**, by induction on the elements left: `xs` those of the front slice, `zs` those of the back slice from its
end. -/
theorem revSwap_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevSwap.Names) (pt : Ty) (sz al : Nat) (hb : RevSwap.Body prog ns pt sz al sz al) (hp : RevSwap.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al)
    (r : Nat) (raddr x0 x1 x2 x3 a29 a37 a38 a39 a46 a47 a48 a49 a51 a20 a24 a28 : Int)
    (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 16) (hx3 : LocalAddr x3 8 8) (ha29 : LocalAddr a29 1 0) (ha37 : LocalAddr a37 8 16) (ha38 : LocalAddr a38 8 8) (ha39 : LocalAddr a39 1 1) (ha46 : LocalAddr a46 8 16) (ha47 : LocalAddr a47 8 8) (ha48 : LocalAddr a48 1 1) (ha49 : LocalAddr a49 1 0) (ha51 : LocalAddr a51 1 0) (ha20 : LocalAddr a20 8 16) (ha24 : LocalAddr a24 8 16) (ha28 : LocalAddr a28 8 8)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (k i20 i24 i28 : Nat) (J1 J2 : List Allocation) (hj1 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack)
    (hj2 : ∀ a ∈ J2, a.live = false ∧ a.kind = .Stack) (hi20 : i20 = k + (J1.length + 13)) (hi24 : i24 = k + (J1.length + (J2.length + 1) + 13))
    (hi28 : i28 = k + (J1.length + (J2.length + 2) + 13))
    (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (hrx : kx ≠ r) (pa pb N : Int) (Tl : Nat) (hax : LocalAddr ax 1 Tl)
    (hpa : pa % al = 0) (hpb : pb % al = 0) (hpa0 : ax ≤ pa) (hpaT : pa + sz * N ≤ ax + Tl) (hpb0 : ax ≤ pb) (hpbT : pb + sz * N ≤ ax + Tl) (hN : N < 9223372036854775808) (hszN : (sz : Int) * N < 9223372036854775808) (Md : Bytes) :
    ∀ (xs zs : List Bytes) (pre : List Allocation) (L R : Bytes) (I : Int) (d37 d38 d39 d46 d47 d48 : Array (AbstractByte BasicProvenance))
      (J3 : List Allocation) (accs : List Access) (c : Nat),
      pre.length = k → RetSlot pre r raddr 0 1 → 0 ≤ I → I + xs.length = N → zs.length = xs.length →
      (∀ x ∈ xs, x.length = sz ∧ ∃ v, TypedBeside pre kx none pt v x) →
      (∀ x ∈ zs, x.length = sz ∧ ∃ v, TypedBeside pre kx none pt v x) →
      pre[kx]? = some ⟨(L ++ (xs.flatten ++ (Md ++ (zs.reverse.flatten ++ R)))).toArray, ax, alx, kdx, true, ()⟩ →
      Tl = L.length + sz * xs.length + Md.length + sz * xs.length + R.length →
      pa + sz * I = ax + L.length → pb = ax + L.length + sz * xs.length + Md.length →
      d37.size = 16 → d38.size = 8 → d39.size = 1 → d46.size = 16 → d47.size = 8 → d48.size = 1 →
      (∀ a ∈ J3, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 2)
        (CallExit prog gp fp vp (pre.set kx ⟨(L ++ (zs.flatten ++ (Md ++ (xs.reverse.flatten ++ R)))).toArray, ax, alx, kdx, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ revLocals kx pa pb N I x0 x1 x2 x3 a29 a37 a38 a39 a46 a47 a48 a49 a51 a20 a24 a28 d37 d38 d39 d46 d47 d48 J1 J2 J3) accs
          (revFrame ns pt sz al k r i20 i24 i28 raddr x0 x1 x2 x3 a29 a37 a38 a39 a46 a47 a48 a49 a51 a20 a24 a28 nb ub :: cf :: callers) out c) := by
  intro xs
  have hb0 := hb
  have hp0 := hp
  induction xs with
  | nil =>
    intro zs pre L R I d37 d38 d39 d46 d47 d48 J3 accs c hk hslot hI hIN hzl hxt hzt hX hTl hL hpb1 s37 s38 s39 s46 s47 s48 hj3
    obtain rfl := List.length_eq_zero_iff.mp hzl
    subst hk hi20 hi24 hi28
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, rfl⟩ := bytes_size16 s37
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rfl⟩ := bytes_size16 s46
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := bytes_size8 s38
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ := bytes_size8 s47
    obtain ⟨d39⟩ := d39
    obtain ⟨z0, rfl⟩ := List.length_eq_one_iff.mp s39
    obtain ⟨d48⟩ := d48
    obtain ⟨z1, rfl⟩ := List.length_eq_one_iff.mp s48
    minirust_open hb hp
    obtain ⟨hrl, hR⟩ := hslot.elim0
    simp only [List.flatten_nil, List.reverse_nil, List.nil_append, List.length_nil] at *
    rw [set_slot_self hX]
    clear hX hxt hzt
    obtain rfl : I = N := by omega
    minirust_facts
    simp only [revFrame, revLocals, callFrame2, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_return_unit
  | cons x xs ih =>
    intro zs pre L R I d37 d38 d39 d46 d47 d48 J3 accs c hk hslot hI hIN hzl hxt hzt hX hTl hL hpb1 s37 s38 s39 s46 s47 s48 hj3
    obtain ⟨y, zs, rfl⟩ : ∃ y zs', zs = y :: zs' := by
      cases zs with
      | nil => simp at hzl
      | cons y zs' => exact ⟨y, zs', rfl⟩
    subst hk hi20 hi24 hi28
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, rfl⟩ := bytes_size16 s37
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rfl⟩ := bytes_size16 s46
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := bytes_size8 s38
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ := bytes_size8 s47
    obtain ⟨d39⟩ := d39
    obtain ⟨z0, rfl⟩ := List.length_eq_one_iff.mp s39
    obtain ⟨d48⟩ := d48
    obtain ⟨z1, rfl⟩ := List.length_eq_one_iff.mp s48
    minirust_open hb hp
    obtain ⟨hrl, hR⟩ := hslot.elim0
    have hkx := List.lt_length_of_getElem?_some hX
    obtain ⟨hxl, v, hv⟩ := hxt x (List.mem_cons_self ..)
    obtain ⟨hyl, w, hw⟩ := hzt y (List.mem_cons_self ..)
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hzl hIN hTl hpb1
    obtain ⟨dm, hdm⟩ : ∃ dm, dm = xs.flatten ++ (Md ++ zs.reverse.flatten) := ⟨_, rfl⟩
    have hxf : xs.flatten.length = sz * xs.length := flatten_length fun a ha => (hxt a (List.mem_cons_of_mem _ ha)).1
    have hzf : zs.reverse.flatten.length = sz * xs.length := by
      rw [flatten_length (sz := sz) fun a ha => (hzt a (List.mem_cons_of_mem _ (List.mem_reverse.mp ha))).1, List.length_reverse, hzl]
    have hdl : dm.length = sz * xs.length + Md.length + sz * xs.length := by rw [hdm]; simp only [List.length_append, hxf, hzf]; omega
    have hD : L ++ ((x :: xs).flatten ++ (Md ++ ((y :: zs).reverse.flatten ++ R))) = L ++ (x ++ (dm ++ (y ++ R))) := by
      rw [hdm]; simp [List.append_assoc]
    rw [hD] at hX
    have hnew : L ++ (y ++ (dm ++ (x ++ R))) = (L ++ y) ++ (xs.flatten ++ (Md ++ (zs.reverse.flatten ++ (x ++ R)))) := by
      rw [hdm]; simp [List.append_assoc]
    have hfin : pre.set kx ⟨(L ++ ((y :: zs).flatten ++ (Md ++ ((x :: xs).reverse.flatten ++ R)))).toArray, ax, alx, kdx, true, ()⟩ =
        (pre.set kx ⟨(L ++ (y ++ (dm ++ (x ++ R)))).toArray, ax, alx, kdx, true, ()⟩).set kx
          ⟨((L ++ y) ++ (zs.flatten ++ (Md ++ (xs.reverse.flatten ++ (x ++ R))))).toArray, ax, alx, kdx, true, ()⟩ := by
      rw [List.set_set]; simp [List.append_assoc]
    rw [hfin]
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (pre.set kx ⟨(L ++ (y ++ (dm ++ (x ++ R)))).toArray, ax, alx, kdx, true, ()⟩).set kx
          ⟨((L ++ y) ++ (zs.flatten ++ (Md ++ (xs.reverse.flatten ++ (x ++ R))))).toArray, ax, alx, kdx, true, ()⟩ := ⟨_, rfl⟩
    rw [← hQ]
    -- the products as variables
    obtain ⟨oI, hoI⟩ : ∃ oI : Int, oI = sz * I := ⟨_, rfl⟩
    obtain ⟨oJ, hoJ⟩ : ∃ oJ : Int, oJ = sz * xs.length := ⟨_, rfl⟩
    have hTl' : (Tl : Int) = L.length + (oJ + sz) + Md.length + (oJ + sz) + R.length := by rw [hoJ, hTl]; push_cast; rw [Int.mul_add]; omega
    have hpb' : pb = ax + L.length + (oJ + sz) + Md.length := by rw [hoJ, hpb1]; push_cast; rw [Int.mul_add]; omega
    have hdl' : (dm.length : Int) = oJ + Md.length + oJ := by rw [hoJ, hdl]; push_cast; omega
    have hI1 : I * (sz : Int) = oI := by rw [hoI]; exact Int.mul_comm _ _
    have hJ0 : N - 1 - I = xs.length := by push_cast at hIN; omega
    have hJ1 : (N - 1 - I) * (sz : Int) = oJ := by rw [hoJ, hJ0]; exact Int.mul_comm _ _
    have hN1 : N * (sz : Int) = oI + sz + oJ := by
      rw [hoI, hoJ, show N = I + 1 + xs.length by push_cast at hIN; omega, Int.add_mul, Int.add_mul]
      simp only [Int.mul_comm (sz : Int), Int.one_mul]
    have hoI0 : 0 ≤ oI := by rw [hoI]; exact Int.mul_nonneg (by omega) hI
    have hoJ0 : 0 ≤ oJ := by rw [hoJ]; exact Int.mul_nonneg (by omega) (by omega)
    have hL' : pa + oI = ax + L.length := by rw [hoI]; exact hL
    have hNs : oI + sz + oJ < 9223372036854775808 := by rw [← hN1, Int.mul_comm]; exact hszN
    have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
    have hoIa : (pa + oI) % al = 0 := by rw [hoI, Int.add_emod, hpa, Int.mul_emod, hsaI]; simp
    have hoJa : (pb + oJ) % al = 0 := by rw [hoJ, Int.add_emod, hpb, Int.mul_emod, hsaI]; simp
    have hIlt : I < N := by push_cast at hIN; omega
    have hN0 : 0 < N := by omega
    obtain ⟨hax0, hax1, hax2⟩ := id hax
    have hNt : ((N.toNat * sz : Nat) : Int) = oI + sz + oJ := by rw [← hN1]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
    have hNz : N.toNat * sz < 9223372036854775808 := by omega
    have hNp : ¬ N.toNat * sz = 0 := by omega
    have hpa1 : pa < 18446744073709551616 := by omega
    have hNc : (sz : Int) * N = oI + sz + oJ := by rw [Int.mul_comm]; exact hN1
    rw [hNc] at hpaT hpbT hszN
    have hpa2 : 0 < pa := by omega
    have hpb2 : 0 < pb := by omega
    have hpb1' : pb < 18446744073709551616 := by omega
    have hma : max pa 0 = pa := by omega
    have hmb : max pb 0 = pb := by omega
    have hsv : LocalAddr (pa + oI) al sz := ⟨hoIa, by omega, by omega⟩
    have hsw : LocalAddr (pb + oJ) al sz := ⟨hoJa, by omega, by omega⟩
    have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
    have ep := hal.pow2
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hs hr h0 h1 h2 g0 g1 hX hkr => memSwapIn_summary o prog gp fp vp ns.MemSwap pt sz al h_MemSwap p_MemSwap hpt hsz hal
      v w x y hxl hyl kx ax alx kdx L dm R pre k r raddr x0 x1 x2 acc cf callers nb ub c out (pa + oI) (pb + oJ) hk hs hr h0 h1 h2 g0 g1 hX
      (by omega) (by omega) hsv hsw hkr
    have hL1 : pa + oI ≤ ax + L.length := Int.le_of_eq hL'
    have hL2 : ax + L.length ≤ pa + oI := Int.le_of_eq hL'.symm
    have hpb3 : pb ≤ ax + L.length + (oJ + sz) + Md.length := Int.le_of_eq hpb'
    have hpb4 : ax + L.length + (oJ + sz) + Md.length ≤ pb := Int.le_of_eq hpb'.symm
    clear hL' hpb'
    have keep : Unit → _ := fun _ => And.intro ih (And.intro hnew (And.intro hQ (And.intro hxt (And.intro hzt (And.intro hv (And.intro hw (And.intro hTl (And.intro hpb1 (And.intro hL (And.intro hkx (And.intro hxl hyl)))))))))))
    clear ih hnew hfin hQ hxt hzt hdm hD hdl hxf hzf hoI hoJ hTl hpb1 hL
    simp only [T, x86_64] at hpt
    minirust_facts
    simp only [revFrame, revLocals, callFrame2, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_call_at [MemSwap.mem_swap] hC entering 3
    try simp only [soloMachine] at ⊢
    minirust_steps_to_block 15 0
    obtain ⟨ih, hnew, hQ, hxt, hzt, hv, hw, hTl, hpb1, hL, hkx, hxl, hyl⟩ := keep ()
    rw [hQ, hnew]
    exact ih zs _ (L ++ y) (x ++ R) (I + 1) _ _ _ _ _ _ _ _ _ (List.length_set ..) (hslot.set hrx _) (by omega) (by push_cast at hIN; omega) hzl
      (fun a ha => ⟨(hxt a (List.mem_cons_of_mem _ ha)).1, (hxt a (List.mem_cons_of_mem _ ha)).2.imp fun _ h => h.set _⟩)
      (fun a ha => ⟨(hzt a (List.mem_cons_of_mem _ ha)).1, (hzt a (List.mem_cons_of_mem _ ha)).2.imp fun _ h => h.set _⟩)
      (List.getElem?_set_self hkx)
      (by simp only [List.length_append, hxl, hyl]; rw [hTl, Nat.mul_add]; omega)
      (by rw [Int.mul_add, List.length_append, hyl]; push_cast; omega)
      (by rw [hpb1, List.length_append, hyl]; push_cast; rw [Int.mul_add]; omega)
      rfl rfl rfl rfl rfl rfl (by first | minirust_junk_dead | minirust_junk_parts)

end MiniRust.Library
