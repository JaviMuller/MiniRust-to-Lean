import MiniRustStd.Drop.Enum
import MiniRustTools.Closures.HeapCall
import MiniRustStd.Bundles.OptionMap
import MiniRustTools.Types.Tuple
import MiniRustTools.Types.VecLayout
import MiniRustTools.Calls.Walk
import MiniRustTools.Calls.IntVar

/-!
# `Option::map`, for every payload, result and closure

`x.map(f)` for a closure `f` that is passed by value (`FnOnce`), with an environment of any size that has no drop of its own. What the call of `f`
does is a hypothesis (`Fn2ToH`, `MiniRustTools/Closures/HeapCall.lean`): it may allocate and change the memory, and it is one call, on this payload in this
memory, so that a recursive closure can take it from the induction hypothesis.

* `optionMap_some`: `Some(x)`; the result is `Some` of what the closure returned, with everything else that the closure's postcondition says;
* `optionMap_none`: `None`; the closure is not called and nothing changes.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **The layout of an `Option<T>`**, for a `T` at the offset `fo`: size and alignment, and one integer of `tw` bytes at `toff` that tells the
variants apart. `None` has the value `t0` there; the discriminator reads `t0 ≤ t < u1` as `None` and the other values as `cs` and `dd` say. A tag
of its own is written with `Some` (`ts`), a niche in `T` is not. -/
structure OptLay where
  sz : Nat
  al : Nat
  toff : Nat
  tw : Nat
  t0 : Int
  u1 : Int
  fo : Nat
  ts : List (Nat × IntType × Int)
  dd : Discriminator
  cs : List ((Int × Int) × Discriminator)

/-- `Option<T>` in the layout `l`. -/
abbrev OptLay.ty (l : OptLay) (pt : Ty) : Ty :=
  .Enum
    [(0, .mk (.Tuple [] ⟨l.sz, l.al, none⟩ none) [(l.toff, (⟨.Unsigned, l.tw⟩, l.t0))]), (1, .mk (.Tuple [(l.fo, pt)] ⟨l.sz, l.al, none⟩ none) l.ts)]
    ⟨.Signed, 8⟩
    (.Branch l.toff ⟨.Unsigned, l.tw⟩ l.dd (((l.t0, l.u1), .Known 0) :: l.cs))
    l.sz l.al

/-- The bytes `bs` of an `Option<T>` are the variant `d` (0: `None`, 1: `Some`). -/
abbrev OptLay.Is (l : OptLay) (d : Int) (bs : Bytes) : Prop :=
  TagIs l.toff ⟨.Unsigned, l.tw⟩ l.dd (((l.t0, l.u1), .Known 0) :: l.cs) d bs

/-- The niche of a pointer that is not null: `Box<_>`, `Rc<_>`, `&_`. -/
def OptLay.ptr : OptLay := ⟨8, 8, 0, 8, 0, 1, 0, [], .Known 1, []⟩

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple MiniRust.Library.Simps.DropEnum
attribute [-minirust_unfold] decode_discriminant findChild

section
variable (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionMap.Names)
    -- the layouts of `Option<U>` and `Option<T>`; `T`, which has the alignment of `Option<T>`; `U` and the environment
    (O I : OptLay) (xt : Ty) (xs : Nat) (ut : Ty) (fl : List (Nat × Ty)) (es ea : Nat)

/-- **`None.map(f)`** is `None`, whose bytes are `ob`; the memory stays as it is. -/
theorem optionMap_none
    (hb : OptionMap.Body prog ns O.sz O.al O.toff O.tw O.t0 [(O.fo, ut)] O.ts O.dd O.u1 O.cs xt xs I.al I.sz I.toff I.tw I.t0 [(I.fo, xt)] I.ts I.dd I.u1 I.cs fl es ea ut)
    (hp : OptionMap.Ptrs fp ns)
    (hIsz : 0 < I.sz) (hIsz2 : I.sz ≤ I64_MAX) (hItw : 0 < I.tw) (hIt : I.toff + I.tw ≤ I.sz) (hIal : ElemAlign I.al)
    (hOsz : 0 < O.sz) (hOsz2 : O.sz ≤ I64_MAX) (hOal : ElemAlign O.al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (pre : List Allocation) (xb eb ob : Bytes) (vx vE vo : Val BasicMemory)
    (hxb : xb.length = I.sz) (hX : TypedAt pre (I.ty xt) vx xb) (hd : I.Is 0 xb)
    (heb : eb.length = es) (hE : TypedAt pre (.Tuple fl ⟨es, ea, none⟩ none) vE eb)
    (hob : ob.length = O.sz) (hO : TypedBytes (O.ty ut) (.Variant 0 (.Tuple [])) ob) :
    Fn2To o prog gp fp vp ns.Option_map ⟨I.ty xt, I.sz, I.al⟩ ⟨.Tuple fl ⟨es, ea, none⟩ none, es, ea⟩ ⟨O.ty ut, O.sz, O.al⟩ xb eb pre ob pre := by
  obtain ⟨Osz, Oal, Otoff, Otw, Ot0, Ou1, Ofo, Ots, Odd, Ocs⟩ := O
  obtain ⟨Isz, Ial, Itoff, Itw, It0, Iu1, Ifo, Its, Idd, Ics⟩ := I
  dsimp only [OptLay.ty, OptLay.Is] at *
  refine ⟨rfl, hp.Option_map, _, _, _, _, rfl, hb.Option_map, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2
  dsimp only at *
  replace hX := hX.append L
  replace hE := hE.append L
  generalize pre ++ L = A at *
  subst hk
  obtain ⟨data, hsz0, hrl', hR⟩ := hslot.elim
  obtain ⟨t, htag, hbr⟩ := hd
  replace htag := fun (acc : Offset → Size → MachineM BasicMemory Bytes) => tagCase_known htag hbr acc
  clear hbr
  have hebs : (es = 0 ∧ eb = []) ∨ ((0 < eb.length ∧ eb ≠ []) ∧ es = eb.length) := by
    rcases eb with _ | ⟨b, eb⟩
    · exact .inl ⟨heb.symm, rfl⟩
    · exact .inr ⟨⟨Nat.succ_pos _, List.cons_ne_nil _ _⟩, heb.symm⟩
  clear heb
  subst hxb hob
  have hne : xb ≠ [] := List.ne_nil_of_length_pos hIsz
  have hne2 : ob ≠ [] := List.ne_nil_of_length_pos hOsz
  have a0 := hIal.pos
  have a1 := hIal.le
  have a2 := hIal.pow2
  have b0 := hOal.pos
  have b1 := hOal.le
  have b2 := hOal.pow2
  have c0 := hea.pos
  have c1 := hea.le
  have c2 := hea.pow2
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hX
  obtain ⟨hdecO, hencO, hchkO, habiO, hretO⟩ := hO
  rcases hebs with ⟨rfl, rfl⟩ | ⟨⟨hne3, hne4⟩, rfl⟩
  all_goals
    obtain ⟨hdecE, hencE, hchkE, habiE, hretE⟩ := hE
    minirust_open hb hp
    minirust_facts
    simp only [callFrame2, soloMachine, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, Array.replicate,
      List.replicate_succ, List.replicate_zero] at ⊢
    minirust_walk_to []
    all_goals first
      | (refine Reaches.here (M := BasicMemory) ⟨_, _, _, ?_, rfl⟩
         simp)
      | minirust_step

/-- **`Some(x).map(f)`** is `Some(f(x))`. The closure's call on the payload in this memory is a hypothesis with the postcondition `Q`; `hQ` says for every result `res`
of it what the bytes `ob` of `Some(res)` are, and what holds in the end (`Q'`). The memory of the call has the locals of `map` in it (`M`), which are dead allocations
at the end (`M'`); no fact about the result may depend on the locals (`L'`). -/
theorem optionMap_some
    (hb : OptionMap.Body prog ns O.sz O.al O.toff O.tw O.t0 [(O.fo, ut)] O.ts O.dd O.u1 O.cs xt xs I.al I.sz I.toff I.tw I.t0 [(I.fo, xt)] I.ts I.dd I.u1 I.cs fl es ea ut)
    (hp : OptionMap.Ptrs fp ns)
    (hIsz : 0 < I.sz) (hIsz2 : I.sz ≤ I64_MAX) (hItw : 0 < I.tw) (hIt : I.toff + I.tw ≤ I.sz) (hIal : ElemAlign I.al)
    (hOsz : 0 < O.sz) (hOsz2 : O.sz ≤ I64_MAX) (hOal : ElemAlign O.al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (hxt : xt.layout T = .Sized xs I.al) (hxs : 0 < xs) (hxsa : xs % I.al = 0) (hfo : I.fo + xs ≤ I.sz) (hfoa : I.fo % I.al = 0)
    (us ua : Nat) (hut : ut.layout T = .Sized us ua) (hus : 0 < us) (hus2 : us ≤ I64_MAX) (hua : ElemAlign ua) (habiU : check_abi_compatibility ut ut = true)
    (pre : List Allocation) (xb eb : Bytes) (vx vq vE : Val BasicMemory)
    (hxb : xb.length = I.sz) (hX : TypedAt pre (I.ty xt) vx xb) (hd : I.Is 1 xb) (hP : TypedAt pre xt vq ((xb.drop I.fo).take xs))
    (heb : eb.length = es) (hE : TypedAt pre (.Tuple fl ⟨es, ea, none⟩ none) vE eb) (Q Q' : HeapPost)
    (hC : Fn2ToH o prog gp fp vp ns.rc_to_box__closure_0_ ⟨.Tuple fl ⟨es, ea, none⟩ none, es, ea⟩ ⟨xt, xs, I.al⟩ ⟨ut, us, ua⟩ eb ((xb.drop I.fo).take xs) pre Q)
    (hQ : ∀ (res : Bytes) (post L M junk : List Allocation), post.length = pre.length → res.length = us → Q res post (L ++ M) junk →
      ∃ (vu : Val BasicMemory) (ob : Bytes), ob.length = O.sz ∧
        (∀ L' : List Allocation, L'.length = (L ++ M).length →
          TypedAt (post ++ L' ++ junk) ut vu res ∧ TypedAt (post ++ L' ++ junk) (O.ty ut) (.Variant 1 (.Tuple [vu])) ob) ∧
        ∀ M' : List Allocation, M'.length = M.length → (∀ a ∈ M', a.live = false ∧ a.kind = .Stack) → Q' ob post L (M' ++ junk)) :
    Fn2ToH o prog gp fp vp ns.Option_map ⟨I.ty xt, I.sz, I.al⟩ ⟨.Tuple fl ⟨es, ea, none⟩ none, es, ea⟩ ⟨O.ty ut, O.sz, O.al⟩ xb eb pre Q' := by
  obtain ⟨Osz, Oal, Otoff, Otw, Ot0, Ou1, Ofo, Ots, Odd, Ocs⟩ := O
  obtain ⟨Isz, Ial, Itoff, Itw, It0, Iu1, Ifo, Its, Idd, Ics⟩ := I
  dsimp only [OptLay.ty, OptLay.Is] at *
  refine ⟨hp.Option_map, _, _, _, _, rfl, hb.Option_map, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2
  dsimp only at *
  obtain ⟨⟨pf, hpf⟩, f, lsf, blf, stf, rfl, hnf, HC⟩ := hC.append L
  replace hQ := fun res post M junk => hQ res post L M junk
  -- the return place is one of the caller's locals, which the closure leaves
  have hRp : ∀ p : List Allocation, p.length = pre.length → (p ++ L)[r]? = (pre ++ L)[r]? := fun p h => by
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right hrl, h]
  replace hX := hX.append L
  replace hE := hE.append L
  have hPT := (hP.append L).tuple1 hxt hIal.pos hxsa (by simp only [List.length_take, List.length_drop]; omega)
  replace hP := hP.append L
  clear hC
  generalize hA : pre ++ L = A at *
  subst hk
  obtain ⟨data, hsz0, hrl', hR⟩ := hslot.elim
  obtain ⟨t, htag, hbr⟩ := hd
  replace htag := fun (acc : Offset → Size → MachineM BasicMemory Bytes) => tagCase_known htag hbr acc
  clear hbr
  have hebs : (es = 0 ∧ eb = []) ∨ ((0 < eb.length ∧ eb ≠ []) ∧ es = eb.length) := by
    rcases eb with _ | ⟨b, eb⟩
    · exact .inl ⟨heb.symm, rfl⟩
    · exact .inr ⟨⟨Nat.succ_pos _, List.cons_ne_nil _ _⟩, heb.symm⟩
  clear heb
  subst hxb
  have hne : xb ≠ [] := List.ne_nil_of_length_pos hIsz
  obtain ⟨pl, hpl⟩ : ∃ pl, pl = (xb.drop Ifo).take xs := ⟨_, rfl⟩
  have hpll : pl.length = xs := by rw [hpl]; simp only [List.length_take, List.length_drop]; omega
  have hplx : ((xb.drop Ifo).take pl.length) = pl := by rw [hpll]; exact hpl.symm
  rw [← hpl] at hP hPT HC
  clear hpl
  subst hpll
  have hne5 : pl ≠ [] := List.ne_nil_of_length_pos hxs
  have a0 := hIal.pos
  have a1 := hIal.le
  have a2 := hIal.pow2
  have b0 := hOal.pos
  have b1 := hOal.le
  have b2 := hOal.pow2
  have c0 := hea.pos
  have c1 := hea.le
  have c2 := hea.pow2
  have d0 := hua.pos
  have d1 := hua.le
  have d2 := hua.pow2
  have hfoI : ((Ifo : Nat) : Int) % Ial = 0 := by exact_mod_cast hfoa
  have hx1a : (x1 + Ifo) % Ial = 0 := by rw [Int.add_emod, h1.1, hfoI]; simp
  have hrnd : Ifo ≤ (xb.length + Ial - 1) / Ial * Ial := by
    have e1 := Nat.div_add_mod (xb.length + Ial - 1) Ial
    have e2 := Nat.mod_lt (xb.length + Ial - 1) a0
    rw [Nat.mul_comm] at e1
    omega
  simp only [T, x86_64] at hxt hut
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hX
  obtain ⟨hdecP, hencP, hchkP, habiP, hretP⟩ := hP
  obtain ⟨hdecT, hencT, hchkT, habiT, hretT⟩ := hPT
  simp only [FnIn, FnAt, Map.get?] at hpf hnf
  rcases hebs with ⟨rfl, rfl⟩ | ⟨⟨hne3, hne4⟩, rfl⟩
  all_goals
    obtain ⟨hdecE, hencE, hchkE, habiE, hretE⟩ := hE
    minirust_open hb hp
    minirust_facts
    simp only [callFrame2, soloMachine, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, Array.replicate,
      List.replicate_succ, List.replicate_zero] at ⊢
    minirust_walk_to [MiniRust.fn2]
    dsimp only [Run2H] at HC
    minirust_call_h HC entering 3
    obtain ⟨res, post, junk, acc', c', e1, e2, ⟨p, hpl, rfl, hq⟩, rfl⟩ := hexit
    dsimp only at e1 e2
    have hR2 := (hRp p hpl).trans hR
    obtain ⟨vu, ob, hob, hTy, hq'⟩ := hQ res p _ junk hpl e2 hq
    clear hq
    have hU : ∀ X : List Allocation, X.length = 10 → TypedAt (p ++ L ++ X ++ junk) ut vu res ∧ TypedAt (p ++ L ++ X ++ junk)
        (.Enum [(0, .mk (.Tuple [] ⟨Osz, Oal, none⟩ none) [(Otoff, ⟨.Unsigned, Otw⟩, Ot0)]), (1, .mk (.Tuple [(Ofo, ut)] ⟨Osz, Oal, none⟩ none) Ots)] ⟨.Signed, 8⟩
          (.Branch Otoff ⟨.Unsigned, Otw⟩ Odd (((Ot0, Ou1), .Known 0) :: Ocs)) Osz Oal) (.Variant 1 (.Tuple [vu])) ob := fun X hX => by
      have := hTy (L ++ X) (by simp [hX])
      simpa only [List.append_assoc] using this
    clear hTy
    have hBl : (p ++ L).length = A.length := by rw [← hA]; simp only [List.length_append, hpl]
    generalize hB : p ++ L = B at *
    have hrB : r < B.length := by omega
    clear hrl' hR hslot hRp hchk hchkP hchkT hchkE
    rw [← hBl]
    clear hBl hA
    obtain ⟨⟨hdecU, hencU, -, habiU', hretU⟩, ⟨hdecV, hencV, -, habiV, hretV⟩⟩ := hU (List.replicate 10 ⟨#[], 0, 1, .Stack, true, ()⟩) rfl
    have hcU := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => (hU [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] rfl).1.check []
    have hcV := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => (hU [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] rfl).2.check []
    clear hU
    simp only [List.length_append, List.length_cons, List.length_nil] at hq'
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at hcU hcV
    rw [List.set_append_right _ _ (by omega), show B.length + 6 - B.length = 6 by omega]
    simp only [List.set_cons_succ, List.set_cons_zero, soloMachine, List.append_assoc, List.cons_append, List.nil_append] at ⊢
    have hob' : ob ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hres' : res ≠ [] := List.ne_nil_of_length_pos (by omega)
    subst hob
    subst e2
    minirust_facts
    minirust_walk_to []
    refine Reaches.here (M := BasicMemory) ?_
    refine Exists.intro ob (Exists.intro p ?_)
    apply Exists.intro; apply Exists.intro; apply Exists.intro
    refine ⟨hpl, rfl, ?_, ?_⟩
    on_goal 2 =>
      rw [hB]
      simp only [soloMachine, List.append_assoc, List.cons_append, List.nil_append] at ⊢
      with_reducible rfl
    on_goal 1 => exact hq' [_, _, _, _, _, _, _, _, _, _] rfl (by simp)

end

end MiniRust.Library
