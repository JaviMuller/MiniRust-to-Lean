import MiniRustStd.Drop.Owned
import MiniRustTools.Calls.Basic
import SB0002.Base
import SB0002.SplitBase
import MiniRustTools.Speed.Stage

/-! SB-0002: the return. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

attribute [local minirust_simps] take_all nil96 store96

/-- **The return.** -/
abbrev spl_return_G : Prop :=
  ∀ {o : Oracle}
    {prog : Program}
    {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)}
    {ns : Spl.Names}
    (hb : Spl.Body prog ns)
    (hp : Spl.Ptrs fp ns)
    {c : List Nat}
    {pre : List Allocation}
    (hh : ∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap)
    {t1 t2 : T}
    {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)}
    {nb : BbName}
    {ub : Option BbName}
    {r : Nat}
    {raddr : Int}
    {out : String}
    (hslot : RetSlot pre r raddr 96 8)
    (hr : LocalAddr raddr 8 96)
    {M : Machine BasicMemory}
    (hM : At60 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M),
    Reaches o (CallExitO prog gp fp vp c pre r raddr (fun bs es => ∃ b1 b2, bs = b1 ++ b2 ∧ es = [(ropeR t1, b1), (ropeR t2, b2)]) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M

noncomputable def spl_return_1 : Stage spl_return_G := by
  stage =>
    intro o prog gp fp vp ns hb hp c pre hh t1 t2 cf callers nb ub r raddr out hslot hr M hM
    obtain ⟨A, B, a, J, acc, ch, b1, b2, hA, hB, hAl, hJ, hm0, hO1, hO2, own, rfl⟩ := hM
    have hP := Own.seg own hh hAl
    have hPl := hP.1
    obtain ⟨d, hds, hrl, hR⟩ := hslot.elim
    have hR2 := Seg.slot hP hR rfl
    obtain ⟨v1, tt1⟩ := Own.typed own t1 b1 hO1 (by simp)
    obtain ⟨v2, tt2⟩ := Own.typed own t2 b2 hO2 (by simp)
    have l1 := Own.len48 own t1 b1 (by simp)
    have l2 := Own.len48 own t2 b2 (by simp)
    have tp := pair_typedH' tt1 tt2 l1 l2
    clear tt1 tt2
    obtain ⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩ := a
    obtain ⟨m0, m1, m2, m36, m58, m62, m79, m86, m87, m88, m89, m90, m91, m92, m93, m94, m95, m96, m97, m98, m99, m100, m102, m104, m105, m107, m109, m110, m112, m114, m115, m117, m119, m120, m122, m124, m125, m127, m129, m130, m131, m132, m133, m134, m135, m136, m138, m139, m141, m142, m144, m145, m147, m148, m150, m151, m153, m154, m156, m157, m158, m159, m160, m161, m162, m163, m164, m165⟩ := B
    have e0 := hA.h0
    clear hA
    obtain ⟨s0, s1, s2, s36, s58, s62, s79, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s102, s104, s105, s107, s109, s110, s112, s114, s115, s117, s119, s120, s122, s124, s125, s127, s129, s130, s131, s132, s133, s134, s135, s136, s138, s139, s141, s142, s144, s145, s147, s148, s150, s151, s153, s154, s156, s157, s158, s159, s160, s161, s162, s163, s164, s165⟩ := hB
    dsimp only at hm0
    subst hm0
    minirust_open hb hp
    minirust_facts
    have lb : (b1 ++ b2).length = 96 := by rw [List.length_append, l1, l2]
    have hbb : ∃ b1' b2' : Bytes, b1 ++ b2 = b1' ++ b2' ∧ [(ropeR t1, b1), (ropeR t2, b2)] = [(ropeR t1, b1'), (ropeR t2, b2')] := ⟨b1, b2, rfl, rfl⟩
    revert own tp lb hbb
    generalize [(ropeR t1, b1), (ropeR t2, b2)] = es
    generalize b1 ++ b2 = bb
    intro own tp lb hbb
    simp only [splMemB, splFr, soloMachine] at own tp ⊢
    minirust_run 60


theorem spl_return_2e : spl_return_1.1 := by
  stage_intro spl_return_1
  at_exit
  refine ⟨bb, es, _, _, _, hbb, ?_, rfl⟩
  have hP' := Seg.slot hP hR rfl
  refine Own.exit' (Own.ret own hR rfl ?_ ?_ ?_ (by rfl) ?_) ?_ ?_
  · exact fun hc => by have := hh r hc _ hR; cases this
  · intro i hi hne
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_append_left (by omega), List.getElem?_set_ne (Ne.symm hne)]
  · rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_self (by omega), store96 hds lb]
  · refine SameHeap.ret hP' rfl (by rfl) ?_
    same_heap
  · simp only [List.length_set]; omega
  · no_stack

/-- The theorem. -/
theorem spl_return : spl_return_G :=
  spl_return_1.2 spl_return_2e

end MiniRust.VGTest.SB0002
