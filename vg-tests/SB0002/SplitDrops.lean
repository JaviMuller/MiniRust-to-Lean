import MiniRustLean.Library.Drop.Owned
import MiniRustLean.Proof.ClosureCall
import MiniRustLean.Proof.Drop
import SB0002.SplitBase

/-! SB-0002: the drops at the end. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Spl.Names}

/-- **From block 43 to 68**: no child of the rope is left to drop. -/
theorem spl_kids (hb : Spl.Body prog ns) (hp : Spl.Ptrs fp ns)
    {c : List Nat} {pre : List Allocation} {t1 t2 : T} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {ub : Option BbName}
    {r : Nat} {raddr : Int} {out : String} {M : Machine BasicMemory} (hM : At43 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M) :
    Reaches o (At68 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M := by
  obtain ⟨A, B, a, J, acc, ch, b1, b2, cap, n, W, pv, pl, pr, v, f86, f87, f89, f90, f92, hA, hB, hAl, hJ, hm0, hm1, e86, e87, e89, e90, e92, hF, hO1, hO2, own, rfl⟩ := hM
  obtain ⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩ := a
  obtain ⟨m0, m1, m2, m36, m58, m62, m79, m86, m87, m88, m89, m90, m91, m92, m93, m94, m95, m96, m97, m98, m99, m100, m102, m104, m105, m107, m109, m110, m112, m114, m115, m117, m119, m120, m122, m124, m125, m127, m129, m130, m131, m132, m133, m134, m135, m136, m138, m139, m141, m142, m144, m145, m147, m148, m150, m151, m153, m154, m156, m157, m158, m159, m160, m161, m162, m163, m164, m165⟩ := B
  have a1 := hA.h1; have a86 := hA.h86; have a87 := hA.h87; have a89 := hA.h89; have a90 := hA.h90; have a92 := hA.h92; have a132 := hA.h132; have a134 := hA.h134
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
  obtain ⟨s0, s1, s2, s36, s58, s62, s79, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s102, s104, s105, s107, s109, s110, s112, s114, s115, s117, s119, s120, s122, s124, s125, s127, s129, s130, s131, s132, s133, s134, s135, s136, s138, s139, s141, s142, s144, s145, s147, s148, s150, s151, s153, s154, s156, s157, s158, s159, s160, s161, s162, s163, s164, s165⟩ := hB
  dsimp only at *
  subst hm0 hm1 e86 e87 e89 e90 e92
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := cells8 s132
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, rfl⟩ := cells8 s134
  clear s1 s86 s87 s89 s90 s92 s132 s134
  minirust_open hb hp
  minirust_facts
  simp only [splMemB, splFr, soloMachine, flagB] at own ⊢
  have wl := optPtr_eight pl
  have wr := optPtr_eight pr
  cases hF
  case' leaf => clear wl wr
  case' left0 => clear wr; obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := wl
  case' left1 => clear wr; obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := wl
  case' right0 => clear wl; obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := wr
  case' right1 => clear wl; obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := wr
  case' whole => obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := wl; obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, hs⟩ := wr
  all_goals (
    (try simp only [nodeB, vecHdr, hpv, hq, hs] at own ⊢)
    (try simp only [nodeB, vecHdr, hpv, hq] at own ⊢)
    (try simp only [nodeB, vecHdr, hpv] at own ⊢)
    simp only [optPtrBytes, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ite_true, ite_false] at own ⊢
    minirust_facts
    minirust_walk_to_block 68 0
    try norm_goal
    refine Reaches.here (M := BasicMemory) ?_
    refine At68.intro (A := A) (J := J) (a := ⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩) (B := ⟨b1 ++ b2, _, m2, m36, m58, m62, m79, [.Init (if f86 = true then 1 else 0) none], _, m88, _, _, m91, _, m93, m94, m95, m96, m97, m98, m99, m100, m102, m104, m105, m107, m109, m110, m112, m114, m115, m117, m119, m120, m122, m124, m125, m127, m129, m130, m131, _, m133, _, m135, m136, m138, m139, m141, m142, m144, m145, m147, m148, m150, m151, m153, m154, m156, m157, m158, m159, m160, m161, m162, m163, m164, m165⟩) rfl
      (Own.step own (fun i hi => ?_) ?_) rfl rfl rfl rfl hA ⟨s0, rfl, s2, s36, s58, s62, s79, rfl, rfl, s88, rfl, rfl, s91, rfl, s93, s94, s95, s96, s97, s98, s99, s100, s102, s104, s105, s107, s109, s110, s112, s114, s115, s117, s119, s120, s122, s124, s125, s127, s129, s130, s131, rfl, s133, rfl, s135, s136, s138, s139, s141, s142, s144, s145, s147, s148, s150, s151, s153, s154, s156, s157, s158, s159, s160, s161, s162, s163, s164, s165⟩ hAl hJ hO1 hO2
    · rw [splMemB, List.getElem?_append_left (by omega)]; first | done | rw [List.getElem?_append_left (by omega)]
    · simp only [splMemB]; same_heap)


/-- **From block 68 to 60**: the rope's `Vec` is dropped if it is still there. -/
theorem spl_vec (hb : Spl.Body prog ns) (hp : Spl.Ptrs fp ns) (hD : ∀ v, DropsV o prog gp fp vp ns.ptr_drop_in_place_9 24 (vecR v))
    {c : List Nat} {pre : List Allocation} {t1 t2 : T} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {ub : Option BbName}
    {r : Nat} {raddr : Int} {out : String} {M : Machine BasicMemory} (hM : At68 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M) :
    Reaches o (At60 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M := by
  obtain ⟨A, B, a, J, acc, ch, b1, b2, vb, rb, v, f86, hA, hB, hAl, hJ, hm0, hm1, hvb, e86, hO1, hO2, own, rfl⟩ := hM
  obtain ⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩ := a
  obtain ⟨m0, m1, m2, m36, m58, m62, m79, m86, m87, m88, m89, m90, m91, m92, m93, m94, m95, m96, m97, m98, m99, m100, m102, m104, m105, m107, m109, m110, m112, m114, m115, m117, m119, m120, m122, m124, m125, m127, m129, m130, m131, m132, m133, m134, m135, m136, m138, m139, m141, m142, m144, m145, m147, m148, m150, m151, m153, m154, m156, m157, m158, m159, m160, m161, m162, m163, m164, m165⟩ := B
  have a1 := hA.h1; have a86 := hA.h86; have a87 := hA.h87
  obtain ⟨s0, s1, s2, s36, s58, s62, s79, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s102, s104, s105, s107, s109, s110, s112, s114, s115, s117, s119, s120, s122, s124, s125, s127, s129, s130, s131, s132, s133, s134, s135, s136, s138, s139, s141, s142, s144, s145, s147, s148, s150, s151, s153, s154, s156, s157, s158, s159, s160, s161, s162, s163, s164, s165⟩ := hB
  dsimp only at hm0 hm1 e86 a1 a86 a87 s1
  subst hm0 hm1 e86
  obtain ⟨z87, rfl⟩ := List.length_eq_one_iff.mp s87
  have hl1 := s1
  rw [List.length_append] at hl1
  minirust_open hb hp
  minirust_facts
  simp only [splMemB, splFr, soloMachine, flagB] at own ⊢
  cases f86
  · simp only [Bool.false_eq_true, ite_false, List.nil_append] at own ⊢
    minirust_walk_to_block 60 0
    try norm_goal
    refine Reaches.here (M := BasicMemory) ?_
    refine At60.intro (A := A) (J := J) (a := ⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩) (B := ⟨b1 ++ b2, vb ++ rb, m2, m36, m58, m62, m79, [.Init 0 none], [.Init 0 none], m88, m89, m90, m91, m92, m93, m94, m95, m96, m97, m98, m99, m100, m102, m104, m105, m107, m109, m110, m112, m114, m115, m117, m119, m120, m122, m124, m125, m127, m129, m130, m131, m132, m133, m134, m135, m136, m138, m139, m141, m142, m144, m145, m147, m148, m150, m151, m153, m154, m156, m157, m158, m159, m160, m161, m162, m163, m164, m165⟩) rfl
      (Own.step own (fun i hi => ?_) ?_) rfl hA ⟨s0, s1, s2, s36, s58, s62, s79, s86, rfl, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s102, s104, s105, s107, s109, s110, s112, s114, s115, s117, s119, s120, s122, s124, s125, s127, s129, s130, s131, s132, s133, s134, s135, s136, s138, s139, s141, s142, s144, s145, s147, s148, s150, s151, s153, s154, s156, s157, s158, s159, s160, s161, s162, s163, s164, s165⟩ hAl hJ hO1 hO2
    · rw [splMemB, List.getElem?_append_left (by omega)]; first | done | rw [List.getElem?_append_left (by omega)]
    · simp only [splMemB]; same_heap
  · simp only [ite_true, List.cons_append, List.nil_append] at own ⊢
    minirust_walk_to_block 67 0
    try simp only [soloMachine]
    own_mem own
    obtain ⟨M, hG, ⟨_, hS⟩, hO⟩ := Own.glue own (hD v) (kx := A.length + 1) (ax := x1) 0 (by minirust_lookup; rfl)
      (by simp only [List.length_append, BoxAddr]; omega) (by omega) (by simp only [List.length_append]; omega) (by simp [hvb])
    clear own
    segs hS caller hP
    obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hG
    replace hc1 := hc1 []
    simp only [List.append_nil, Nat.cast_zero, Int.add_zero] at hc1
    simp only [FnIn, FnAt, Map.get?] at hf1 hp1
    have hPl := hP.1
    minirust_facts
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hc1 entering 2
    check_ok
    have own := hO _ (by assumption)
    norm_exit at own
    try norm_goal
    rw [← hPl]
    refine Reaches.here (M := BasicMemory) ?_
    refine At60.intro (A := _) (J := _) (a := ⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩) (B := ⟨b1 ++ b2, vb ++ rb, m2, m36, m58, m62, m79, [.Init 1 none], [.Init 0 none], m88, m89, m90, m91, m92, m93, m94, m95, m96, m97, m98, m99, m100, m102, m104, m105, m107, m109, m110, m112, m114, m115, m117, m119, m120, m122, m124, m125, m127, m129, m130, m131, m132, m133, m134, m135, m136, m138, m139, m141, m142, m144, m145, m147, m148, m150, m151, m153, m154, m156, m157, m158, m159, m160, m161, m162, m163, m164, m165⟩) rfl
      (Own.step own (fun i hi => ?_) ?_) rfl hA ⟨s0, s1, s2, s36, s58, s62, s79, s86, rfl, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s102, s104, s105, s107, s109, s110, s112, s114, s115, s117, s119, s120, s122, s124, s125, s127, s129, s130, s131, s132, s133, s134, s135, s136, s138, s139, s141, s142, s144, s145, s147, s148, s150, s151, s153, s154, s156, s157, s158, s159, s160, s161, s162, s163, s164, s165⟩ (hPl.trans hAl) (by no_stack) hO1 hO2
    · rw [splMemB, List.getElem?_append_left (by omega)]; first | done | rw [List.getElem?_append_left (by omega)]
    · simp only [splMemB]; same_heap

end MiniRust.VGTest.SB0002
