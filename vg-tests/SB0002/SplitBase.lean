import MiniRustLean.Library.Drop.BoxGlue
import MiniRustLean.Library.Option.Box
import MiniRustLean.Proof.ClosureCall
import SB0002.Base
import SB0002.Glue
import SB0002.Values

/-! SB-0002: the locals and the states of `split`, trees, and lemmas about owned values. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The addresses of `split`'s arguments and of the locals that live from its start. -/
structure SplA where
  (x0 x1 x2 v36 v58 v62 v79 v86 v87 v88 v89 v90 v91 v92 v93 v94 v95 v96 v97 v98 v99 v100 v101 v102 v103 v104 v105 v106 v107 v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v120 v121 v122 v123 v124 v125 v126 v127 v128 v129 v130 v131 v132 v133 v134 v135 v136 v137 v138 v139 v140 v141 v142 v143 v144 v145 v146 v147 v148 v149 v150 v151 v152 v153 v154 v155 v156 v157 v158 v159 v160 v161 v162 v163 v164 v165 : Int)
structure SplA.Ok (a : SplA) : Prop where
  h0 : LocalAddr a.x0 8 96
  h1 : LocalAddr a.x1 8 48
  h2 : LocalAddr a.x2 8 8
  h36 : LocalAddr a.v36 8 8
  h58 : LocalAddr a.v58 8 16
  h62 : LocalAddr a.v62 8 8
  h79 : LocalAddr a.v79 8 8
  h86 : LocalAddr a.v86 1 1
  h87 : LocalAddr a.v87 1 1
  h88 : LocalAddr a.v88 1 1
  h89 : LocalAddr a.v89 1 1
  h90 : LocalAddr a.v90 1 1
  h91 : LocalAddr a.v91 1 1
  h92 : LocalAddr a.v92 1 1
  h93 : LocalAddr a.v93 1 1
  h94 : LocalAddr a.v94 1 1
  h95 : LocalAddr a.v95 1 1
  h96 : LocalAddr a.v96 1 1
  h97 : LocalAddr a.v97 1 1
  h98 : LocalAddr a.v98 1 1
  h99 : LocalAddr a.v99 1 1
  h100 : LocalAddr a.v100 8 8
  h101 : LocalAddr a.v101 1 0
  h102 : LocalAddr a.v102 8 8
  h103 : LocalAddr a.v103 1 0
  h104 : LocalAddr a.v104 8 8
  h105 : LocalAddr a.v105 8 8
  h106 : LocalAddr a.v106 1 0
  h107 : LocalAddr a.v107 8 8
  h108 : LocalAddr a.v108 1 0
  h109 : LocalAddr a.v109 8 8
  h110 : LocalAddr a.v110 8 8
  h111 : LocalAddr a.v111 1 0
  h112 : LocalAddr a.v112 8 8
  h113 : LocalAddr a.v113 1 0
  h114 : LocalAddr a.v114 8 8
  h115 : LocalAddr a.v115 8 8
  h116 : LocalAddr a.v116 1 0
  h117 : LocalAddr a.v117 8 8
  h118 : LocalAddr a.v118 1 0
  h119 : LocalAddr a.v119 8 8
  h120 : LocalAddr a.v120 8 8
  h121 : LocalAddr a.v121 1 0
  h122 : LocalAddr a.v122 8 8
  h123 : LocalAddr a.v123 1 0
  h124 : LocalAddr a.v124 8 8
  h125 : LocalAddr a.v125 8 8
  h126 : LocalAddr a.v126 1 0
  h127 : LocalAddr a.v127 8 8
  h128 : LocalAddr a.v128 1 0
  h129 : LocalAddr a.v129 8 8
  h130 : LocalAddr a.v130 8 8
  h131 : LocalAddr a.v131 8 8
  h132 : LocalAddr a.v132 8 8
  h133 : LocalAddr a.v133 8 8
  h134 : LocalAddr a.v134 8 8
  h135 : LocalAddr a.v135 8 8
  h136 : LocalAddr a.v136 8 8
  h137 : LocalAddr a.v137 1 0
  h138 : LocalAddr a.v138 8 8
  h139 : LocalAddr a.v139 8 8
  h140 : LocalAddr a.v140 1 0
  h141 : LocalAddr a.v141 8 8
  h142 : LocalAddr a.v142 8 8
  h143 : LocalAddr a.v143 1 0
  h144 : LocalAddr a.v144 8 8
  h145 : LocalAddr a.v145 8 8
  h146 : LocalAddr a.v146 1 0
  h147 : LocalAddr a.v147 8 8
  h148 : LocalAddr a.v148 8 8
  h149 : LocalAddr a.v149 1 0
  h150 : LocalAddr a.v150 8 8
  h151 : LocalAddr a.v151 8 8
  h152 : LocalAddr a.v152 1 0
  h153 : LocalAddr a.v153 8 8
  h154 : LocalAddr a.v154 8 8
  h155 : LocalAddr a.v155 1 0
  h156 : LocalAddr a.v156 8 8
  h157 : LocalAddr a.v157 8 8
  h158 : LocalAddr a.v158 8 8
  h159 : LocalAddr a.v159 8 8
  h160 : LocalAddr a.v160 8 8
  h161 : LocalAddr a.v161 8 8
  h162 : LocalAddr a.v162 8 8
  h163 : LocalAddr a.v163 8 8
  h164 : LocalAddr a.v164 8 8
  h165 : LocalAddr a.v165 8 8

/-- `split`'s memory after its first statements; `b`: the rope's bytes, `i`: the position. -/
def splMem (pre : List Allocation) (b : Bytes) (i : Int) (a : SplA) (J : List Allocation) : List Allocation :=
  pre ++ ⟨Array.replicate 96 .Uninit, a.x0, 8, .Stack, true, ()⟩ :: ⟨b.toArray, a.x1, 8, .Stack, true, ()⟩ :: ⟨(u64Bytes i), a.x2, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v36, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 16 .Uninit, a.v58, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v62, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v79, 8, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a.v86, 1, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a.v87, 1, .Stack, true, ()⟩ :: 
    ⟨#[.Init 1 none], a.v88, 1, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a.v89, 1, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a.v90, 1, .Stack, true, ()⟩ :: 
    ⟨#[.Init 1 none], a.v91, 1, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a.v92, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a.v93, 1, .Stack, true, ()⟩ :: 
    ⟨#[.Init 0 none], a.v94, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a.v95, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a.v96, 1, .Stack, true, ()⟩ :: 
    ⟨#[.Init 0 none], a.v97, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a.v98, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a.v99, 1, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v100, 8, .Stack, true, ()⟩ :: ⟨#[], a.v101, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v102, 8, .Stack, true, ()⟩ :: 
    ⟨#[], a.v103, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v104, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v105, 8, .Stack, true, ()⟩ :: 
    ⟨#[], a.v106, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v107, 8, .Stack, true, ()⟩ :: ⟨#[], a.v108, 1, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v109, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v110, 8, .Stack, true, ()⟩ :: ⟨#[], a.v111, 1, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v112, 8, .Stack, true, ()⟩ :: ⟨#[], a.v113, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v114, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v115, 8, .Stack, true, ()⟩ :: ⟨#[], a.v116, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v117, 8, .Stack, true, ()⟩ :: 
    ⟨#[], a.v118, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v119, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v120, 8, .Stack, true, ()⟩ :: 
    ⟨#[], a.v121, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v122, 8, .Stack, true, ()⟩ :: ⟨#[], a.v123, 1, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v124, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v125, 8, .Stack, true, ()⟩ :: ⟨#[], a.v126, 1, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v127, 8, .Stack, true, ()⟩ :: ⟨#[], a.v128, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v129, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v130, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v131, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v132, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v133, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v134, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v135, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v136, 8, .Stack, true, ()⟩ :: ⟨#[], a.v137, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v138, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v139, 8, .Stack, true, ()⟩ :: ⟨#[], a.v140, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v141, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v142, 8, .Stack, true, ()⟩ :: ⟨#[], a.v143, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v144, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v145, 8, .Stack, true, ()⟩ :: ⟨#[], a.v146, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v147, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v148, 8, .Stack, true, ()⟩ :: ⟨#[], a.v149, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v150, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v151, 8, .Stack, true, ()⟩ :: ⟨#[], a.v152, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v153, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v154, 8, .Stack, true, ()⟩ :: ⟨#[], a.v155, 1, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v156, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v157, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v158, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v159, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v160, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v161, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v162, 8, .Stack, true, ()⟩ :: 
    ⟨Array.replicate 8 .Uninit, a.v163, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v164, 8, .Stack, true, ()⟩ :: ⟨Array.replicate 8 .Uninit, a.v165, 8, .Stack, true, ()⟩ :: J

/-- `split`'s frame in block `bl`, with the locals `ls` after those. -/
def splFr (ns : Spl.Names) (bl n : Nat) (a : SplA) (ls : List (LocalName × ThinPointer BasicProvenance)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := Spl.Rope_split ns
    locals := (⟨0⟩, ⟨a.x0, some (⟨n⟩, ())⟩) :: (⟨1⟩, ⟨a.x1, some (⟨n + 1⟩, ())⟩) :: (⟨2⟩, ⟨a.x2, some (⟨n + 2⟩, ())⟩) :: (⟨36⟩, ⟨a.v36, some (⟨n + 3⟩, ())⟩) :: 
      (⟨58⟩, ⟨a.v58, some (⟨n + 4⟩, ())⟩) :: (⟨62⟩, ⟨a.v62, some (⟨n + 5⟩, ())⟩) :: (⟨79⟩, ⟨a.v79, some (⟨n + 6⟩, ())⟩) :: (⟨86⟩, ⟨a.v86, some (⟨n + 7⟩, ())⟩) :: 
      (⟨87⟩, ⟨a.v87, some (⟨n + 8⟩, ())⟩) :: (⟨88⟩, ⟨a.v88, some (⟨n + 9⟩, ())⟩) :: (⟨89⟩, ⟨a.v89, some (⟨n + 10⟩, ())⟩) :: (⟨90⟩, ⟨a.v90, some (⟨n + 11⟩, ())⟩) :: 
      (⟨91⟩, ⟨a.v91, some (⟨n + 12⟩, ())⟩) :: (⟨92⟩, ⟨a.v92, some (⟨n + 13⟩, ())⟩) :: (⟨93⟩, ⟨a.v93, some (⟨n + 14⟩, ())⟩) :: (⟨94⟩, ⟨a.v94, some (⟨n + 15⟩, ())⟩) :: 
      (⟨95⟩, ⟨a.v95, some (⟨n + 16⟩, ())⟩) :: (⟨96⟩, ⟨a.v96, some (⟨n + 17⟩, ())⟩) :: (⟨97⟩, ⟨a.v97, some (⟨n + 18⟩, ())⟩) :: (⟨98⟩, ⟨a.v98, some (⟨n + 19⟩, ())⟩) :: 
      (⟨99⟩, ⟨a.v99, some (⟨n + 20⟩, ())⟩) :: (⟨100⟩, ⟨a.v100, some (⟨n + 21⟩, ())⟩) :: (⟨101⟩, ⟨a.v101, some (⟨n + 22⟩, ())⟩) :: (⟨102⟩, ⟨a.v102, some (⟨n + 23⟩, ())⟩) :: 
      (⟨103⟩, ⟨a.v103, some (⟨n + 24⟩, ())⟩) :: (⟨104⟩, ⟨a.v104, some (⟨n + 25⟩, ())⟩) :: (⟨105⟩, ⟨a.v105, some (⟨n + 26⟩, ())⟩) :: (⟨106⟩, ⟨a.v106, some (⟨n + 27⟩, ())⟩) :: 
      (⟨107⟩, ⟨a.v107, some (⟨n + 28⟩, ())⟩) :: (⟨108⟩, ⟨a.v108, some (⟨n + 29⟩, ())⟩) :: (⟨109⟩, ⟨a.v109, some (⟨n + 30⟩, ())⟩) :: (⟨110⟩, ⟨a.v110, some (⟨n + 31⟩, ())⟩) :: 
      (⟨111⟩, ⟨a.v111, some (⟨n + 32⟩, ())⟩) :: (⟨112⟩, ⟨a.v112, some (⟨n + 33⟩, ())⟩) :: (⟨113⟩, ⟨a.v113, some (⟨n + 34⟩, ())⟩) :: (⟨114⟩, ⟨a.v114, some (⟨n + 35⟩, ())⟩) :: 
      (⟨115⟩, ⟨a.v115, some (⟨n + 36⟩, ())⟩) :: (⟨116⟩, ⟨a.v116, some (⟨n + 37⟩, ())⟩) :: (⟨117⟩, ⟨a.v117, some (⟨n + 38⟩, ())⟩) :: (⟨118⟩, ⟨a.v118, some (⟨n + 39⟩, ())⟩) :: 
      (⟨119⟩, ⟨a.v119, some (⟨n + 40⟩, ())⟩) :: (⟨120⟩, ⟨a.v120, some (⟨n + 41⟩, ())⟩) :: (⟨121⟩, ⟨a.v121, some (⟨n + 42⟩, ())⟩) :: (⟨122⟩, ⟨a.v122, some (⟨n + 43⟩, ())⟩) :: 
      (⟨123⟩, ⟨a.v123, some (⟨n + 44⟩, ())⟩) :: (⟨124⟩, ⟨a.v124, some (⟨n + 45⟩, ())⟩) :: (⟨125⟩, ⟨a.v125, some (⟨n + 46⟩, ())⟩) :: (⟨126⟩, ⟨a.v126, some (⟨n + 47⟩, ())⟩) :: 
      (⟨127⟩, ⟨a.v127, some (⟨n + 48⟩, ())⟩) :: (⟨128⟩, ⟨a.v128, some (⟨n + 49⟩, ())⟩) :: (⟨129⟩, ⟨a.v129, some (⟨n + 50⟩, ())⟩) :: (⟨130⟩, ⟨a.v130, some (⟨n + 51⟩, ())⟩) :: 
      (⟨131⟩, ⟨a.v131, some (⟨n + 52⟩, ())⟩) :: (⟨132⟩, ⟨a.v132, some (⟨n + 53⟩, ())⟩) :: (⟨133⟩, ⟨a.v133, some (⟨n + 54⟩, ())⟩) :: (⟨134⟩, ⟨a.v134, some (⟨n + 55⟩, ())⟩) :: 
      (⟨135⟩, ⟨a.v135, some (⟨n + 56⟩, ())⟩) :: (⟨136⟩, ⟨a.v136, some (⟨n + 57⟩, ())⟩) :: (⟨137⟩, ⟨a.v137, some (⟨n + 58⟩, ())⟩) :: (⟨138⟩, ⟨a.v138, some (⟨n + 59⟩, ())⟩) :: 
      (⟨139⟩, ⟨a.v139, some (⟨n + 60⟩, ())⟩) :: (⟨140⟩, ⟨a.v140, some (⟨n + 61⟩, ())⟩) :: (⟨141⟩, ⟨a.v141, some (⟨n + 62⟩, ())⟩) :: (⟨142⟩, ⟨a.v142, some (⟨n + 63⟩, ())⟩) :: 
      (⟨143⟩, ⟨a.v143, some (⟨n + 64⟩, ())⟩) :: (⟨144⟩, ⟨a.v144, some (⟨n + 65⟩, ())⟩) :: (⟨145⟩, ⟨a.v145, some (⟨n + 66⟩, ())⟩) :: (⟨146⟩, ⟨a.v146, some (⟨n + 67⟩, ())⟩) :: 
      (⟨147⟩, ⟨a.v147, some (⟨n + 68⟩, ())⟩) :: (⟨148⟩, ⟨a.v148, some (⟨n + 69⟩, ())⟩) :: (⟨149⟩, ⟨a.v149, some (⟨n + 70⟩, ())⟩) :: (⟨150⟩, ⟨a.v150, some (⟨n + 71⟩, ())⟩) :: 
      (⟨151⟩, ⟨a.v151, some (⟨n + 72⟩, ())⟩) :: (⟨152⟩, ⟨a.v152, some (⟨n + 73⟩, ())⟩) :: (⟨153⟩, ⟨a.v153, some (⟨n + 74⟩, ())⟩) :: (⟨154⟩, ⟨a.v154, some (⟨n + 75⟩, ())⟩) :: 
      (⟨155⟩, ⟨a.v155, some (⟨n + 76⟩, ())⟩) :: (⟨156⟩, ⟨a.v156, some (⟨n + 77⟩, ())⟩) :: (⟨157⟩, ⟨a.v157, some (⟨n + 78⟩, ())⟩) :: (⟨158⟩, ⟨a.v158, some (⟨n + 79⟩, ())⟩) :: 
      (⟨159⟩, ⟨a.v159, some (⟨n + 80⟩, ())⟩) :: (⟨160⟩, ⟨a.v160, some (⟨n + 81⟩, ())⟩) :: (⟨161⟩, ⟨a.v161, some (⟨n + 82⟩, ())⟩) :: (⟨162⟩, ⟨a.v162, some (⟨n + 83⟩, ())⟩) :: 
      (⟨163⟩, ⟨a.v163, some (⟨n + 84⟩, ())⟩) :: (⟨164⟩, ⟨a.v164, some (⟨n + 85⟩, ())⟩) :: (⟨165⟩, ⟨a.v165, some (⟨n + 86⟩, ())⟩) :: ls
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨bl⟩, next_stmt := 0, extra := () }

end MiniRust.VGTest.SB0002

/-! `split` on trees, case by case. -/
namespace MiniRust.VGTest.SB0002
namespace T

variable {l r : T} {v : List Int} {w i : Nat}

theorem split_leaf : (node nil nil v w).split i = (leaf (v.take i), leaf (v.drop i)) := rfl
theorem split_lt0 (h : i < w) (hl : l.isNil = false) : (node l nil v w).split i = l.split i := by rw [T.split, hl]; simp [isNil, h]
theorem split_lt1 (h : i < w) (hr : r.isNil = false) : (node l r v w).split i = ((l.split i).1, (l.split i).2.cat r) := by simp [T.split, hr, h]
theorem split_gt0 (h : w < i) (hr : r.isNil = false) : (node nil r v w).split i = r.split (i - w) := by
  rw [T.split, hr]; simp [isNil, h, show ¬ i < w by omega]
theorem split_gt1 (h : w < i) (hl : l.isNil = false) : (node l r v w).split i = (l.cat (r.split (i - w)).1, (r.split (i - w)).2) := by
  simp [T.split, hl, h, show ¬ i < w by omega]
theorem split_zero (hr : r.isNil = false) : (node l r v 0).split 0 = (leaf [], node l r v 0) := by simp [T.split, hr]
theorem split_eq0 (h : w ≠ 0) (hl : l.isNil = false) : (node l nil v w).split w = (l, leaf []) := by rw [T.split, hl]; simp [isNil, h]
theorem split_eq1 (h : w ≠ 0) (hr : r.isNil = false) : (node l r v w).split w = (l, r) := by simp [T.split, hr, h]

/-- What each case of `split` knows of a well-formed node that is not a leaf. -/
theorem Wf.cases (h : (node l r v w).Wf) (hn : (l.isNil && r.isNil) = false) (hi : i ≤ (node l r v w).str.length) :
    v = [] ∧ w = l.str.length ∧ (node l r v w).str.length = w + r.str.length ∧ l.Wf ∧ r.Wf ∧
      (l.isNil = true → w = 0) ∧ (w = 0 → l.isNil = true) ∧ (r.isNil = true → i ≤ w) ∧ (w < i → i - w ≤ r.str.length) := by
  have hn' : ¬ (l = nil ∧ r = nil) := by rintro ⟨rfl, rfl⟩; simp [isNil] at hn
  obtain ⟨h1, h2, h3⟩ := h.weight hn'
  have h4 : (node l r v w).str.length = w + r.str.length := by rw [h3, List.length_append, h2]
  obtain ⟨-, h5, h6, h7, -⟩ := id h
  refine ⟨h1, h2, h4, h6, h7, fun h => ?_, fun h => ?_, fun h => ?_, fun _ => by omega⟩
  · rw [isNil_iff] at h; subst h; simpa [str] using h2
  · rw [h5 h]; rfl
  · rw [isNil_iff] at h; subst h; have h0 : (nil : T).str.length = 0 := rfl; omega

end T

/-- `leaf`s of parts of a short string. -/
theorem ok_leaf {v : List Int} (h : v.length < OBJECT_BYTES_SUP) : Ok (T.leaf v) := ⟨T.wf_leaf v, by rw [T.str_leaf]; exact h⟩

/-- The two halves are short when the rope is. -/
theorem T.split_short {t : T} {i : Nat} (h : t.Wf) (hi : i ≤ t.str.length) : (t.split i).1.str.length = i ∧ (t.split i).2.str.length = t.str.length - i := by
  obtain ⟨-, -, a3, a4⟩ := h.split hi
  rw [a3, a4, List.length_take, List.length_drop]; omega

theorem ok_cat {a b : T} (ha : a.Wf) (hb : b.Wf) (h : a.str.length + b.str.length < OBJECT_BYTES_SUP) : Ok (a.cat b) := by
  obtain ⟨h1, h2⟩ := ha.cat hb
  exact ⟨h1, by rw [h2, List.length_append]; exact h⟩

end MiniRust.VGTest.SB0002

/-! `split`: the library's functions it calls, small lemmas about owned memory, and the state at block 43, where all paths meet. -/
namespace MiniRust
open MiniRust.Library
open MiniRust.Entry (RepV LocalV GoodV)

/-- The box's allocation `k` is freed. -/
theorem Own.freed {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {k : Nat} {a : Int} {d : Bytes}
    (h : Own c pre X ((MiniRust.VGTest.SB0002.cellR k a d, []) :: es)) :
    X[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ (k < pre.length → k ∈ c) ∧
      ∀ J, (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → Own c pre (X.set k ⟨d.toArray, a, 8, .Heap, false, ()⟩ ++ J) es := by
  have hN : X[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ := by obtain ⟨S, h⟩ := h; obtain ⟨_, _, -, -, h1, -⟩ := h.holds; exact h1.2
  have hm : k < pre.length → k ∈ c := fun hk => by
    obtain ⟨S, h⟩ := h
    obtain ⟨_, _, hS, -, ⟨rfl, -⟩, -⟩ := h.holds
    exact (h.src k (by rw [hS]; simp)).elim id fun h => by omega
  have hkl := (List.getElem?_eq_some_iff.mp hN).1
  obtain ⟨c', ⟨rfl, -⟩, -, -, -, g5⟩ := h.dropped
  have e : killAll X [k] = X.set k ⟨d.toArray, a, 8, .Heap, false, ()⟩ := by
    apply List.ext_getElem?; intro i
    rw [killAll_getElem?]
    by_cases hi : k = i
    · subst hi; rw [List.getElem?_set_self hkl, hN]; simp
    · rw [List.getElem?_set_ne hi]; simp [Ne.symm hi]
  rw [e] at g5
  exact ⟨hN, hm, g5⟩

theorem Seg.stack {c : List Nat} : ∀ {n : Nat} {L M : List Allocation}, Seg c n L M → (∀ x ∈ L, x.kind = .Stack) → M = L
  | _, [], _, h, _ => h.nil
  | _, x :: L, _, h, hL => by
    obtain ⟨M', rfl, h'⟩ := h.cons (hL x (by simp))
    rw [Seg.stack h' fun y hy => hL y (by simp [hy])]

/-- The memory after a call that took heap allocations: the caller's part, the locals `L`, and the rest. -/
theorem Seg.mid {c : List Nat} {A L J M : List Allocation} (h : Seg c 0 (A ++ (L ++ J)) M) (hL : ∀ x ∈ L, x.kind = .Stack) (hJ : NoStack J) :
    ∃ A' J', M = A' ++ (L ++ J') ∧ A'.length = A.length ∧ NoStack J' := by
  obtain ⟨A', M1, rfl, h1, h2⟩ := h.app
  obtain ⟨L', J', rfl, h3, h4⟩ := h2.app
  obtain rfl := h3.stack hL
  exact ⟨A', J', rfl, h1.1, h4.noStack hJ⟩

end MiniRust

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## What `split` calls -/

/-- **`vec_subrange(&v, s, e)`** for a `Vec` in memory: a new `Vec` with the elements `s..e` (`sub_summary`). -/
def Subs (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (nU : Sub.Names) : Prop :=
  ∀ (v : List Int) (P : List Allocation) (ids : List Nat) (b dr : Bytes) (kx : Nat) (ax : Int) (kd : AllocationKind) (s e : Nat),
    vecR v P ids b → v.length < TWO_POW_31 → s ≤ e → e ≤ v.length →
    ∀ (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      P.length = k → RetSlot P r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      P[kx]? = some ⟨(b ++ dr).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax (24 + dr.length) →
      Reaches o (CallExitO prog gp fp vp [] P r raddr (fun bs es => es = [(vecR ((v.drop s).take (e - s)), bs)]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes e, x3, 8, .Stack, true, ()⟩])
          acc (callFrame3 (Sub.translation_vec_subrange nU) 12 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c)

/-- The functions that `split` calls. -/
structure SplLib (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Spl.Names) (nI : OptBoxIsNone.Names) (nW : OptBoxUnwrap.Names) (nB : BoxDrop.Names)
    (nV : VecNew.Names) (nN : VecLen.Names) (nL : Leaf.Names) (nK : Cat.Names) (nU : Sub.Names) : Prop where
  bI : OptBoxIsNone.Body prog nI 48
  pI : OptBoxIsNone.Ptrs fp nI
  eI : nI.Option_is_none = ns.Option_is_none
  bW : OptBoxUnwrap.Body prog nW 48
  pW : OptBoxUnwrap.Ptrs fp nW
  eW : nW.Option_unwrap = ns.Option_unwrap
  bB : BoxDrop.Body prog nB 48 ropeTy
  pB : BoxDrop.Ptrs fp nB
  eB : nB.Box_drop = ns.Box_drop
  bV : VecNew.Body prog nV 1
  pV : VecNew.Ptrs fp nV
  eV : nV.Vec_new = ns.Vec_new
  bN : VecLen.Body prog nN I64_MAX
  pN : VecLen.Ptrs fp nN
  eN : nN.Vec_len = ns.Vec_len
  bL : Leaf.Body prog nL
  pL : Leaf.Ptrs fp nL
  eL : nL.Rope_make_leaf = ns.Rope_make_leaf
  eN' : nN.Vec_len = nL.Vec_len
  bK : Cat.Body prog nK
  pK : Cat.Ptrs fp nK
  eK : nK.Rope_concat = ns.Rope_concat
  hK : ∀ a b, Ok a → Ok b → Concats o prog gp fp vp nK a b
  bU : Sub.Body prog nU
  pU : Sub.Ptrs fp nU
  eU : nU.translation_vec_subrange = ns.translation_vec_subrange
  hU : Subs o prog gp fp vp nU
  hD : ∀ v, DropsV o prog gp fp vp ns.ptr_drop_in_place_9 24 (vecR v)

/-! ## Values -/

/-- A pair of valid ropes. -/
theorem pair_typedH' {X : List Allocation} {v1 v2 : Val BasicMemory} {b1 b2 : Bytes} (h1 : TypedH X ropeTy v1 b1) (h2 : TypedH X ropeTy v2 b2)
    (l1 : b1.length = 48) (l2 : b2.length = 48) : TypedH X pairTy (.Tuple [v1, v2]) (b1 ++ b2) := by
  obtain ⟨v, h⟩ := TypedH.of_at (X := X) (ty := pairTy) (bs := b1 ++ b2) fun Z hZ => ⟨_, pair_typed (h1.at hZ) (h2.at hZ) l1 l2⟩
  have e := (pair_typed (h1.at (.refl X)) (h2.at (.refl X)) l1 l2).decode
  rw [h.decode] at e
  injection e with e; injection e with e
  exact e ▸ h

theorem Own.optTyped {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) (t : T) (b : Bytes) (he : (optR t, b) ∈ es) :
    ∃ v, TypedH X (optBoxTy 48 8) v b := by
  obtain ⟨_, h⟩ := h.has he
  exact optR_typed h
theorem Own.vecTyped {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) (v : List Int) (b : Bytes) (he : (vecR v, b) ∈ es) :
    ∃ w, TypedH X vecT w b := by
  obtain ⟨_, h⟩ := h.has he
  exact vecR_typed h
theorem Own.len24 {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) (v : List Int) (b : Bytes) (he : (vecR v, b) ∈ es) :
    b.length = 24 := by
  obtain ⟨_, h⟩ := h.has he
  exact vecR_length h

theorem Own.child {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) (t : T) (p : Option (Nat × Int))
    (he : (optR t, optPtrBytes p) ∈ es) (hp : ∀ k a, p = some (k, a) → BoxAddr a 48) : BoxTarget 48 X p := by
  obtain ⟨_, h⟩ := h.has he
  obtain ⟨p', e, h1, -⟩ := optR_ptr h
  have : p = p' := by
    refine Entry.optPtrBytes_inj e ?_ ?_
    · rcases p with _ | ⟨k, a⟩
      · trivial
      · have := hp k a rfl; exact ⟨by have := this.2.1; omega, by have := this.2.2; omega⟩
    · rcases p' with _ | ⟨k, a⟩
      · trivial
      · have := h1.1; exact ⟨by have := this.2.1; omega, by have := this.2.2; omega⟩
  exact this ▸ h1

/-- The allocation of a box that the function owns, in the caller's part `N` of the memory. -/
theorem Own.cellAt {c : List Nat} {pre N Y : List Allocation} {es : List (RepV × Bytes)} {k : Nat} {a : Int} {d : Bytes} (h : Own c pre (N ++ Y) es)
    (he : (cellR k a d, []) ∈ es) (hk : k < N.length) :
    N[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ ∀ h : k < N.length, N[k] = ⟨d.toArray, a, 8, .Heap, true, ()⟩ := by
  obtain ⟨_, h⟩ := h.has he
  have h1 : (N ++ Y)[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ := h.2
  rw [List.getElem?_append_left hk] at h1
  exact ⟨h1, fun h => (List.getElem?_eq_some_iff.mp h1).2⟩

end MiniRust.VGTest.SB0002

/-! The states of `split` where its paths meet: block 43, before the drops, and block 60, the return. Written by gen43.py. -/
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- What the locals hold that live from the start. -/
structure SplB where
  (m0 m1 m2 m36 m58 m62 m79 m86 m87 m88 m89 m90 m91 m92 m93 m94 m95 m96 m97 m98 m99 m100 m102 m104 m105 m107 m109 m110 m112 m114 m115 m117 m119 m120 m122 m124 m125 m127 m129 m130 m131 m132 m133 m134 m135 m136 m138 m139 m141 m142 m144 m145 m147 m148 m150 m151 m153 m154 m156 m157 m158 m159 m160 m161 m162 m163 m164 m165 : Bytes)
structure SplB.Ok (B : SplB) : Prop where
  h0 : B.m0.length = 96
  h1 : B.m1.length = 48
  h2 : B.m2.length = 8
  h36 : B.m36.length = 8
  h58 : B.m58.length = 16
  h62 : B.m62.length = 8
  h79 : B.m79.length = 8
  h86 : B.m86.length = 1
  h87 : B.m87.length = 1
  h88 : B.m88.length = 1
  h89 : B.m89.length = 1
  h90 : B.m90.length = 1
  h91 : B.m91.length = 1
  h92 : B.m92.length = 1
  h93 : B.m93.length = 1
  h94 : B.m94.length = 1
  h95 : B.m95.length = 1
  h96 : B.m96.length = 1
  h97 : B.m97.length = 1
  h98 : B.m98.length = 1
  h99 : B.m99.length = 1
  h100 : B.m100.length = 8
  h102 : B.m102.length = 8
  h104 : B.m104.length = 8
  h105 : B.m105.length = 8
  h107 : B.m107.length = 8
  h109 : B.m109.length = 8
  h110 : B.m110.length = 8
  h112 : B.m112.length = 8
  h114 : B.m114.length = 8
  h115 : B.m115.length = 8
  h117 : B.m117.length = 8
  h119 : B.m119.length = 8
  h120 : B.m120.length = 8
  h122 : B.m122.length = 8
  h124 : B.m124.length = 8
  h125 : B.m125.length = 8
  h127 : B.m127.length = 8
  h129 : B.m129.length = 8
  h130 : B.m130.length = 8
  h131 : B.m131.length = 8
  h132 : B.m132.length = 8
  h133 : B.m133.length = 8
  h134 : B.m134.length = 8
  h135 : B.m135.length = 8
  h136 : B.m136.length = 8
  h138 : B.m138.length = 8
  h139 : B.m139.length = 8
  h141 : B.m141.length = 8
  h142 : B.m142.length = 8
  h144 : B.m144.length = 8
  h145 : B.m145.length = 8
  h147 : B.m147.length = 8
  h148 : B.m148.length = 8
  h150 : B.m150.length = 8
  h151 : B.m151.length = 8
  h153 : B.m153.length = 8
  h154 : B.m154.length = 8
  h156 : B.m156.length = 8
  h157 : B.m157.length = 8
  h158 : B.m158.length = 8
  h159 : B.m159.length = 8
  h160 : B.m160.length = 8
  h161 : B.m161.length = 8
  h162 : B.m162.length = 8
  h163 : B.m163.length = 8
  h164 : B.m164.length = 8
  h165 : B.m165.length = 8

/-- `split`'s memory: the caller's part `A`, the locals that live from the start, and `J`. -/
def splMemB (A : List Allocation) (B : SplB) (a : SplA) (J : List Allocation) : List Allocation :=
  A ++ ⟨B.m0.toArray, a.x0, 8, .Stack, true, ()⟩ :: ⟨B.m1.toArray, a.x1, 8, .Stack, true, ()⟩ :: ⟨B.m2.toArray, a.x2, 8, .Stack, true, ()⟩ :: ⟨B.m36.toArray, a.v36, 8, .Stack, true, ()⟩ :: ⟨B.m58.toArray, a.v58, 8, .Stack, true, ()⟩ :: ⟨B.m62.toArray, a.v62, 8, .Stack, true, ()⟩ :: 
    ⟨B.m79.toArray, a.v79, 8, .Stack, true, ()⟩ :: ⟨B.m86.toArray, a.v86, 1, .Stack, true, ()⟩ :: ⟨B.m87.toArray, a.v87, 1, .Stack, true, ()⟩ :: ⟨B.m88.toArray, a.v88, 1, .Stack, true, ()⟩ :: ⟨B.m89.toArray, a.v89, 1, .Stack, true, ()⟩ :: ⟨B.m90.toArray, a.v90, 1, .Stack, true, ()⟩ :: 
    ⟨B.m91.toArray, a.v91, 1, .Stack, true, ()⟩ :: ⟨B.m92.toArray, a.v92, 1, .Stack, true, ()⟩ :: ⟨B.m93.toArray, a.v93, 1, .Stack, true, ()⟩ :: ⟨B.m94.toArray, a.v94, 1, .Stack, true, ()⟩ :: ⟨B.m95.toArray, a.v95, 1, .Stack, true, ()⟩ :: ⟨B.m96.toArray, a.v96, 1, .Stack, true, ()⟩ :: 
    ⟨B.m97.toArray, a.v97, 1, .Stack, true, ()⟩ :: ⟨B.m98.toArray, a.v98, 1, .Stack, true, ()⟩ :: ⟨B.m99.toArray, a.v99, 1, .Stack, true, ()⟩ :: ⟨B.m100.toArray, a.v100, 8, .Stack, true, ()⟩ :: ⟨#[], a.v101, 1, .Stack, true, ()⟩ :: ⟨B.m102.toArray, a.v102, 8, .Stack, true, ()⟩ :: 
    ⟨#[], a.v103, 1, .Stack, true, ()⟩ :: ⟨B.m104.toArray, a.v104, 8, .Stack, true, ()⟩ :: ⟨B.m105.toArray, a.v105, 8, .Stack, true, ()⟩ :: ⟨#[], a.v106, 1, .Stack, true, ()⟩ :: ⟨B.m107.toArray, a.v107, 8, .Stack, true, ()⟩ :: ⟨#[], a.v108, 1, .Stack, true, ()⟩ :: 
    ⟨B.m109.toArray, a.v109, 8, .Stack, true, ()⟩ :: ⟨B.m110.toArray, a.v110, 8, .Stack, true, ()⟩ :: ⟨#[], a.v111, 1, .Stack, true, ()⟩ :: ⟨B.m112.toArray, a.v112, 8, .Stack, true, ()⟩ :: ⟨#[], a.v113, 1, .Stack, true, ()⟩ :: ⟨B.m114.toArray, a.v114, 8, .Stack, true, ()⟩ :: 
    ⟨B.m115.toArray, a.v115, 8, .Stack, true, ()⟩ :: ⟨#[], a.v116, 1, .Stack, true, ()⟩ :: ⟨B.m117.toArray, a.v117, 8, .Stack, true, ()⟩ :: ⟨#[], a.v118, 1, .Stack, true, ()⟩ :: ⟨B.m119.toArray, a.v119, 8, .Stack, true, ()⟩ :: ⟨B.m120.toArray, a.v120, 8, .Stack, true, ()⟩ :: 
    ⟨#[], a.v121, 1, .Stack, true, ()⟩ :: ⟨B.m122.toArray, a.v122, 8, .Stack, true, ()⟩ :: ⟨#[], a.v123, 1, .Stack, true, ()⟩ :: ⟨B.m124.toArray, a.v124, 8, .Stack, true, ()⟩ :: ⟨B.m125.toArray, a.v125, 8, .Stack, true, ()⟩ :: ⟨#[], a.v126, 1, .Stack, true, ()⟩ :: 
    ⟨B.m127.toArray, a.v127, 8, .Stack, true, ()⟩ :: ⟨#[], a.v128, 1, .Stack, true, ()⟩ :: ⟨B.m129.toArray, a.v129, 8, .Stack, true, ()⟩ :: ⟨B.m130.toArray, a.v130, 8, .Stack, true, ()⟩ :: ⟨B.m131.toArray, a.v131, 8, .Stack, true, ()⟩ :: ⟨B.m132.toArray, a.v132, 8, .Stack, true, ()⟩ :: 
    ⟨B.m133.toArray, a.v133, 8, .Stack, true, ()⟩ :: ⟨B.m134.toArray, a.v134, 8, .Stack, true, ()⟩ :: ⟨B.m135.toArray, a.v135, 8, .Stack, true, ()⟩ :: ⟨B.m136.toArray, a.v136, 8, .Stack, true, ()⟩ :: ⟨#[], a.v137, 1, .Stack, true, ()⟩ :: ⟨B.m138.toArray, a.v138, 8, .Stack, true, ()⟩ :: 
    ⟨B.m139.toArray, a.v139, 8, .Stack, true, ()⟩ :: ⟨#[], a.v140, 1, .Stack, true, ()⟩ :: ⟨B.m141.toArray, a.v141, 8, .Stack, true, ()⟩ :: ⟨B.m142.toArray, a.v142, 8, .Stack, true, ()⟩ :: ⟨#[], a.v143, 1, .Stack, true, ()⟩ :: ⟨B.m144.toArray, a.v144, 8, .Stack, true, ()⟩ :: 
    ⟨B.m145.toArray, a.v145, 8, .Stack, true, ()⟩ :: ⟨#[], a.v146, 1, .Stack, true, ()⟩ :: ⟨B.m147.toArray, a.v147, 8, .Stack, true, ()⟩ :: ⟨B.m148.toArray, a.v148, 8, .Stack, true, ()⟩ :: ⟨#[], a.v149, 1, .Stack, true, ()⟩ :: ⟨B.m150.toArray, a.v150, 8, .Stack, true, ()⟩ :: 
    ⟨B.m151.toArray, a.v151, 8, .Stack, true, ()⟩ :: ⟨#[], a.v152, 1, .Stack, true, ()⟩ :: ⟨B.m153.toArray, a.v153, 8, .Stack, true, ()⟩ :: ⟨B.m154.toArray, a.v154, 8, .Stack, true, ()⟩ :: ⟨#[], a.v155, 1, .Stack, true, ()⟩ :: ⟨B.m156.toArray, a.v156, 8, .Stack, true, ()⟩ :: 
    ⟨B.m157.toArray, a.v157, 8, .Stack, true, ()⟩ :: ⟨B.m158.toArray, a.v158, 8, .Stack, true, ()⟩ :: ⟨B.m159.toArray, a.v159, 8, .Stack, true, ()⟩ :: ⟨B.m160.toArray, a.v160, 8, .Stack, true, ()⟩ :: ⟨B.m161.toArray, a.v161, 8, .Stack, true, ()⟩ :: ⟨B.m162.toArray, a.v162, 8, .Stack, true, ()⟩ :: 
    ⟨B.m163.toArray, a.v163, 8, .Stack, true, ()⟩ :: ⟨B.m164.toArray, a.v164, 8, .Stack, true, ()⟩ :: ⟨B.m165.toArray, a.v165, 8, .Stack, true, ()⟩ :: J

/-- A drop flag's byte. -/
abbrev flagB (f : Bool) : Bytes := [.Init (if f then 1 else 0) none]

/-- What the drop flags and the children's pointers are at block 43, on the paths of `split`: no child is left to drop. -/
inductive Flags : (f87 f89 f90 f92 : Bool) → (pl pr : Option (Nat × Int)) → Prop
  | leaf : Flags true true true true none none
  | left0 (f92 : Bool) (pl : Option (Nat × Int)) : Flags true true false f92 pl none
  | left1 (f92 : Bool) (pl : Option (Nat × Int)) (k : Nat) (a : Int) : BoxAddr a 48 → Flags true false false f92 pl (some (k, a))
  | right0 (f89 : Bool) (pr : Option (Nat × Int)) : Flags false f89 true true none pr
  | right1 (f89 : Bool) (pr : Option (Nat × Int)) (k : Nat) (a : Int) : BoxAddr a 48 → Flags false f89 true false (some (k, a)) pr
  | whole (f89 f92 : Bool) (pl pr : Option (Nat × Int)) : Flags false f89 false f92 pl pr

/-- Block 43 after its two statements: the result `b1 ++ b2` is in the return place; `_1` still has the rope's bytes, but only its `Vec` can be left in it
(`f86`); the flags say so. -/
def At43 (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Spl.Names) (c : List Nat) (pre : List Allocation) (t1 t2 : T)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (B : SplB) (a : SplA) (J : List Allocation) (acc : List Access) (ch : Nat) (b1 b2 : Bytes) (cap n w : Int) (pv pl pr : Option (Nat × Int))
    (v : List Int) (f86 f87 f89 f90 f92 : Bool),
    a.Ok ∧ B.Ok ∧ A.length = pre.length ∧ NoStack J ∧ B.m0 = b1 ++ b2 ∧ B.m1 = nodeB cap pv n pl pr w ∧
    B.m86 = flagB f86 ∧ B.m87 = flagB f87 ∧ B.m89 = flagB f89 ∧ B.m90 = flagB f90 ∧ B.m92 = flagB f92 ∧ Flags f87 f89 f90 f92 pl pr ∧ Ok t1 ∧ Ok t2 ∧
    Own c pre (splMemB A B a J) ((if f86 then [(vecR v, vecHdr cap (vecPtr 1 pv) n)] else []) ++ [(ropeR t1, b1), (ropeR t2, b2)]) ∧
    M = soloMachine prog gp fp vp (splMemB A B a J) acc ({ splFr ns 43 A.length a [] nb ub r raddr with next_stmt := 2 } :: cf :: callers) out ch

/-- Block 68: the children are gone; `f86` says whether the `Vec` is left. -/
def At68 (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Spl.Names) (c : List Nat) (pre : List Allocation) (t1 t2 : T)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (B : SplB) (a : SplA) (J : List Allocation) (acc : List Access) (ch : Nat) (b1 b2 vb rb : Bytes) (v : List Int) (f86 : Bool),
    a.Ok ∧ B.Ok ∧ A.length = pre.length ∧ NoStack J ∧ B.m0 = b1 ++ b2 ∧ B.m1 = vb ++ rb ∧ vb.length = 24 ∧ B.m86 = flagB f86 ∧ Ok t1 ∧ Ok t2 ∧
    Own c pre (splMemB A B a J) ((if f86 then [(vecR v, vb)] else []) ++ [(ropeR t1, b1), (ropeR t2, b2)]) ∧
    M = soloMachine prog gp fp vp (splMemB A B a J) acc (splFr ns 68 A.length a [] nb ub r raddr :: cf :: callers) out ch

/-- Block 60: only the result is left. -/
def At60 (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Spl.Names) (c : List Nat) (pre : List Allocation) (t1 t2 : T)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (B : SplB) (a : SplA) (J : List Allocation) (acc : List Access) (ch : Nat) (b1 b2 : Bytes),
    a.Ok ∧ B.Ok ∧ A.length = pre.length ∧ NoStack J ∧ B.m0 = b1 ++ b2 ∧ Ok t1 ∧ Ok t2 ∧
    Own c pre (splMemB A B a J) [(ropeR t1, b1), (ropeR t2, b2)] ∧
    M = soloMachine prog gp fp vp (splMemB A B a J) acc (splFr ns 60 A.length a [] nb ub r raddr :: cf :: callers) out ch

variable {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Spl.Names} {c : List Nat} {pre : List Allocation} {t1 t2 : T}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {ub : Option BbName} {r : Nat} {raddr : Int} {out : String} {M : Machine BasicMemory}
    {A : List Allocation} {B : SplB} {a : SplA} {J : List Allocation} {acc : List Access} {ch : Nat} {b1 b2 vb rb : Bytes} {v : List Int} {f86 : Bool}

/-! The introductions, the machine first: it fixes the other arguments. -/

theorem At43.intro {cap n w : Int} {pv pl pr : Option (Nat × Int)} {f87 f89 f90 f92 : Bool}
    (h : M = soloMachine prog gp fp vp (splMemB A B a J) acc ({ splFr ns 43 A.length a [] nb ub r raddr with next_stmt := 2 } :: cf :: callers) out ch)
    (own : Own c pre (splMemB A B a J) ((if f86 then [(vecR v, vecHdr cap (vecPtr 1 pv) n)] else []) ++ [(ropeR t1, b1), (ropeR t2, b2)]))
    (h1 : B.m1 = nodeB cap pv n pl pr w) (h0 : B.m0 = b1 ++ b2) (e86 : B.m86 = flagB f86) (e87 : B.m87 = flagB f87) (e89 : B.m89 = flagB f89) (e90 : B.m90 = flagB f90) (e92 : B.m92 = flagB f92)
    (hF : Flags f87 f89 f90 f92 pl pr) (hA : a.Ok) (hB : B.Ok) (hAl : A.length = pre.length) (hJ : NoStack J) (o1 : Ok t1) (o2 : Ok t2) :
    At43 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M :=
  ⟨A, B, a, J, acc, ch, b1, b2, cap, n, w, pv, pl, pr, v, f86, f87, f89, f90, f92, hA, hB, hAl, hJ, h0, h1, e86, e87, e89, e90, e92, hF, o1, o2, own, h⟩

theorem At68.intro (h : M = soloMachine prog gp fp vp (splMemB A B a J) acc (splFr ns 68 A.length a [] nb ub r raddr :: cf :: callers) out ch)
    (own : Own c pre (splMemB A B a J) ((if f86 then [(vecR v, vb)] else []) ++ [(ropeR t1, b1), (ropeR t2, b2)]))
    (h1 : B.m1 = vb ++ rb) (h0 : B.m0 = b1 ++ b2) (hv : vb.length = 24) (e86 : B.m86 = flagB f86) (hA : a.Ok) (hB : B.Ok) (hAl : A.length = pre.length) (hJ : NoStack J)
    (o1 : Ok t1) (o2 : Ok t2) : At68 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M :=
  ⟨A, B, a, J, acc, ch, b1, b2, vb, rb, v, f86, hA, hB, hAl, hJ, h0, h1, hv, e86, o1, o2, own, h⟩

theorem At60.intro (h : M = soloMachine prog gp fp vp (splMemB A B a J) acc (splFr ns 60 A.length a [] nb ub r raddr :: cf :: callers) out ch)
    (own : Own c pre (splMemB A B a J) [(ropeR t1, b1), (ropeR t2, b2)]) (h0 : B.m0 = b1 ++ b2) (hA : a.Ok) (hB : B.Ok) (hAl : A.length = pre.length) (hJ : NoStack J)
    (o1 : Ok t1) (o2 : Ok t2) : At60 prog gp fp vp ns c pre t1 t2 cf callers nb ub r raddr out M :=
  ⟨A, B, a, J, acc, ch, b1, b2, hA, hB, hAl, hJ, h0, o1, o2, own, h⟩

end MiniRust.VGTest.SB0002

/-! `split`: the memory after a call, piece by piece. -/
namespace MiniRust
/-- The shape of the memory after a call: `h : Seg c 0 X M` for a known `X` and a variable `M`; the caller's segment keeps its `Seg` (`hP`). -/
macro "segs " h:ident " caller " hP:ident : tactic => `(tactic| (
  have h1 := Seg.app $h
  clear $h
  obtain ⟨M1, M2, hE, $hP, $h⟩ := h1
  subst hE
  repeat first
    | (have h1 := Seg.cons $h (by rfl)
       clear $h
       obtain ⟨M3, hE, $h⟩ := h1
       subst hE)
    | (have h1 := Seg.app $h
       clear $h
       obtain ⟨M4, M5, hE, hN, $h⟩ := h1
       subst hE
       replace hN := Seg.noStack hN (by first | assumption | exact NoStack.of_dead (by assumption)))
  first
    | (have hE := Seg.nil $h; subst hE; clear $h)
    | (replace $h := Seg.noStack $h (by first | assumption | exact NoStack.of_dead (by assumption)))))

/-- Bytes of known length, taken whole. -/
theorem take_all {α : Type} {l : List α} {n : Nat} (h : l.length = n) : l.take n = l := by rw [← h, List.take_length]

theorem nil96 {α : Type} {l : List α} (h : l.length = 96) : (l = []) = False := by
  simp only [eq_iff_iff, iff_false]; rintro rfl; simp at h

/-- A store over the whole allocation. -/
theorem store96 {α : Type} [Inhabited α] {d : Array α} {l : List α} (hd : d.size = 96) (h : l.length = 96) : storeBytes d 0 l.toArray = l.toArray :=
  storeBytes_whole d l.toArray 0 96 96 (by simpa using h) hd rfl rfl

/-- `keep`: `i < pre.length → Y[i]? = X[i]?` for two memories that start with the same caller's part. -/
macro "keep " i:ident : tactic => `(tactic| first
  | rfl
  | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; done)
  | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; rfl))

open Lean Elab Tactic Meta in
/-- `own_mem o`: the values that `o` owns, in the memory of the goal's machine; the caller's part is `A` with `A.length = pre.length` in the context. -/
elab "own_mem " o:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some a := tgt.find? (fun e => e.isAppOf ``AllocList.ofArray && e.getAppNumArgs > 0) | throwError "own_mem: no memory in the goal"
  let .app (.app (.const ``List.toArray _) _) Z := a.appArg! | throwError "own_mem: the memory is not a list"
  let Zs ← Term.exprToSyntax Z
  evalTactic (← `(tactic| (
    replace $o := Own.step (Y := $Zs) $o (fun i hi => ?hk) ?hs
    case hs => same_heap
    case hk => first
      | rfl
      | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; done)
      | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; rfl))))
open Lean Elab Tactic Meta in
/-- `local_facts`: a goal `LocalAddr a al size`, from the hypotheses about the address `a` alone (`omega` sees nothing else). -/
elab "local_facts" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``LocalAddr 3 do throwError "local_facts: not a LocalAddr"
  let a ← instantiateMVars (← whnfR (t.getArg! 0))
  let some v := a.fvarId? | throwError "local_facts: the address is not a variable"
  let mut hs := #[]
  let mut seen : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let p ← instantiateMVars d.type
    if p.containsFVar v && !p.hasMVar && !seen.contains p then
      if (← isProp p) && (collectFVars {} p).fvarIds.all (· == v) then
        hs := hs.push d.toExpr; seen := seen.push p
  let T ← mkForallFVars (#[a] ++ hs) (mkAppN t.getAppFn (t.getAppArgs.set! 0 a))
  let m ← withLCtx {} {} <| mkFreshExprSyntheticOpaqueMVar T
  let gs ← withLCtx {} {} <| Tactic.run m.mvarId! (evalTactic (← `(tactic| (intros; first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> omega)))))
  unless gs.isEmpty do throwError "local_facts: goals left"
  g.assign (mkAppN (← instantiateMVars m) (#[a] ++ hs))
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- `dedup_facts`: clears the hypotheses that another one repeats (every step leaves facts about each address again). -/
elab "dedup_facts" : tactic => withMainContext do
  let mut seen : Std.HashSet Expr := {}
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← isProp t then
      if seen.contains t then g ← g.tryClear d.fvarId else seen := seen.insert t
  replaceMainGoal [g]

end MiniRust

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Block 1: `rope.left.is_none()` is in `_3`; the function owns the parts `es` of its rope. -/
def At1 (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Spl.Names) (c : List Nat) (pre : List Allocation) (es : List (RepV × Bytes)) (b : Bytes) (i : Int) (z : Bool)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (a : SplA) (a3 a4 : Int) (Q : Bytes) (J : List Allocation) (acc : List Access) (ch : Nat), a.Ok ∧ LocalAddr a3 1 1 ∧ LocalAddr a4 8 8 ∧ Q.length = 8 ∧
    (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) ∧
    Own c pre (splMem pre b i a (⟨#[.Init (if z then 1 else 0) none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, true, ()⟩ :: J)) es ∧
    M = soloMachine prog gp fp vp (splMem pre b i a (⟨#[.Init (if z then 1 else 0) none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, true, ()⟩ :: J)) acc
      (splFr ns 1 pre.length a [(⟨3⟩, ⟨a3, some (⟨pre.length + 87⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨pre.length + 88⟩, ())⟩)] nb ub r raddr :: cf :: callers) out ch

/-- Block 3 (no left child): `rope.right.is_none()` is in `_5`. -/
def At3 (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Spl.Names) (c : List Nat) (pre : List Allocation) (es : List (RepV × Bytes)) (b : Bytes) (i : Int) (z : Bool)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (a : SplA) (a3 a4 a5 a6 : Int) (Q R : Bytes) (I J : List Allocation) (acc : List Access) (ch : Nat), a.Ok ∧ LocalAddr a3 1 1 ∧ LocalAddr a5 1 1 ∧ LocalAddr a6 8 8 ∧
    Q.length = 8 ∧ R.length = 8 ∧ (∀ a ∈ I, a.live = false ∧ a.kind = .Stack) ∧ (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) ∧
    Own c pre (splMem pre b i a (⟨#[.Init 1 none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, false, ()⟩ :: (I ++
      ⟨#[.Init (if z then 1 else 0) none], a5, 1, .Stack, true, ()⟩ :: ⟨R.toArray, a6, 8, .Stack, true, ()⟩ :: J))) es ∧
    M = soloMachine prog gp fp vp (splMem pre b i a (⟨#[.Init 1 none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, false, ()⟩ :: (I ++
      ⟨#[.Init (if z then 1 else 0) none], a5, 1, .Stack, true, ()⟩ :: ⟨R.toArray, a6, 8, .Stack, true, ()⟩ :: J))) acc
      (splFr ns 3 pre.length a [(⟨3⟩, ⟨a3, some (⟨pre.length + 87⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨pre.length + (I.length + 89)⟩, ())⟩),
        (⟨6⟩, ⟨a6, some (⟨pre.length + (I.length + 90)⟩, ())⟩)] nb ub r raddr :: cf :: callers) out ch

theorem At1.intro {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Spl.Names} {c : List Nat} {pre : List Allocation} {es : List (RepV × Bytes)} {b b' : Bytes} {i : Int} {z : Bool}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {ub : Option BbName} {r : Nat} {raddr : Int} {out : String} {M : Machine BasicMemory}
    {a : SplA} {a3 a4 : Int} {Q : Bytes} {J : List Allocation} {acc : List Access} {ch : Nat} (hb : b' = b)
    (h : M = soloMachine prog gp fp vp (splMem pre b' i a (⟨#[.Init (if z then 1 else 0) none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, true, ()⟩ :: J)) acc
      (splFr ns 1 pre.length a [(⟨3⟩, ⟨a3, some (⟨pre.length + 87⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨pre.length + 88⟩, ())⟩)] nb ub r raddr :: cf :: callers) out ch)
    (own : Own c pre (splMem pre b' i a (⟨#[.Init (if z then 1 else 0) none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, true, ()⟩ :: J)) es)
    (hA : a.Ok) (h3 : LocalAddr a3 1 1) (h4 : LocalAddr a4 8 8) (hQ : Q.length = 8) (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) :
    At1 prog gp fp vp ns c pre es b i z cf callers nb ub r raddr out M := by
  subst hb; exact ⟨a, a3, a4, Q, J, acc, ch, hA, h3, h4, hQ, hJ, own, h⟩

/-- An address of a local, from the facts of its allocation. -/
macro "local_addr" : tactic => `(tactic| first
  | assumption
  | (refine ⟨?_, ?_, ?_⟩ <;> first | assumption | exact Int.emod_one _ | (simp only [Nat.cast_zero, Int.add_zero]; assumption) | omega))

open Lean Elab Tactic Meta in
/-- The addresses of the 87 locals that live from the start, from the frame in the goal. -/
def splAddrs : TacticM (Array Expr) := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let elems (e : Expr) : Array Expr := Id.run do
    let mut r := #[]
    let mut e := e
    while e.isAppOfArity ``List.cons 3 do
      let h := e.appFn!.appArg!
      if h.isAppOfArity ``Prod.mk 4 then r := r.push h
      e := e.appArg!
    return r
  let some l := tgt.find? (fun e => e.isAppOfArity ``List.cons 3 && (e.appFn!.appArg!).isAppOfArity ``Prod.mk 4 && (elems e).size ≥ 87) | throwError "splAddrs: no frame of split"
  let mut r := #[]
  for h in (elems l)[:87] do r := r.push (← whnfR (h.getArg! 3)).getAppArgs[1]!
  return r

open Lean Elab Tactic Meta in
/-- `pack_ok hA`: the facts about the addresses of `split`'s 87 locals become `hA : SplA.Ok _`; those of all but the first three are cleared. -/
elab "pack_ok " hA:ident : tactic => do
  let adrs ← splAddrs
  let ss ← withMainContext <| adrs.mapM fun a => Term.exprToSyntax a
  evalTactic (← `(tactic| (have $hA : SplA.Ok ⟨$ss,*⟩ := by constructor <;> local_facts)))
  withMainContext do
    let keep := (← getLocalDeclFromUserName hA.getId).fvarId
    let vs := adrs[3:].toArray.filterMap (·.fvarId?)
    let mut g ← getMainGoal
    for d in (← getLCtx).decls.toArray.reverse.filterMap id do
      if d.isImplementationDetail || d.fvarId == keep then continue
      let t ← instantiateMVars d.type
      if (← isProp t) && vs.any (fun v => t.containsFVar v) then g ← g.tryClear d.fvarId
    replaceMainGoal [g]

end MiniRust.VGTest.SB0002

/-! `split`: more lemmas about owned values. -/
namespace MiniRust
open MiniRust.Library
open MiniRust.Entry (RepV LocalV GoodV)

/-- A name for the caller's part of the memory after the box `k` is freed. -/
theorem set_length {N pre : List Allocation} {k : Nat} {x : Allocation} (h : N.length = pre.length) : (N.set k x).length = pre.length := by rw [List.length_set, h]

open Lean Elab Tactic Meta in
/-- `name_set k hN own`: after a drop of the box `k`, the caller's part `N.set k _` becomes a new variable; `hN : N.length = pre.length` follows it. -/
elab "name_set " k:ident ppSpace hN:ident ppSpace o:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let kv ← getFVarId k
  let some s := tgt.find? (fun e => e.isAppOfArity ``List.set 4 && (e.getArg! 2) == .fvar kv) | throwError "name_set: no such set"
  let S ← Term.exprToSyntax s
  evalTactic (← `(tactic| (
    replace $hN := set_length (k := $k) (x := _) $hN
    generalize $S = N' at $hN:ident $o:ident ⊢)))

end MiniRust
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)

theorem Own.hdr {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) (v : List Int) (b : Bytes) (he : (vecR v, b) ∈ es) :
    ∃ (cap : Int) (pv : Option (Nat × Int)), b = vecHdr cap (vecPtr 1 pv) v.length ∧ VecOk cap pv v.length := by
  obtain ⟨_, h⟩ := h.has he
  obtain ⟨cap, pv, h1, h2⟩ := vecR_hdr h
  exact ⟨cap, pv, h1, h2⟩

/-- The rope with one string. -/
theorem Own.leaf {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {v : List Int} {b : Bytes}
    (h : Own c pre X ((vecR v, b) :: es)) : Own c pre X ((ropeR (T.leaf v), b ++ (optPtrBytes none ++ (optPtrBytes none ++ (u64Bytes v.length).toList))) :: es) :=
  h.of_holds fun S hS => ⟨S, .refl _, holds_rope' (holds_nil' (holds_nil' hS))⟩

theorem Own.leaf' {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {v : List Int} {b : Bytes} {n : Int}
    (h : Own c pre X ((vecR v, b) :: es)) (hn : (v.length : Int) = n) : Own c pre X ((ropeR (T.leaf v), b ++ (optPtrBytes none ++ (optPtrBytes none ++ (u64Bytes n).toList))) :: es) :=
  hn ▸ Own.leaf h

theorem bytes24 {b : Bytes} (h : b.length = 24) : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23,
    b = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] := by
  match b, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩

end MiniRust.VGTest.SB0002
