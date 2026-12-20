import Problems.HS0060.rust.Impl
import Problems.HS0062.rust.Impl
import Problems.HS0063.rust.Impl
import Problems.HS0070.rust.Impl
import Problems.HS0075.rust.Impl
import Problems.HS0077.rust.Impl
import Problems.SB0037.rust.Impl
import Problems.SV0010.rust.Impl
import Problems.SV0024.rust.Impl
import Problems.SV0033.rust.Impl
import Problems.SV0034.rust.Impl
import Problems.SV0038.rust.Impl
import Problems.SV0039.rust.Impl
import Problems.SV0036.rust.Impl
import Problems.SV0037.rust.Impl
import VGRustAdapterEntry.RcSentinel
import MiniRustLean.Frontend.TypesElab

/-! Test of the layouts over a chain of shared nodes (plan C6), on the type table of every problem that has one: the layout placed
(`encs`) and decoded (`decs`) in the predicates of `Proof/LayoutRc.lean`, and each such parameter's `Matches`. -/

open VG VG.Rust
open MiniRust (Rep)
open MiniRust.Entry
set_option maxRecDepth 100000

namespace HS0060
open Problems.HS0060 Problems.HS0060.rust
minirust_types tt from "HS0060.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev K : NodeCfg := ⟨16, 0, .Int ⟨.Signed, 8⟩, [], [(8, false)], rcLty⟩
theorem hK : RcNodeTy K 8 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node" K "val" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 8 none) intR true) A xs) (objOrSeq true (xs.map Val.int)) q chs := ⟨_, _, encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 8 none) intR true) A xs) (objOrSeq true (xs.map Val.int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) :
    (rcRefArg tt 2 (binding.params[0].layout) H (optOf rcTy) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := false) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end HS0060
#print axioms HS0060.encs
#print axioms HS0060.decs

namespace HS0062
open Problems.HS0062 Problems.HS0062.rust
minirust_types tt from "HS0062.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev K : NodeCfg := ⟨16, 0, .Int ⟨.Signed, 8⟩, [], [(8, false)], rcLty⟩
theorem hK : RcNodeTy K 8 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node" K "val" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 8 none) intR true) A xs) (objOrSeq true (xs.map Val.int)) q chs := ⟨_, _, encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 8 none) intR true) A xs) (objOrSeq true (xs.map Val.int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) :
    (rcRefArg tt 2 (binding.params[0].layout) H (optOf rcTy) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := false) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end HS0062
#print axioms HS0062.encs
#print axioms HS0062.decs

namespace HS0063
open Problems.HS0063 Problems.HS0063.rust
minirust_types tt from "HS0063.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev K : NodeCfg := ⟨16, 0, .Int ⟨.Signed, 8⟩, [], [(8, false)], rcLty⟩
theorem hK : RcNodeTy K 8 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node" K "val" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 8 none) intR true) A xs) (objOrSeq true (xs.map Val.int)) q chs := ⟨_, _, encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 8 none) intR true) A xs) (objOrSeq true (xs.map Val.int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) :
    (rcRefArg tt 2 (binding.params[0].layout) H (optOf rcTy) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end HS0063
#print axioms HS0063.encs
#print axioms HS0063.decs

namespace HS0070
open Problems.HS0070 Problems.HS0070.rust
minirust_types tt from "HS0070.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>"
abbrev K : NodeCfg := ⟨24, 0, .Int ⟨.Signed, 8⟩, [], [(8, true), (16, false)], rcLty⟩
theorem hK : RcNodeTy K 16 (some 8) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node2" K "val" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq true (xs.map Val.int)) q chs := ⟨_, _, encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq true (xs.map Val.int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) :
    (rcRefArg tt 2 (binding.params[0].layout) H (optOf rcTy) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := false) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end HS0070
#print axioms HS0070.encs
#print axioms HS0070.decs

namespace HS0075
open Problems.HS0075 Problems.HS0075.rust
minirust_types tt from "HS0075.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>"
abbrev K : NodeCfg := ⟨24, 0, .Int ⟨.Signed, 8⟩, [], [(8, true), (16, false)], rcLty⟩
theorem hK : RcNodeTy K 16 (some 8) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node2" K "val" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq true (xs.map Val.int)) q chs := ⟨_, _, encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq true (xs.map Val.int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) :
    (rcValueArg v q henc.good chs).Matches tt "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>" (binding.params[0]) v :=
  rcValueArg_matches (p := binding.params[0]) rfl rfl (by decide) henc
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) :
    (rcValueArg v q henc.good chs).Matches tt "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>" (binding.params[1]) v :=
  rcValueArg_matches (p := binding.params[1]) rfl rfl (by decide) henc
end HS0075
#print axioms HS0075.encs
#print axioms HS0075.decs

namespace HS0077
open Problems.HS0077 Problems.HS0077.rust
minirust_types tt from "HS0077.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>"
abbrev K : NodeCfg := ⟨24, 0, .Int ⟨.Signed, 8⟩, [], [(8, true), (16, false)], rcLty⟩
theorem hK : RcNodeTy K 16 (some 8) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node2" K "val" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq true (xs.map Val.int)) q chs := ⟨_, _, encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq true (xs.map Val.int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) :
    (rcRefArg tt 2 (binding.params[0].layout) H (optOf rcTy) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := false) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) :
    (rcValueArg v q henc.good chs).Matches tt "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>" (binding.params[1]) v :=
  rcValueArg_matches (p := binding.params[1]) rfl rfl (by decide) henc
end HS0077
#print axioms HS0077.encs
#print axioms HS0077.decs

namespace SB0037
open Problems.SB0037 Problems.SB0037.rust
minirust_types tt from "SB0037.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::DNode>>>"
abbrev K : NodeCfg := ⟨24, 0, .Int ⟨.Signed, 8⟩, [], [(8, true), (16, false)], rcLty⟩
theorem hK : RcNodeTy K 16 (some 8) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::DNode" K "data" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) H (optOf rcTy) (fun A => (Rep.rcChain (K.rc 16 (some 8)) intR false) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) H (optOf rcTy) r v q chs) :
    (rcValueArg v q henc.good chs).Matches tt "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::DNode>>>" (binding.params[0]) v :=
  rcValueArg_matches (p := binding.params[0]) rfl rfl (by decide) henc
end SB0037
#print axioms SB0037.encs
#print axioms SB0037.decs

namespace SV0010
open Problems.SV0010 Problems.SV0010.rust
minirust_types tt from "SV0010.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::SNode>>>"
abbrev K : NodeCfg := ⟨16, 8, .Int ⟨.Signed, 4⟩, [], [(0, false)], rcLty⟩
theorem hK : RcNodeTy K 0 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::SNode" K "data" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 4⟩
abbrev D : String := "translation::CcSList"
abbrev fs : List (Nat × Nat) := [(0, 2), (8, 0), (16, 1)]
def hdr : HdrTy tt D H "head" (some "tail") (some ("size", .usize)) fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 24 fs (hdrCont (some ("size", .usize)) 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 24 fs (hdrCont (some ("size", .usize)) 0)) (fun A => (Rep.rcHeader (K.rc 0 none) intR 24 8 (some 16) (hdrLen (some ("size", .usize)) (some 0))) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_header_of (n := 0) (sz := 24) (ho := 8) (lto := some 16) (lo := (some 0)) hK node hdr (by decide) rfl rfl (by decide) (fun _ _ h => by cases h; exact fits_usize) (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 24 fs (hdrCont (some ("size", .usize)) 0)) (fun A => (Rep.rcHeader (K.rc 0 none) intR 24 8 (some 16) (hdrLen (some ("size", .usize)) (some 0))) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_header_of (n := 1) (sz := 24) (ho := 8) (lto := some 16) (lo := (some 0)) hK rfl node hdr (by decide) rfl (by decide +kernel) fun _ _ => (decs_int .i32 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 24 fs (hdrCont (some ("size", .usize)) 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 24 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 24 fs (hdrCont (some ("size", .usize)) 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::CcSList" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 24 fs (hdrCont (some ("size", .usize)) 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 24 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 24 fs (hdrCont (some ("size", .usize)) 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::CcSList" (binding.params[1]) v :=
  rcRefArg_matches (p := binding.params[1]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end SV0010
#print axioms SV0010.encs
#print axioms SV0010.decs

namespace SV0024
open Problems.SV0024 Problems.SV0024.rust
minirust_types tt from "SV0024.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev K : NodeCfg := ⟨24, 0, .Int ⟨.Signed, 8⟩, [], [(8, false), (16, true)], rcLty⟩
theorem hK : RcNodeTy K 8 (some 16) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node" K "val" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev D : String := "translation::DList"
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "first" (some "last") none fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 16 fs (hdrCont none 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 (some 16)) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_header_of (n := 0) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK node hdr (by decide) rfl rfl (by decide) (nofun) (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 (some 16)) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_header_of (n := 1) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK rfl node hdr (by decide) rfl (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::DList" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end SV0024
#print axioms SV0024.encs
#print axioms SV0024.decs

namespace SV0033
open Problems.SV0033 Problems.SV0033.rust
minirust_types tt from "SV0033.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Elem>>>"
abbrev K : NodeCfg := ⟨16, 0, .Int ⟨.Unsigned, 8⟩, [], [(8, false)], rcLty⟩
theorem hK : RcNodeTy K 8 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Elem" K "addr" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Unsigned, 8⟩
abbrev D : String := "translation::Fifo"
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "head" (some "tail") none fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 16 fs (hdrCont none 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.usize.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 none) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_header_of (n := 0) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK node hdr (by decide) rfl rfl (by decide) (nofun) (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 none) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_header_of (n := 1) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK rfl node hdr (by decide) rfl (by decide +kernel) fun _ _ => (decs_int .usize _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::Fifo" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end SV0033
#print axioms SV0033.encs
#print axioms SV0033.decs

namespace SV0034
open Problems.SV0034 Problems.SV0034.rust
minirust_types tt from "SV0034.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::QueueCell>>>"
abbrev K : NodeCfg := ⟨16, 8, .Int ⟨.Signed, 4⟩, [], [(0, false)], rcLty⟩
theorem hK : RcNodeTy K 0 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::QueueCell" K "first" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 4⟩
abbrev D : String := "translation::Queue"
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "front" (some "back") none fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 16 fs (hdrCont none 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 0 none) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_header_of (n := 0) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK node hdr (by decide) rfl rfl (by decide) (nofun) (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 0 none) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_header_of (n := 1) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK rfl node hdr (by decide) rfl (by decide +kernel) fun _ _ => (decs_int .i32 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::Queue" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end SV0034
#print axioms SV0034.encs
#print axioms SV0034.decs

namespace SV0038
open Problems.SV0038 Problems.SV0038.rust
minirust_types tt from "SV0038.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node<i64>>>>"
abbrev K : NodeCfg := ⟨24, 16, .Int ⟨.Signed, 8⟩, [(0, true), (8, false)], [], rcLty⟩
theorem hK : RcNodeTy K 8 (some 0) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node<i64>" K "payload" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev D : String := "translation::DoublyLinkedList<i64>"
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "head" (some "tail") none fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 16 fs (hdrCont none 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 (some 0)) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_header_of (n := 0) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK node hdr (by decide) rfl rfl (by decide) (nofun) (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 (some 0)) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_header_of (n := 1) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK rfl node hdr (by decide) rfl (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::DoublyLinkedList<i64>" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end SV0038
#print axioms SV0038.encs
#print axioms SV0038.decs

namespace SV0039
open Problems.SV0039 Problems.SV0039.rust
minirust_types tt from "SV0039.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node<i64>>>>"
abbrev K : NodeCfg := ⟨24, 16, .Int ⟨.Signed, 8⟩, [(0, true), (8, false)], [], rcLty⟩
theorem hK : RcNodeTy K 8 (some 0) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node<i64>" K "payload" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev D : String := "translation::DoublyLinkedList<i64>"
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "head" (some "tail") none fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 16 fs (hdrCont none 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 (some 0)) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_header_of (n := 0) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK node hdr (by decide) rfl rfl (by decide) (nofun) (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcHeader (K.rc 8 (some 0)) intR 16 0 (some 8) (hdrLen none none)) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_header_of (n := 1) (sz := 16) (ho := 0) (lto := some 8) (lo := none) hK rfl node hdr (by decide) rfl (by decide +kernel) fun _ _ => (decs_int .i64 _ (by decide +kernel)).toN
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::DoublyLinkedList<i64>" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end SV0039
#print axioms SV0039.encs
#print axioms SV0039.decs

namespace SV0036
open Problems.SV0036 Problems.SV0036.rust
minirust_types tt from "SV0036.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev K : NodeCfg := ⟨16, 8, .Int ⟨.Signed, 4⟩, [(0, false)], [], rcLty⟩
theorem hK : RcNodeTy K 0 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node" K "value" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 4⟩
abbrev D : String := "translation::LList"
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "first" (some "last") none fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 16 fs (hdrCont none 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcSentinel (K.rc 0 none) intR 16 0 8) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_sentinel_of (n := 0) (sz := 16) (ho := 0) (lo := 8) (y := 0) hK node hdr (by decide) rfl (by decide) zero_int (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcSentinel (K.rc 0 none) intR 16 0 8) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_sentinel_of (n := 1) (sz := 16) (ho := 0) (lo := 8) hK node hdr (by decide) rfl (by decide +kernel) (fun _ => (decs_int .i32 _ (by decide +kernel)).toN) fun _ _ _ _ h => h.1
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::LList" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
end SV0036
#print axioms SV0036.encs
#print axioms SV0036.decs

namespace SV0037
open Problems.SV0037 Problems.SV0037.rust
minirust_types tt from "SV0037.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev K : NodeCfg := ⟨16, 8, .Int ⟨.Signed, 4⟩, [(0, false)], [], rcLty⟩
theorem hK : RcNodeTy K 0 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node" K "value" "next" none := rc_chain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 4⟩
abbrev D : String := "translation::LList"
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "first" (some "last") none fs := hdr_ty
example : (tt.get? D).map (·.ty) = some (holdTy 16 fs (hdrCont none 0)) := rfl
/-- The layout, placed and decoded. -/
theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) : ∃ q chs, EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcSentinel (K.rc 0 none) intR 16 0 8) A xs) (objOrSeq false (xs.map Val.int)) q chs := ⟨_, _, encsC_sentinel_of (n := 0) (sz := 16) (ho := 0) (lo := 8) (y := 0) hK node hdr (by decide) rfl (by decide) zero_int (by decide) fun i hi => encs_int (h i hi)⟩
theorem decs (xs : List Int) : DecsN tt 2 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) (fun A => (Rep.rcSentinel (K.rc 0 none) intR 16 0 8) A xs) (objOrSeq false (xs.map Val.int)) :=
  decsN_sentinel_of (n := 1) (sz := 16) (ho := 0) (lo := 8) hK node hdr (by decide) rfl (by decide +kernel) (fun _ => (decs_int .i32 _ (by decide +kernel)).toN) fun _ _ _ _ h => h.1
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) :
    (rcRefArg tt 2 (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) v q (counted_ref hp rfl (by decide) henc.good) chs).Matches tt "&mut translation::LList" (binding.params[0]) v :=
  rcRefArg_matches (p := binding.params[0]) (mu := true) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) henc
example {r : RepV} {v : Val} {q : Pl} {chs : Nat → List (List Nat)} (henc : EncsC tt 0 none (binding.params[0].layout) D (holdTy 16 fs (hdrCont none 0)) r v q chs) :
    (rcValueArg v q henc.good chs).Matches tt "translation::LList" (binding.params[1]) v :=
  rcValueArg_matches (p := binding.params[1]) rfl rfl (by decide) henc
end SV0037
#print axioms SV0037.encs
#print axioms SV0037.decs
