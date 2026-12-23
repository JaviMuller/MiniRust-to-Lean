//! `mir-census`: which Rust features does a program reach?
//!
//! A rustc driver that compiles a test the way `minimize` does (same rustc flags, the same
//! MIR-only sysroot, so the same MIR) and then walks every function the program can reach from
//! `main`, the standard library included: calls, drop glue, function pointers, vtables, and
//! function pointers stored in constants and statics. For each one it records *facts*: the
//! types, statements, rvalues, casts, projections, terminators, intrinsics, foreign functions
//! and constants it uses, as `kind:detail` strings (e.g. `ty:float:f64`,
//! `intrinsic:cttz_nonzero`, `proj:ConstantIndex`).
//!
//! It shares no code with `minimize` and stops at nothing: where `minimize` aborts at the first
//! construct it cannot translate, the census lists all of them. `scripts/feature_filter.py`
//! maps facts to the features of `docs/features.toml` (supported or not, with scope and cause)
//! and filters tests before `minimize` runs, so a disagreement between the filter and
//! `minimize` points at a problem in one of the two tools (`docs/FEATURES.md`).
//!
//! The one piece of MiniRust's model built in here is the panic boundary: the panic entry points
//! of `PANIC_ENTRIES` are MiniRust's panic-without-message (they format a message MiniRust does
//! not print) and are not entered, as in MiniRust's translation.
//!
//! Usage: like `minimize`, `mir-census [rustc flags] file.rs`; `--minimize-*` and `--minirust-*`
//! flags are ignored. Needs `MINIRUST_SYSROOT` (the sysroot `minimize` built). Prints JSON.

#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind};

use rustc_abi::{ExternAbi, Variants};
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::{
    self, AggregateKind, BinOp, Body, CastKind, ConstValue, NonDivergingIntrinsic, Operand, Place,
    ProjectionElem, Rvalue, StatementKind, TerminatorKind, UnOp,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    self, EarlyBinder, Instance, InstanceKind, Ty, TyCtxt, TypingEnv, Unnormalized,
};
use rustc_span::DUMMY_SP;

/// The flags `minimize` adds (its `DEFAULT_ARGS`, the same as Miri's): the MIR must be the one
/// `minimize` translates.
const DEFAULT_ARGS: &[&str] = &[
    "--cfg=miri",
    "-Zalways-encode-mir",
    "-Zextra-const-ub-checks",
    "-Zmir-emit-retag",
    "-Zmir-opt-level=0",
    "-Zmir-enable-passes=-CheckAlignment",
    "-Zmir-preserve-ub",
    "-Zub-checks=false",
];

/// Panic entry points that MiniRust models as a panic without a message.
const PANIC_ENTRIES: &[&str] = &[
    "core::panicking::panic",
    "core::panicking::panic_fmt",
    "core::panicking::panic_nounwind",
    "core::panicking::panic_nounwind_fmt",
    "core::slice::index::slice_start_index_len_fail",
    "core::slice::index::slice_end_index_len_fail",
    "core::slice::index::slice_end_index_overflow_fail",
    "core::slice::index::slice_index_order_fail",
    "core::slice::index::slice_index_fail",
    "core::str::slice_error_fail",
    "alloc::alloc::__rust_alloc_error_handler",
    "std::rt::panic_fmt",
];

#[derive(Default)]
struct Fact {
    /// Number of occurrences (per function, per use site).
    n: u64,
    /// Whether some occurrence is in the test's own crate (not in std or a dependency).
    local: bool,
    /// The first function it was seen in.
    at: String,
}

struct Census<'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    queue: VecDeque<Instance<'tcx>>,
    seen: HashSet<Instance<'tcx>>,
    tys: HashSet<Ty<'tcx>>,
    allocs: HashSet<AllocId>,
    vtables: HashSet<(Ty<'tcx>, Ty<'tcx>)>,
    facts: BTreeMap<String, Fact>,
    cur: String,
    cur_local: bool,
    functions: u64,
}

fn class(ty: Ty<'_>) -> &'static str {
    match ty.kind() {
        ty::Bool => "bool",
        ty::Int(_) | ty::Uint(_) => "int",
        ty::Char => "char",
        ty::Float(_) => "float",
        ty::RawPtr(..) | ty::Ref(..) => "ptr",
        ty::FnPtr(..) => "fnptr",
        _ => "other",
    }
}

impl<'tcx> Census<'tcx> {
    fn fact(&mut self, key: String) {
        let f = self.facts.entry(key).or_default();
        if f.n == 0 {
            f.at = self.cur.clone();
        }
        f.n += 1;
        f.local |= self.cur_local;
    }

    fn enqueue(&mut self, inst: Instance<'tcx>) {
        if self.seen.insert(inst) {
            self.queue.push_back(inst);
        }
    }

    fn run(&mut self) {
        let Some((entry, _)) = self.tcx.entry_fn(()) else {
            self.cur = "<crate>".into();
            self.fact("program:no-main".into());
            return;
        };
        self.enqueue(Instance::mono(self.tcx, entry));
        while let Some(inst) = self.queue.pop_front() {
            self.cur = inst.to_string();
            self.cur_local = inst.def_id().is_local();
            let r = catch_unwind(AssertUnwindSafe(|| self.visit_instance(inst)));
            if r.is_err() {
                self.fact("census-error:function".into());
            }
        }
    }

    // ------------------------------------------------------------------ functions ---

    fn visit_instance(&mut self, inst: Instance<'tcx>) {
        let tcx = self.tcx;
        if let InstanceKind::Item(def_id) = inst.def {
            // constructors of tuple structs and variants used as functions get a generated body
            let ctor = matches!(tcx.def_kind(def_id), rustc_hir::def::DefKind::Ctor(..));
            if !ctor && !tcx.is_mir_available(def_id) {
                self.fact(format!("no-mir:{}", tcx.def_path_str(def_id)));
                return;
            }
        }
        self.functions += 1;
        match tcx.fn_abi_of_instance(self.env.as_query_input((inst, ty::List::empty()))) {
            Ok(abi) => {
                let conv = format!("{:?}", abi.conv);
                if conv != "Rust" && conv != "C" {
                    self.fact(format!("abi:{conv}"));
                }
            }
            Err(_) => self.fact("census-error:fn-abi".into()),
        }
        match inst.def {
            InstanceKind::Item(_) => {}
            InstanceKind::DropGlue(..) => self.fact("fn:drop-glue".into()),
            InstanceKind::ThreadLocalShim(..) => self.fact("fn:thread-local-shim".into()),
            other => self.fact(format!("fn:shim:{}", shim_name(&other))),
        }
        let body = tcx.instance_mir(inst.def);
        let body = tcx.instantiate_and_normalize_erasing_regions(
            inst.args,
            self.env,
            EarlyBinder::bind(body.clone()),
        );
        self.visit_body(&body);
    }

    fn visit_body(&mut self, body: &Body<'tcx>) {
        for decl in body.local_decls.iter() {
            self.visit_ty(decl.ty);
        }
        for bb in body.basic_blocks.iter() {
            if bb.is_cleanup {
                self.fact("unwind:cleanup-block".into());
            }
            for stmt in &bb.statements {
                self.visit_stmt(body, &stmt.kind);
            }
            self.visit_terminator(body, &bb.terminator().kind);
        }
    }

    fn visit_stmt(&mut self, body: &Body<'tcx>, kind: &StatementKind<'tcx>) {
        match kind {
            StatementKind::Assign(b) => {
                let (place, rv) = &**b;
                self.visit_place(body, place);
                self.visit_rvalue(body, rv);
            }
            StatementKind::SetDiscriminant { place, .. } => self.visit_place(body, place),
            StatementKind::Retag(_, place) | StatementKind::PlaceMention(place) =>
                self.visit_place(body, place),
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {}
            StatementKind::Intrinsic(i) => match &**i {
                NonDivergingIntrinsic::Assume(op) => {
                    self.fact("stmt:Assume".into());
                    self.visit_operand(body, op);
                }
                NonDivergingIntrinsic::CopyNonOverlapping(c) => {
                    self.fact("stmt:CopyNonOverlapping".into());
                    self.visit_operand(body, &c.src);
                    self.visit_operand(body, &c.dst);
                    self.visit_operand(body, &c.count);
                }
            },
            StatementKind::FakeRead(_) => self.fact("stmt:FakeRead".into()),
            StatementKind::AscribeUserType(..) => self.fact("stmt:AscribeUserType".into()),
            StatementKind::Coverage(_) => self.fact("stmt:Coverage".into()),
            StatementKind::ConstEvalCounter => self.fact("stmt:ConstEvalCounter".into()),
            StatementKind::Nop => self.fact("stmt:Nop".into()),
            StatementKind::BackwardIncompatibleDropHint { .. } =>
                self.fact("stmt:BackwardIncompatibleDropHint".into()),
        }
    }

    fn visit_place(&mut self, body: &Body<'tcx>, place: &Place<'tcx>) {
        for elem in place.projection.iter() {
            match elem {
                ProjectionElem::Deref
                | ProjectionElem::Field(..)
                | ProjectionElem::Index(_)
                | ProjectionElem::Downcast(..) => {}
                ProjectionElem::ConstantIndex { from_end, .. } =>
                    self.fact(format!("proj:ConstantIndex{}", if from_end { ":from-end" } else { "" })),
                ProjectionElem::Subslice { .. } => self.fact("proj:Subslice".into()),
                ProjectionElem::OpaqueCast(_) => self.fact("proj:OpaqueCast".into()),
                ProjectionElem::UnwrapUnsafeBinder(_) => self.fact("proj:UnwrapUnsafeBinder".into()),
            }
        }
        if !place.projection.is_empty() {
            let ty = place.ty(body, self.tcx).ty;
            self.visit_ty(ty);
        }
    }

    fn visit_operand(&mut self, body: &Body<'tcx>, op: &Operand<'tcx>) {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.visit_place(body, p),
            Operand::Constant(c) => self.visit_const(&c.const_),
            Operand::RuntimeChecks(_) => {}
        }
    }

    fn visit_rvalue(&mut self, body: &Body<'tcx>, rv: &Rvalue<'tcx>) {
        let tcx = self.tcx;
        match rv {
            Rvalue::Use(op) | Rvalue::Repeat(op, _) => self.visit_operand(body, op),
            Rvalue::Ref(_, _, p)
            | Rvalue::RawPtr(_, p)
            | Rvalue::Discriminant(p)
            | Rvalue::CopyForDeref(p) => self.visit_place(body, p),
            Rvalue::ThreadLocalRef(def_id) => {
                self.fact("rvalue:ThreadLocalRef".into());
                let _ = def_id;
            }
            Rvalue::WrapUnsafeBinder(op, _) => {
                self.fact("rvalue:WrapUnsafeBinder".into());
                self.visit_operand(body, op);
            }
            Rvalue::BinaryOp(op, b) => {
                let (l, r) = &**b;
                self.visit_operand(body, l);
                self.visit_operand(body, r);
                let lc = class(l.ty(body, tcx));
                let ok = match (op, lc) {
                    (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                        | BinOp::Cmp, c) => c != "float",
                    (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor, "int" | "bool") => true,
                    (BinOp::Offset, "ptr") => true,
                    (_, "int") => true,
                    _ => false,
                };
                if !ok {
                    self.fact(format!("binop:{op:?}:{lc}"));
                }
            }
            Rvalue::UnaryOp(op, o) => {
                self.visit_operand(body, o);
                let c = class(o.ty(body, tcx));
                let ok = matches!(
                    (op, c),
                    (UnOp::Neg, "int") | (UnOp::Not, "int" | "bool") | (UnOp::PtrMetadata, "ptr")
                );
                if !ok {
                    self.fact(format!("unop:{op:?}:{c}"));
                }
            }
            Rvalue::Cast(kind, op, to) => {
                self.visit_operand(body, op);
                self.visit_ty(*to);
                self.visit_cast(body, kind, op, *to);
            }
            Rvalue::Aggregate(kind, ops) => {
                for op in ops.iter() {
                    self.visit_operand(body, op);
                }
                match &**kind {
                    AggregateKind::Array(_) | AggregateKind::Tuple => {}
                    AggregateKind::Adt(def_id, _, args, ..) => {
                        let adt = tcx.adt_def(*def_id);
                        if adt.is_box() {
                            // minimize translates a `Box` with another allocator as a struct
                            // (patch 05), so building one from its parts is a tuple.
                            let global = Ty::new_adt(tcx, adt, args).is_box_global(tcx);
                            let kind = if global { "box" } else { "box-custom-alloc" };
                            self.fact(format!("aggregate:{kind}"));
                        } else if adt.is_union() {
                            self.fact("aggregate:union".into());
                        }
                    }
                    AggregateKind::Closure(..) => self.fact("aggregate:closure".into()),
                    AggregateKind::Coroutine(..) => self.fact("aggregate:coroutine".into()),
                    AggregateKind::CoroutineClosure(..) =>
                        self.fact("aggregate:coroutine-closure".into()),
                    AggregateKind::RawPtr(..) => self.fact("aggregate:raw-ptr".into()),
                }
            }
        }
    }

    fn visit_cast(&mut self, body: &Body<'tcx>, kind: &CastKind, op: &Operand<'tcx>, to: Ty<'tcx>) {
        let tcx = self.tcx;
        match kind {
            CastKind::IntToInt | CastKind::PtrToPtr | CastKind::FnPtrToPtr | CastKind::Transmute => {
                let from = op.ty(body, tcx);
                if matches!(kind, CastKind::IntToInt) && (class(from) == "char" || class(to) == "char") {
                    self.fact("cast:char".into());
                }
                if matches!(kind, CastKind::Transmute) {
                    self.fact("cast:Transmute".into());
                }
            }
            CastKind::PointerExposeProvenance => self.fact("cast:PointerExposeProvenance".into()),
            CastKind::PointerWithExposedProvenance =>
                self.fact("cast:PointerWithExposedProvenance".into()),
            CastKind::FloatToInt | CastKind::FloatToFloat | CastKind::IntToFloat =>
                self.fact(format!("cast:{kind:?}")),
            CastKind::Subtype => self.fact("cast:Subtype".into()),
            CastKind::PointerCoercion(pc, _) => match pc {
                PointerCoercion::ReifyFnPointer(_) => {
                    self.fact("cast:ReifyFnPointer".into());
                    if let ty::FnDef(def_id, args) = *op.ty(body, tcx).kind() {
                        match Instance::resolve_for_fn_ptr(tcx, self.env, def_id, args) {
                            Some(inst) => self.call_target(inst),
                            None => self.fact("census-error:reify".into()),
                        }
                    }
                }
                PointerCoercion::ClosureFnPointer(_) => {
                    self.fact("cast:ClosureFnPointer".into());
                    if let ty::Closure(def_id, args) = *op.ty(body, tcx).kind() {
                        let inst =
                            Instance::resolve_closure(tcx, def_id, args, ty::ClosureKind::FnOnce);
                        self.call_target(inst);
                    }
                }
                PointerCoercion::UnsafeFnPointer => {}
                PointerCoercion::MutToConstPointer | PointerCoercion::ArrayToPointer =>
                    self.fact(format!("cast:{pc:?}")),
                PointerCoercion::Unsize => {
                    let from = op.ty(body, tcx);
                    match (from.builtin_deref(true), to.builtin_deref(true)) {
                        (Some(a), Some(b)) => match (a.kind(), b.kind()) {
                            (ty::Array(..), ty::Slice(_)) => self.fact("cast:unsize:array-to-slice".into()),
                            (ty::Dynamic(da, ..), ty::Dynamic(db, ..)) =>
                                if da != db {
                                    self.fact("cast:unsize:dyn-upcast".into());
                                },
                            (_, ty::Dynamic(..)) => {
                                self.fact("cast:unsize:to-dyn".into());
                                self.visit_vtable(a, b);
                            }
                            _ => self.fact("cast:unsize:struct-tail".into()),
                        },
                        // `CoerceUnsized` of a smart pointer (`Rc<T>` to `Rc<dyn Tr>`, ...)
                        _ => self.fact("cast:unsize:smart-pointer".into()),
                    }
                }
            },
        }
    }

    fn visit_vtable(&mut self, concrete: Ty<'tcx>, dyn_ty: Ty<'tcx>) {
        if !self.vtables.insert((concrete, dyn_ty)) {
            return;
        }
        let tcx = self.tcx;
        self.visit_ty(concrete);
        let ty::Dynamic(preds, ..) = *dyn_ty.kind() else { return };
        self.enqueue(Instance::resolve_drop_in_place(tcx, concrete));
        if let Some(principal) = preds.principal() {
            let trait_ref = principal.with_self_ty(tcx, concrete);
            let trait_ref = tcx.erase_and_anonymize_regions(
                tcx.instantiate_bound_regions_with_erased(trait_ref),
            );
            for entry in tcx.vtable_entries(trait_ref) {
                if let ty::VtblEntry::Method(inst) = entry {
                    self.call_target(*inst);
                }
            }
        }
    }

    // ----------------------------------------------------------------- terminators ---

    fn visit_terminator(&mut self, body: &Body<'tcx>, kind: &TerminatorKind<'tcx>) {
        let tcx = self.tcx;
        match kind {
            TerminatorKind::Goto { .. }
            | TerminatorKind::Return
            | TerminatorKind::Unreachable
            | TerminatorKind::UnwindResume => {}
            TerminatorKind::SwitchInt { discr, .. } => {
                self.visit_operand(body, discr);
                let c = class(discr.ty(body, tcx));
                if c != "int" && c != "bool" {
                    self.fact(format!("switch:{c}"));
                }
            }
            TerminatorKind::Assert { cond, .. } => {
                self.fact("panic:assert".into());
                self.visit_operand(body, cond);
            }
            TerminatorKind::Drop { place, .. } => {
                self.visit_place(body, place);
                let ty = place.ty(body, tcx).ty;
                if let ty::Dynamic(..) = ty.kind() {
                    self.fact("drop:dyn".into());
                } else {
                    self.enqueue(Instance::resolve_drop_in_place(tcx, ty));
                }
            }
            TerminatorKind::Call { func, args, destination, .. } => {
                self.visit_place(body, destination);
                for a in args.iter() {
                    self.visit_operand(body, &a.node);
                }
                let fty = func.ty(body, tcx);
                match *fty.kind() {
                    ty::FnDef(def_id, gargs) => {
                        let inst = Instance::expect_resolve(tcx, self.env, def_id, gargs, DUMMY_SP);
                        if let InstanceKind::Virtual(..) = inst.def {
                            self.fact("call:dyn".into());
                        } else {
                            self.call_target(inst);
                        }
                    }
                    ty::FnPtr(sig, hdr) => {
                        self.fact("call:fn-ptr".into());
                        self.visit_operand(body, func);
                        let abi = sig.with(hdr).abi();
                        if !matches!(abi, ExternAbi::Rust | ExternAbi::RustCall | ExternAbi::C { .. }) {
                            self.fact(format!("abi:{abi:?}"));
                        }
                    }
                    _ => self.fact("census-error:callee".into()),
                }
            }
            TerminatorKind::UnwindTerminate(_) => self.fact("term:UnwindTerminate".into()),
            TerminatorKind::TailCall { .. } => self.fact("term:TailCall".into()),
            TerminatorKind::Yield { .. } => self.fact("term:Yield".into()),
            TerminatorKind::CoroutineDrop => self.fact("term:CoroutineDrop".into()),
            TerminatorKind::FalseEdge { .. } => self.fact("term:FalseEdge".into()),
            TerminatorKind::FalseUnwind { .. } => self.fact("term:FalseUnwind".into()),
            TerminatorKind::InlineAsm { .. } => self.fact("term:InlineAsm".into()),
        }
    }

    /// A function the program reaches (call, function pointer, vtable entry): classify it, and
    /// enqueue it if it has a body MiniRust executes.
    fn call_target(&mut self, inst: Instance<'tcx>) {
        let tcx = self.tcx;
        let def_id = inst.def_id();
        if let InstanceKind::Intrinsic(_) = inst.def {
            self.fact(format!("intrinsic:{}", tcx.item_name(def_id)));
            // An intrinsic whose fallback body is its specification (Miri runs that body when
            // it does not implement the intrinsic itself): the body is reached too.
            let fallback_is_spec = [rustc_span::sym::miri, rustc_span::Symbol::intern("intrinsic_fallback_is_spec")];
            if !tcx.intrinsic(def_id).unwrap().must_be_overridden
                && tcx.get_attrs_by_path(def_id, &fallback_is_spec).next().is_some()
            {
                self.enqueue(Instance { def: InstanceKind::Item(def_id), args: inst.args });
            }
            return;
        }
        if tcx.crate_name(def_id.krate).as_str() == "intrinsics" {
            self.fact(format!("minirust-intrinsic:{}", tcx.item_name(def_id)));
            return;
        }
        let name = inst.to_string();
        if PANIC_ENTRIES.contains(&name.as_str()) {
            self.fact("panic:entry".into());
            return;
        }
        if tcx.is_foreign_item(def_id) {
            let path = tcx.def_path_str(def_id);
            // The allocator shims forward to the program's own `#[global_allocator]`, if it
            // declares one (the patched minimize supports only the default allocator).
            if path.starts_with("alloc::alloc::__rust_")
                && matches!(tcx.allocator_kind(()), Some(rustc_ast::expand::allocator::AllocatorKind::Global))
            {
                self.fact("alloc:custom-global-allocator".into());
            } else {
                self.fact(format!("foreign:{path}"));
            }
            return;
        }
        self.enqueue(inst);
    }

    // ------------------------------------------------------------------- constants ---

    fn visit_const(&mut self, c: &mir::Const<'tcx>) {
        let tcx = self.tcx;
        let ty = c.ty();
        if let ty::FnDef(..) = ty.kind() {
            return; // a callee or a reified function, handled where it is used
        }
        self.visit_ty(ty);
        self.const_ty_facts(ty, 0);
        match c.eval(tcx, self.env, DUMMY_SP) {
            Ok(val) => match val {
                ConstValue::Scalar(Scalar::Ptr(ptr, _)) => self.visit_alloc(ptr.provenance.alloc_id()),
                ConstValue::Scalar(_) | ConstValue::ZeroSized => {}
                ConstValue::Slice { alloc_id, .. } | ConstValue::Indirect { alloc_id, .. } =>
                    self.visit_alloc(alloc_id),
            },
            Err(_) => self.fact("const:eval-failed".into()),
        }
    }

    /// Facts about the type of a constant value: what its fields hold, not behind pointers.
    fn const_ty_facts(&mut self, ty: Ty<'tcx>, depth: u32) {
        if depth > 16 {
            return;
        }
        let tcx = self.tcx;
        match *ty.kind() {
            ty::FnPtr(..) => self.fact("const:fn-ptr".into()),
            ty::Ref(_, p, _) | ty::RawPtr(p, _) => {
                if let ty::Dynamic(..) = tcx.struct_tail_for_codegen(p, self.env).kind() {
                    self.fact("const:dyn-ptr".into());
                }
            }
            ty::Float(_) => self.fact("const:float".into()),
            ty::Tuple(fs) => fs.iter().for_each(|f| self.const_ty_facts(f, depth + 1)),
            ty::Array(e, _) => self.const_ty_facts(e, depth + 1),
            ty::Adt(adt, args) if !adt.is_box() => {
                if adt.is_union() {
                    self.fact("const:union".into());
                    return;
                }
                for v in adt.variants() {
                    for f in &v.fields {
                        let fty = tcx.normalize_erasing_regions(self.env, Unnormalized::new_wip(f.ty(tcx, args)));
                        self.const_ty_facts(fty, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    fn visit_alloc(&mut self, id: AllocId) {
        if !self.allocs.insert(id) {
            return;
        }
        let tcx = self.tcx;
        let alloc = match tcx.global_alloc(id) {
            GlobalAlloc::Function { instance } => {
                self.fact("global:fn-ptr".into());
                self.call_target(instance);
                return;
            }
            GlobalAlloc::VTable(t, preds) => {
                self.fact("global:vtable".into());
                let dyn_ty = Ty::new_dynamic(tcx, preds, tcx.lifetimes.re_erased);
                self.visit_vtable(t, dyn_ty);
                return;
            }
            GlobalAlloc::TypeId { .. } => {
                self.fact("global:type-id".into());
                return;
            }
            GlobalAlloc::Static(def_id) => {
                if tcx.is_thread_local_static(def_id) {
                    self.fact("global:thread-local-static".into());
                    return;
                }
                if tcx.is_foreign_item(def_id) {
                    self.fact(format!("foreign-static:{}", tcx.def_path_str(def_id)));
                    return;
                }
                self.fact("global:static".into());
                match tcx.eval_static_initializer(def_id) {
                    Ok(a) => a,
                    Err(_) => {
                        self.fact("const:eval-failed".into());
                        return;
                    }
                }
            }
            GlobalAlloc::Memory(a) => a,
        };
        let ptrs: Vec<AllocId> =
            alloc.inner().provenance().ptrs().iter().map(|(_, p)| p.alloc_id()).collect();
        for p in ptrs {
            self.visit_alloc(p);
        }
    }

    // ------------------------------------------------------------------------ types ---

    fn visit_ty(&mut self, ty: Ty<'tcx>) {
        if !self.tys.insert(ty) {
            return;
        }
        let tcx = self.tcx;
        match *ty.kind() {
            ty::Bool | ty::Int(_) | ty::Uint(_) | ty::Never | ty::FnDef(..) => {}
            ty::Char => self.fact("ty:char".into()),
            ty::Float(f) => self.fact(format!("ty:float:{}", f.name_str())),
            ty::Str => self.fact("ty:str".into()),
            ty::Slice(e) => {
                self.fact("ty:slice".into());
                self.visit_ty(e);
            }
            ty::Array(e, _) => self.visit_ty(e),
            ty::Tuple(fs) => fs.iter().for_each(|f| self.visit_ty(f)),
            ty::Ref(_, p, _) | ty::RawPtr(p, _) => self.visit_pointee(p),
            ty::FnPtr(..) => self.fact("ty:fn-ptr".into()),
            ty::Dynamic(..) => self.fact("ty:dyn".into()),
            ty::Closure(_, args) => {
                self.fact("ty:closure".into());
                args.as_closure().upvar_tys().iter().for_each(|t| self.visit_ty(t));
            }
            ty::Pat(inner, _) => {
                self.fact("ty:pattern-type".into());
                self.visit_ty(inner);
            }
            ty::Adt(adt, args) => {
                if adt.is_box() {
                    self.fact("ty:box".into());
                    self.visit_pointee(ty.expect_boxed_ty());
                    // the allocator field
                    for f in adt.non_enum_variant().fields.iter().skip(1) {
                        let fty = tcx.normalize_erasing_regions(self.env, Unnormalized::new_wip(f.ty(tcx, args)));
                        self.visit_ty(fty);
                    }
                    return;
                }
                if adt.is_union() {
                    self.fact("ty:union".into());
                }
                if adt.is_enum() {
                    self.fact("ty:enum".into());
                    if adt.variants().len() > 0 {
                        if let Ok(l) = tcx.layout_of(self.env.as_query_input(ty)) {
                            if let Variants::Empty = l.variants {
                                self.fact("ty:enum:uninhabited-with-variants".into());
                            }
                        }
                    }
                }
                for v in adt.variants() {
                    for f in &v.fields {
                        let fty = tcx.normalize_erasing_regions(self.env, Unnormalized::new_wip(f.ty(tcx, args)));
                        self.visit_ty(fty);
                    }
                }
            }
            ty::Foreign(_) => self.fact("ty:extern-type".into()),
            ty::Coroutine(..) => self.fact("ty:coroutine".into()),
            ty::CoroutineClosure(..) => self.fact("ty:coroutine-closure".into()),
            ty::CoroutineWitness(..) => self.fact("ty:coroutine-witness".into()),
            ty::UnsafeBinder(_) => self.fact("ty:unsafe-binder".into()),
            _ => self.fact(format!("ty:unexpected:{}", variant(&format!("{:?}", ty.kind())))),
        }
    }

    fn visit_pointee(&mut self, p: Ty<'tcx>) {
        let tcx = self.tcx;
        if !p.is_sized(tcx, self.env) {
            let tail = tcx.struct_tail_for_codegen(p, self.env);
            if tail != p {
                // a struct with an unsized last field (a custom DST: `RcInner<[T]>`, ...)
                self.fact("ty:custom-dst".into());
            }
        }
        self.visit_ty(p);
    }
}

fn variant(debug: &str) -> String {
    debug.split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap_or("?").to_string()
}

fn shim_name(def: &InstanceKind<'_>) -> String {
    variant(&format!("{def:?}"))
}

fn json_str(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

struct Cb;

impl rustc_driver::Callbacks for Cb {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        let mut c = Census {
            tcx,
            env: TypingEnv::fully_monomorphized(),
            queue: VecDeque::new(),
            seen: HashSet::new(),
            tys: HashSet::new(),
            allocs: HashSet::new(),
            vtables: HashSet::new(),
            facts: BTreeMap::new(),
            cur: String::new(),
            cur_local: false,
            functions: 0,
        };
        c.run();
        let mut out = format!("{{\"census\": 1, \"functions\": {}, \"facts\": {{", c.functions);
        for (i, (k, f)) in c.facts.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&format!(
                "\n  {}: {{\"n\": {}, \"local\": {}, \"at\": {}}}",
                json_str(k),
                f.n,
                f.local,
                json_str(&f.at)
            ));
        }
        out.push_str("\n}}");
        println!("{out}");
        rustc_driver::Compilation::Stop
    }
}

fn main() {
    let mut args: Vec<String> = std::env::args()
        .filter(|a| !a.starts_with("--minimize-") && !a.starts_with("--minirust-"))
        .collect();
    args.splice(1..1, DEFAULT_ARGS.iter().map(ToString::to_string));
    match std::env::var("MINIRUST_SYSROOT") {
        // A command that names its sysroot keeps it (the rustc-ui exporter passes minimize's
        // sysroot for tests with `rustc-env:`; a second `--sysroot` is a rustc error).
        Ok(_) if args.iter().any(|a| a.starts_with("--sysroot")) => {}
        Ok(dir) => args.insert(1, format!("--sysroot={dir}")),
        Err(_) => {
            eprintln!("mir-census: set MINIRUST_SYSROOT to the sysroot minimize built");
            std::process::exit(2);
        }
    }
    let code = rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut Cb));
    std::process::exit(if code == std::process::ExitCode::SUCCESS { 0 } else { 1 });
}
