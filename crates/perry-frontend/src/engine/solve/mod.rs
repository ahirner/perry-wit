//! Worklist monomorphization and storage-join solver over dense indices.
use crate::source::{Arguments, MemberKind, SourceCall, SourceModule};
mod array_layouts;
mod arrays;
mod callbacks;
pub(crate) use calls::CallOrigin;
mod calls;
mod escape;
mod eval;
mod evaluation;
pub(crate) use evaluation::Evaluation;
mod expr;
mod facts;
mod instances;
mod ir;
mod members;
mod methods;
pub(crate) use methods::MethodMember;
mod promises;
mod writes;
use super::BitSet;
use super::boundary::{GenericOwner, LocalFlags, ModuleIndex, TemplateKind};
use super::builtins::{self, MethodResultArgs};
use super::types::{
    ActivationSpan, BoxedId, CaptureOwner, CellKind, ClassId, ClassInstId, DispatchArmSpan,
    FieldLocSpan, FuncIdentity, HelperId, Idx, IdxVec, InstanceId, LocId, LocalIdx, ObjectProp,
    Pool, TemplateId, Ty, TyKind, TypeContext, TypeTable,
};
use crate::{
    Absence, hir_compat,
    narrowing::{DefinedGuard, Guards},
    shapes::{self, Declarations},
};
use array_layouts::{ArgumentKey, ArrayLayouts};
use eval::first_type_var_name;
use facts::{Fact, Facts, Subscriptions};
pub(crate) use ir::*;
use perry_hir::{
    ir::{CompareOp, Expr, LogicalOp, Stmt},
    types::{LocalId, Type as HirType},
};
use perry_wit_diagnostics::{Diagnostic, Result, codes, diag};
use pliron::context::Context;
use std::collections::HashMap;
pub(crate) use writes::{CallWrites, WriteEffects};

const INSTANCE_BUDGET: u16 = 256;

type InstanceKey = (
    TemplateId,
    Option<Receiver<ArgumentKey>>,
    CaptureOwner,
    ArgumentKey,
    Ty,
    Option<Ty>,
    Ty,
    Invocation,
);

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ResultContract<'h> {
    byte_offset: u32,
    caller: InstanceId,
    parameter: LocalId,
    inst: InstanceId,
    expected: Ty,
    param_name: &'h str,
}

#[derive(Clone, Copy)]
struct TypeScope {
    declaration: GenericOwner,
    arguments: Ty,
}

impl ModuleIndex<'_> {
    fn substitute(&self, types: &mut TypeTable, ty: Ty, scopes: &[TypeScope]) -> Ty {
        if scopes.is_empty() {
            return ty;
        }
        types.substitute_with(ty, |types, name| {
            scopes.iter().find_map(|scope| {
                let &ordinal = self.type_slots.get(&(scope.declaration, name))?;
                Some(
                    types
                        .tuple_slice(scope.arguments)
                        .get(ordinal)
                        .copied()
                        .unwrap_or(Ty::OPEN),
                )
            })
        })
    }
}

struct InstanceReq<'a> {
    witness: Option<&'a hir_compat::SourceWitness<'a>>,
    template: TemplateId,
    receiver: Option<Receiver>,
    capture_owner: CaptureOwner,
    args: &'a [Ty],
    explicit_type_args: &'a [Ty],
    call_byte_offset: u32,
    caller: Option<InstanceId>,
    invocation: Invocation,
}

impl<'a> InstanceReq<'a> {
    fn new(template: TemplateId, args: &'a [Ty], caller: Option<InstanceId>) -> Self {
        Self {
            template,
            witness: None,
            receiver: None,
            capture_owner: CaptureOwner::None,
            args,
            explicit_type_args: &[],
            call_byte_offset: 0,
            caller,
            invocation: Invocation::Function,
        }
    }
    fn receiver(mut self, r: Option<Receiver>) -> Self {
        self.receiver = r;
        self
    }
    fn owner(mut self, o: CaptureOwner) -> Self {
        self.capture_owner = o;
        self
    }
    fn type_args(mut self, t: &'a [Ty]) -> Self {
        self.explicit_type_args = t;
        self
    }
    fn at(mut self, offset: u32) -> Self {
        self.call_byte_offset = offset;
        self
    }
    fn variable_arity(mut self, variable: bool) -> Self {
        if variable {
            self.invocation = Invocation::VariableArity;
        }
        self
    }
    fn callback(mut self, lexical: bool) -> Self {
        if lexical {
            self.invocation = Invocation::Lexical;
        }
        self
    }
}

pub(crate) struct EvalState<'h> {
    inst: InstanceId,
    receiver: Option<Receiver>,
    returned: Ty,
    has_return_value: bool,
    guards: Guards<'h>,
    local_changed: bool,
    current_span: Option<swc_common::Span>,
}

impl EvalState<'_> {
    fn new(inst: InstanceId, receiver: Option<Receiver>) -> Self {
        Self {
            inst,
            receiver,
            returned: Ty::BOTTOM,
            has_return_value: false,
            guards: Guards::default(),
            local_changed: false,
            current_span: None,
        }
    }
}

pub(super) fn solve<'h, 'r: 'h>(
    ctx: &Context,
    hir: &SourceModule<'h>,
    (witnesses, resources): (
        Vec<hir_compat::SourceWitness<'r>>,
        hir_compat::ResourceClasses<ClassId>,
    ),
    (index, strings): (&ModuleIndex<'h>, crate::source::ConstantStrings<'h>),
    decls: &Declarations,
    types: &mut TypeTable,
) -> Result<(
    Solved<'h>,
    hir_compat::ResourceClasses<ClassInstId>,
    hir_compat::Witnesses<'r, ExportRoot>,
)> {
    let mut state = Inference::new(index, strings);
    let mut solver = Solver::new(
        ctx,
        hir,
        index,
        decls,
        types,
        &mut state,
        Some(Subscriptions::default()),
    );
    let (init_inst, resources, exports) = solver.seed_roots(witnesses, resources)?;
    solver.run_worklist()?;
    let live = solver.live_instances(|_| {});
    if !solver.state.instances.iter_enumerated().any(|(id, inst)| {
        live.contains(id.index())
            && matches!(
                index.view(inst.template).kind,
                TemplateKind::Function | TemplateKind::Closure(_)
            )
    }) {
        for (tid, view) in index.views.iter_enumerated() {
            if view.kind == TemplateKind::Function
                && !view.is_generator
                && view.type_params.is_empty()
                && view.params.iter().all(|p| !matches!(p.ty, HirType::Any))
                && view.result != Ty::OPEN
            {
                let args = solver.declared_arguments(tid)?;
                solver.request_instance(InstanceReq::new(tid, &args, None))?;
            }
        }
        solver.run_worklist()?;
    }
    solver.verify_fixed_point()?;
    solver.verify_contracts()?;
    let mut live_helpers = BitSet::default();
    let live_instances = solver.live_instances(|id| {
        live_helpers.insert(id.index());
    });
    let writes = solver.write_effects(&live_instances);
    state.facts.freeze();
    for (instance, sites) in state.inst_sites.as_mut_slice().iter_mut().enumerate() {
        if !live_instances.contains(instance) {
            sites.0.clear();
        }
    }
    Ok((
        Solved {
            state,
            init_inst,
            live_instances,
            live_helpers,
            writes,
        },
        resources,
        exports,
    ))
}

pub(crate) struct Solver<'h, 'a> {
    subscriptions: Option<Subscriptions>,
    worklist: Vec<InstanceId>,
    queued: BitSet,
    result_contracts: std::collections::BTreeSet<ResultContract<'h>>,
    ctx: &'a Context,
    hir: &'a SourceModule<'h>,
    index: &'a ModuleIndex<'h>,
    decls: &'a Declarations<'a>,
    types: &'a mut TypeTable,
    state: &'a mut Inference<'h>,
}

pub(crate) struct Inference<'h> {
    pub(crate) strings: crate::source::ConstantStrings<'h>,
    pub(crate) facts: Facts,
    arrays: ArrayLayouts,
    pub(crate) instances: IdxVec<InstanceId, Instance>,
    list_exports: IdxVec<TemplateId, Option<Option<crate::wit::WitValue<'h>>>>,
    instance_index: HashMap<InstanceKey, InstanceId>,
    template_counts: IdxVec<TemplateId, u16>,
    pub(crate) field_locs: Pool<FieldLocSpan, LocId>,
    pub(crate) dispatch_arms: Pool<DispatchArmSpan, DispatchArm>,
    pub(crate) boxed: IdxVec<BoxedId, DispatchArm>,
    /// Head of the boxed closure identities for each template.
    pub(crate) boxed_templates: IdxVec<TemplateId, Option<BoxedId>>,
    dispatch_arm_spans: Vec<DispatchArmSpan>,
    pub(crate) helpers: IdxVec<HelperId, HelperEntry>,
    helper_index: HashMap<HelperSpec, HelperId>,
    pub(crate) collapsed_locals: IdxVec<LocalIdx, Option<LocId>>,
    inst_written: IdxVec<InstanceId, BitSet>,
    pub(in crate::engine) inst_sites: InstanceSites,
    inst_superseded: BitSet,
    collapsed_closures: BitSet,

    pub(crate) dict_reads: BitSet,
    pub(crate) class_insts: IdxVec<ClassInstId, ClassInst>,
    class_index: HashMap<(ClassId, ArgumentKey), ClassInstId>,
    type_bindings: IdxVec<InstanceId, Box<[TypeScope]>>,
    next_func_id: u32,
    pub(crate) sparse_writes: bool,
}

pub(crate) fn attach_inst_chain(
    instances: &IdxVec<InstanceId, Instance>,
    index: &ModuleIndex<'_>,
    locations: &crate::hir_compat::Locations<'_>,
    mut err: Diagnostic,
    mut cursor: InstanceId,
) -> Diagnostic {
    for _ in 0..16 {
        let Some(inst) = instances.get(cursor) else {
            break;
        };
        if inst.template == TemplateId::INIT {
            break;
        }
        if hir_compat::has_source_offset(inst.call_byte_offset) {
            let msg = format!(
                "while instantiating '{}'",
                index.view(inst.template).display_name(locations)
            );
            err = match locations.call_span(inst.call_byte_offset) {
                Some(span) => err.with_spanned_note(span, msg),
                None => err.with_note(msg),
            };
        }
        let Some(next) = inst.caller else { break };
        cursor = next;
    }
    err
}

fn bump_count(counts: &mut IdxVec<TemplateId, u16>, template: TemplateId) {
    let count = &mut counts[template];
    *count = count.saturating_add(1);
}

impl TypeContext for Solver<'_, '_> {
    fn types(&mut self) -> &mut TypeTable {
        self.types
    }
}

#[derive(PartialEq, Eq)]
pub(crate) struct FixedPoint {
    instances: usize,
    locations: usize,
    helpers: usize,
    classes: usize,
    boxed: usize,
    collapsed: usize,
}

impl Inference<'_> {
    pub(crate) fn fixed_point(&self) -> FixedPoint {
        FixedPoint {
            instances: self.instances.len(),
            locations: self.facts.len(),
            helpers: self.helpers.len(),
            classes: self.class_insts.len(),
            boxed: self.boxed.len(),
            collapsed: self.collapsed_closures.count(),
        }
    }

    pub(crate) fn check_fixed_point(&self, before: FixedPoint) -> Result<()> {
        if self.fixed_point() != before || self.facts.dirty.iter().any(|bits| !bits.is_empty()) {
            return Err(Diagnostic::internal(
                "evaluation changed a converged solver fact",
            ));
        }
        Ok(())
    }
}

impl<'h> Inference<'h> {
    fn new(index: &ModuleIndex<'h>, strings: crate::source::ConstantStrings<'h>) -> Self {
        let mut values = index.location_types.clone();
        if values.is_empty() {
            values.push(Ty::VOID);
        }
        let mut facts = Facts::new(values);
        for class in index.classes.values().filter(|c| c.hierarchy) {
            if let Some(template) = class.identity_template() {
                facts.dynamic.insert(template.index());
            }
        }
        Self {
            strings,
            facts,
            arrays: Default::default(),
            instances: IdxVec::default(),
            list_exports: index.views.filled(None),
            instance_index: HashMap::with_capacity(64),
            template_counts: index.views.filled(0),
            field_locs: Pool::default(),
            dispatch_arms: Pool::default(),
            boxed: Default::default(),
            boxed_templates: index.views.filled(None),
            dispatch_arm_spans: Vec::new(),
            helpers: IdxVec::default(),
            helper_index: HashMap::with_capacity(16),
            collapsed_locals: index.locals.rows.filled(None),
            inst_written: IdxVec::default(),
            inst_sites: IdxVec::default(),
            inst_superseded: BitSet::default(),
            collapsed_closures: BitSet::default(),

            dict_reads: BitSet::default(),
            class_insts: IdxVec::default(),
            class_index: HashMap::with_capacity(16),
            type_bindings: IdxVec::default(),
            next_func_id: index.max_func_id.saturating_add(1),
            sparse_writes: false,
        }
    }
}

impl<'h, 'a> Solver<'h, 'a> {
    fn new(
        ctx: &'a Context,
        hir: &'a SourceModule<'h>,
        index: &'a ModuleIndex<'h>,
        decls: &'a Declarations<'a>,
        types: &'a mut TypeTable,
        state: &'a mut Inference<'h>,
        subscriptions: Option<Subscriptions>,
    ) -> Self {
        Self {
            ctx,
            hir,
            index,
            decls,
            types,
            state,
            subscriptions,
            worklist: Vec::new(),
            queued: BitSet::default(),
            result_contracts: Default::default(),
        }
    }

    fn storage_site(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        kind: CellKind,
    ) -> Result<(&mut SiteEntry, LocId, Ty)> {
        let index = self
            .index
            .expressions
            .index(expr)
            .ok_or_else(|| Diagnostic::internal("missing storage site for expression"))?;
        let entry = self.state.inst_sites[inst].entry(index, SiteEntry::default);
        let loc = match entry.resolution {
            Some(
                SiteResolution::Cell(loc) | SiteResolution::PromiseReaction { result: loc, .. },
            ) => loc,
            Some(SiteResolution::TypedArray(ty))
                if let TyKind::Cell { loc, .. } = self.types.kind(ty) =>
            {
                loc
            }
            _ => self.state.facts.alloc(Ty::BOTTOM),
        };
        Ok((entry, loc, self.types.cell(loc, kind)))
    }

    fn alloc_expr_cell(&mut self, inst: InstanceId, expr: &Expr, kind: CellKind) -> Result<Ty> {
        let (site, loc, cell) = self.storage_site(inst, expr, kind)?;
        site.resolution = Some(if kind.is_array() {
            SiteResolution::TypedArray(cell)
        } else {
            SiteResolution::Cell(loc)
        });
        Ok(cell)
    }

    fn read_loc(&mut self, loc: LocId, reader: InstanceId) -> Ty {
        let (loc, ty) = self.state.facts.resolve(loc);
        if let Some(subscriptions) = &mut self.subscriptions {
            subscriptions.read(reader, Fact::Storage(loc));
        }
        ty
    }

    fn write_loc(&mut self, loc: LocId, value: Ty) {
        self.state.facts.write(self.types, loc, value);
        self.absorb_functions(loc, value);
    }

    /// A function written into a dynamic location becomes a dynamic object.
    pub(super) fn absorb_functions(&mut self, loc: LocId, value: Ty) {
        if self.state.facts[loc] == Ty::DYNAMIC && self.types.has_func(value) {
            self.make_dynamic(value);
        }
    }

    fn is_non_site_root(&self, inst_id: InstanceId) -> bool {
        let inst = &self.state.instances[inst_id];
        inst.caller.is_none()
            || matches!(
                self.index.view(inst.template).kind,
                TemplateKind::ClassConstructor(_) | TemplateKind::FieldInitializers(_)
            )
    }

    fn for_each_site_target(
        &self,
        entry: &SiteEntry,
        mut instance: impl FnMut(InstanceId),
        mut helper: impl FnMut(HelperId),
    ) {
        let mut function = |target| match target {
            FunctionTarget::Direct(target) | FunctionTarget::Closure(target) => instance(target),
            FunctionTarget::Boxed(id) => {
                helper(id);
                for arm in self.state.boxed.iter().filter(|arm| {
                    matches!(
                        self.index.view(arm.identity.template).kind,
                        TemplateKind::Builtin(..)
                    )
                }) {
                    instance(arm.target);
                }
            }
            FunctionTarget::Dispatcher(id) => {
                helper(id);
                if let HelperSpec::Dispatcher { arms, .. } = self.state.helpers[id].spec {
                    for arm in &self.state.dispatch_arms[arms] {
                        instance(arm.target);
                    }
                }
            }
        };
        if let Some(OperandUse::Callback(target)) = entry.operand {
            function(target);
        }
        let mut callback = |target: CallTarget| target.callee().into_iter().for_each(&mut function);
        let Some(resolution) = entry.resolution else {
            return;
        };
        match resolution {
            SiteResolution::Call(target) => callback(target),
            SiteResolution::Boxed { arm, .. } | SiteResolution::ClassValue(_, Some(arm)) => {
                instance(self.state.boxed[arm].target)
            }
            SiteResolution::DynamicMember(Some(target)) => function(target),
            SiteResolution::ReadMember(target)
            | SiteResolution::WriteMember(target)
            | SiteResolution::Callback { target } => instance(target),
            SiteResolution::UpdateMember { get, set } => {
                get.into_iter().chain(set).for_each(instance);
            }
            SiteResolution::ClassNew(class_inst) => {
                let class = &self.state.class_insts[class_inst];
                if let Some(target) = class.prototype {
                    function(target);
                }
                class
                    .initializer
                    .into_iter()
                    .chain(class.ctor_inst)
                    .for_each(instance);
            }
            SiteResolution::PromiseNew {
                executor: Some(executor),
                ..
            } => {
                callback(executor.call);
            }
            SiteResolution::PromiseReaction { helper: id, .. } => {
                if let HelperSpec::PromiseReaction(reaction) = self.state.helpers[id].spec {
                    for (call, _) in reaction.arguments().into_iter().flatten() {
                        callback(call);
                    }
                }
                helper(id);
            }
            SiteResolution::TimerStart { helper: id } => {
                if let HelperSpec::TimerRunner { cb_call, .. } = self.state.helpers[id].spec {
                    callback(cb_call);
                }
                helper(id);
            }
            _ => {}
        }
    }

    fn live_instances(&self, mut helper: impl FnMut(HelperId)) -> BitSet {
        let mut live = BitSet::default();
        let mut queue = Vec::new();
        let roots = self
            .state
            .instances
            .ids()
            .filter(|&id| self.is_non_site_root(id))
            .chain(
                self.state
                    .boxed
                    .iter()
                    .filter(|arm| {
                        self.index
                            .view(arm.identity.template)
                            .kind
                            .is_class_member()
                    })
                    .map(|arm| arm.target),
            )
            .chain(self.result_contracts.iter().map(|contract| contract.inst));
        for id in roots {
            let idx = id.index();
            if !self.state.inst_superseded.contains(idx) && live.insert(idx) {
                queue.push(id);
            }
        }
        let mut head = 0usize;
        while let Some(&caller) = queue.get(head) {
            head += 1;
            for (_, entry) in &self.state.inst_sites[caller].0 {
                self.for_each_site_target(
                    entry,
                    |target| {
                        if live.insert(target.index()) {
                            queue.push(target);
                        }
                    },
                    &mut helper,
                );
            }
        }
        live
    }

    fn prune_unreachable(&mut self) {
        let live = self.live_instances(|_| {});
        self.state.template_counts.as_mut_slice().fill(0);
        for (id, inst) in self.state.instances.iter_enumerated() {
            let idx = id.index();
            if live.contains(idx) {
                bump_count(&mut self.state.template_counts, inst.template);
            } else if self.state.inst_superseded.insert(idx) {
                self.state.inst_sites[id].0.clear();
                if let Some(subscriptions) = &mut self.subscriptions {
                    subscriptions.forget(id);
                }
            }
        }
    }

    fn enqueue(&mut self, inst: InstanceId) {
        if !self.state.inst_superseded.contains(inst.index()) && self.queued.insert(inst.index()) {
            self.worklist.push(inst);
        }
    }

    fn run_worklist(&mut self) -> Result<()> {
        let mut wave = Vec::new();
        let mut waves = 0usize;
        while !self.worklist.is_empty() {
            let wave_limit = 1024usize.max(self.state.instances.len().saturating_mul(8));
            if waves >= wave_limit {
                return Err(Diagnostic::internal(
                    "type inference solver did not reach a fixed point within the wave limit",
                ));
            }
            waves += 1;
            std::mem::swap(&mut wave, &mut self.worklist);
            for inst_id in wave.drain(..) {
                self.queued.remove(inst_id.index());
                if !self.state.inst_superseded.contains(inst_id.index()) {
                    self.evaluate_instance(inst_id)?;
                }
            }
            for reader in self
                .subscriptions
                .iter()
                .flat_map(|s| s.affected(&self.state.facts.dirty))
            {
                if !self.state.inst_superseded.contains(reader.index())
                    && self.queued.insert(reader.index())
                {
                    self.worklist.push(reader);
                }
            }
            self.state
                .facts
                .dirty
                .iter_mut()
                .for_each(BitSet::make_empty);
        }
        Ok(())
    }

    fn verify_fixed_point(&mut self) -> Result<()> {
        if !cfg!(any(test, debug_assertions)) {
            return Ok(());
        }
        let live = self.live_instances(|_| {});
        let live_ids: Vec<InstanceId> = self
            .state
            .instances
            .iter_enumerated()
            .filter_map(|(id, _)| live.contains(id.index()).then_some(id))
            .collect();
        let before = self.state.fixed_point();
        self.state
            .facts
            .dirty
            .iter_mut()
            .for_each(BitSet::make_empty);
        for id in live_ids {
            self.evaluate_instance(id)?;
        }
        if !self.worklist.is_empty() {
            return Err(Diagnostic::internal(
                "fixed-point check mutated a local frame slot",
            ));
        }
        self.state.check_fixed_point(before)
    }

    pub(super) fn intern_dispatch_arms(&mut self, arms: &[DispatchArm]) -> DispatchArmSpan {
        for &span in &self.state.dispatch_arm_spans {
            if &self.state.dispatch_arms[span] == arms {
                return span;
            }
        }
        let span = self.state.dispatch_arms.extend(arms.iter().copied());
        self.state.dispatch_arm_spans.push(span);
        span
    }

    pub(super) fn intern_helper(&mut self, spec: HelperSpec, byte_offset: u32) -> HelperId {
        if let Some(&id) = self.state.helper_index.get(&spec) {
            let offset = &mut self.state.helpers[id].byte_offset;
            if !hir_compat::has_source_offset(*offset) {
                *offset = byte_offset;
            }
            return id;
        }
        let id = self.state.helpers.push(HelperEntry { spec, byte_offset });
        self.state.helper_index.insert(spec, id);
        id
    }

    fn verify_contracts(&mut self) -> Result<()> {
        for contract in &self.result_contracts {
            let inst = &self.state.instances[contract.inst];
            let raw_actual = self.state.facts[inst.return_loc];
            let actual = self
                .types
                .promise_argument(raw_actual, |loc| self.state.facts[loc]);
            if !self.types.accepts(contract.expected, actual) {
                return Err(self.hir.locations.annotate_call(
                    diag!(
                        codes::TYPE_MISMATCH,
                        "callback result does not match the declared result of parameter '{}'",
                        contract.param_name
                    ),
                    contract.byte_offset,
                ));
            }
        }
        Ok(())
    }
}

impl<'h> super::Specialization<'h> {
    pub(crate) fn evaluate<R>(
        &mut self,
        ctx: &Context,
        hir: &SourceModule<'h>,
        decls: &Declarations,
        types: &mut TypeTable,
        (inst, guards): (InstanceId, &mut Guards<'h>),
        evaluate: impl FnOnce(&mut Solver<'h, '_>, &mut EvalState<'h>) -> Result<R>,
    ) -> Result<R> {
        let mut s = EvalState::new(inst, self.solved.state.instances[inst].receiver);
        std::mem::swap(&mut s.guards, guards);
        let mut solver = Solver::new(
            ctx,
            hir,
            self.index,
            decls,
            types,
            &mut self.solved.state,
            None,
        );
        let result = evaluate(&mut solver, &mut s);
        std::mem::swap(&mut s.guards, guards);
        result
    }
}
