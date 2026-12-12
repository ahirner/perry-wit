//! Worklist monomorphization and storage-join solver over dense indices.
use crate::source::{Arguments, MemberKind, SourceCall, SourceModule};
mod activation;
mod arrays;
mod callbacks;
mod calls;
mod classes;
mod compare;
mod escape;
mod eval;
mod exception;
mod layouts;
pub(crate) use exception::ExceptionDisplays;
use exception::PayloadUse;
mod expr;
mod facts;
mod instances;
mod ir;
mod member_writes;
mod members;
mod methods;
mod origins;
mod promises;
mod runtime;
mod unify;
mod writes;
use super::BitSet;
use super::boundary::{
    Builtin, BuiltinKey, GenericOwner, Home, Homes, LocalFlags, ModuleIndex, TemplateKind,
    global_parent,
};
use super::builtins;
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
use eval::first_type_var_name;
pub(crate) use facts::ProgramFlags;
use facts::{DynamicSource, Fact, Facts, Subscriptions};
pub(crate) use ir::*;
use layouts::ArgumentKey;
use origins::{Origins, Refs, Selector, Value};
use perry_hir::{
    ir::{CompareOp, Expr, LogicalOp, Stmt},
    types::{LocalId, Type as HirType},
};
use perry_wit_diagnostics::{Diagnostic, Result, codes, diag};
use pliron::context::Context;
pub(crate) use runtime::{GeneratedCall, GeneratedCalls, Runtime};
use std::collections::HashMap;
pub(crate) use writes::WriteEffects;

const INSTANCE_BUDGET: u16 = 256;

type InstanceKey = (
    TemplateId,
    Option<Receiver<ArgumentKey>>,
    CaptureOwner,
    ArgumentKey,
    ArgumentKey,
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

/// What a reader observes of the built-in members it reads, from least to most.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum BuiltinRead {
    /// Whether a member is installed, and its attributes: a write looks a key up along the
    /// prototype chain, where a frozen member makes it throw, and a key test or a deletion shows
    /// whether one is installed. Such a member is installed without its value.
    Presence,
    /// The value of a member under a key the reader does not name.
    Wildcard,
    /// The value of a member under a key the reader names, so calls through the reader reach it.
    Exact,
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
    /// The arguments the call passes, which `arguments.length` counts; `args` adds an
    /// `undefined` for each one it omits.
    given: usize,
}

impl<'a> InstanceReq<'a> {
    fn new(template: TemplateId, args: &'a [Ty], caller: Option<InstanceId>) -> Self {
        Self {
            given: args.len(),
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
    fn given(mut self, count: usize) -> Self {
        self.given = count;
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
}

struct EvalState<'h> {
    inst: InstanceId,
    receiver: Option<Receiver>,
    returned: Ty,
    has_return_value: bool,
    contract_result: Option<Ty>,
    guards: Guards<'h>,
    local_changed: bool,
    deferred: bool,
    current_span: Option<swc_common::Span>,
    /// The latest indexed read whose element type omits the `undefined` from a missing index.
    absent_element: Option<&'h Expr>,
    present_element: Option<&'h Expr>,
}

impl EvalState<'_> {
    fn may_read_missing_element(&self, expr: &Expr) -> bool {
        self.absent_element
            .is_some_and(|read| std::ptr::eq(read, expr))
    }

    fn new(inst: InstanceId, receiver: Option<Receiver>) -> Self {
        Self {
            inst,
            receiver,
            returned: Ty::BOTTOM,
            has_return_value: false,
            contract_result: None,
            guards: Guards::default(),
            local_changed: false,
            deferred: false,
            current_span: None,
            absent_element: None,
            present_element: None,
        }
    }
}

pub(crate) fn solve<'h, 'r: 'h>(
    ctx: &Context,
    hir: &'h SourceModule<'h>,
    (witnesses, resources): (
        Vec<hir_compat::SourceWitness<'r>>,
        hir_compat::ResourceClasses<ClassId>,
    ),
    (index, location_types): (&ModuleIndex<'h>, IdxVec<LocId, Ty>),
    decls: &Declarations,
    types: &mut TypeTable,
) -> Result<(Solved, hir_compat::Witnesses<'r, ExportRoot>)> {
    let mut solver = Solver::new(ctx, hir, index, location_types, decls, types);
    let (init_inst, exports) = solver.seed_roots(witnesses, resources)?;
    solver.run_worklist()?;
    let live = solver.analysis_instances();
    if !solver.instances.iter_enumerated().any(|(id, inst)| {
        live.contains(id.index())
            && matches!(
                index.view(inst.template).kind,
                TemplateKind::Function | TemplateKind::Closure(_)
            )
    }) {
        // The program's own functions, not the runtime module's, which only generated code
        // calls. One that reads `this` runs on any receiver.
        for (tid, view) in index.views.iter_enumerated() {
            if view.kind == TemplateKind::Function
                && !index.in_runtime(tid)
                && !view.is_generator
                && view.type_params.is_empty()
                && view.params.iter().all(|p| !matches!(p.ty, HirType::Any))
                && view.result != Ty::OPEN
            {
                let args = solver.declared_arguments(tid)?;
                let receiver = view.takes_receiver();
                let request = InstanceReq::new(tid, &args, None)
                    .receiver(receiver.then_some(Receiver::Object(Ty::DYNAMIC)));
                solver.request_instance(request)?;
            }
        }
        solver.run_worklist()?;
    }
    while solver.settle_empty_storage() {
        solver.run_worklist()?;
    }
    solver.verify_fixed_point()?;
    solver.verify_contracts(init_inst)?;
    let exports = solver.boundary_adapters(exports);
    Ok((solver.finish(init_inst), exports))
}

struct Solver<'h, 'a> {
    exception_displays: ExceptionDisplays,
    payload_uses: HashMap<Ty, PayloadUse>,
    resources: hir_compat::ResourceClasses<ClassInstId>,
    ctx: &'a Context,
    hir: &'h SourceModule<'h>,
    index: &'a ModuleIndex<'h>,

    decls: &'a Declarations<'a>,
    types: &'a mut TypeTable,
    facts: Facts,
    iterator_views: crate::engine::plans::SiteRows<LocId>,
    subscriptions: Subscriptions,
    worklist: Vec<InstanceId>,
    queued: BitSet,
    instances: IdxVec<InstanceId, Instance>,
    list_exports: IdxVec<TemplateId, Option<Option<crate::wit::WitValue<'h>>>>,
    instance_index: HashMap<InstanceKey, InstanceId>,
    template_counts: IdxVec<TemplateId, u16>,
    field_locs: Pool<FieldLocSpan, LocId>,
    dispatch_arms: Pool<DispatchArmSpan, DispatchArm>,
    boxed: IdxVec<BoxedId, DispatchArm>,
    /// Head of the boxed closure identities for each template.
    boxed_templates: IdxVec<TemplateId, Option<BoxedId>>,
    dispatch_arm_spans: Vec<DispatchArmSpan>,
    helpers: IdxVec<HelperId, HelperEntry>,
    helper_index: HashMap<HelperSpec, HelperId>,
    collapsed_locals: IdxVec<LocalIdx, Option<LocId>>,
    inst_written: IdxVec<InstanceId, BitSet>,
    inst_sites: IdxVec<InstanceId, InstanceSites>,
    inst_superseded: BitSet,
    collapsed_closures: BitSet,

    dict_reads: BitSet,
    /// For each built-in function, and for each static method template, the first instance that
    /// reads its name from a dynamic value, with the most it observes.
    builtin_readers: Vec<Option<(InstanceId, BuiltinRead)>>,
    static_readers: IdxVec<TemplateId, Option<(InstanceId, BuiltinRead)>>,
    class_insts: IdxVec<ClassInstId, ClassInst>,
    class_index: HashMap<(ClassId, ArgumentKey), ClassInstId>,
    type_bindings: IdxVec<InstanceId, Box<[TypeScope]>>,
    result_contracts: std::collections::BTreeSet<ResultContract<'h>>,
    /// Promise fulfillment cells shared through aliases have corresponding rejection storage.
    promise_rejections: HashMap<LocId, LocId>,
    /// Types of fresh callback results before writable fields widen their literals.
    callback_results: HashMap<InstanceId, Ty>,
    next_func_id: u32,
    sparse_writes: bool,
    /// Whether a write through a dynamic value can add an element or set a length, which leaves
    /// holes in a compiled array that dynamic code reaches ([Facts::dynamic_arrays]).
    dynamic_element_writes: bool,
    generated_calls: IdxVec<InstanceId, GeneratedCalls>,
    init_calls: std::collections::BTreeMap<Runtime, InstanceId>,
    active_site: Option<(InstanceId, super::types::ExprIdx)>,
    operands: HashMap<super::types::ExprIdx, Value>,
    /// Whether the program stores a dynamic value in a property, a descriptor or a prototype.
    places_dynamic: bool,
    raised: Value,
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

impl<'h, 'a> Solver<'h, 'a> {
    fn new(
        ctx: &'a Context,
        hir: &'h SourceModule<'h>,
        index: &'a ModuleIndex<'h>,
        mut values: IdxVec<LocId, Ty>,
        decls: &'a Declarations<'a>,
        types: &'a mut TypeTable,
    ) -> Self {
        if values.is_empty() {
            values.push(Ty::VOID);
        }
        let mut facts = Facts::new(values);
        for class in index.classes.values().filter(|c| c.hierarchy) {
            if let Some(template) = class.identity_template() {
                facts.dynamic.insert(template.index());
            }
            // The class reaches the homes of the built-in class it names. A parent that an
            // expression gives is a value the solver evaluates, which reaches its homes there.
            if let Some(name) = class.declaration.extends_name.as_deref() {
                facts.homes.insert(Homes::binding(name));
            }
        }
        Self {
            resources: Default::default(),
            ctx,
            hir,
            index,
            decls,
            types,
            facts,
            iterator_views: Default::default(),
            exception_displays: Default::default(),
            payload_uses: Default::default(),
            subscriptions: Subscriptions::default(),
            worklist: Vec::new(),
            queued: BitSet::default(),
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
            builtin_readers: vec![None; index.builtins().count()],
            static_readers: index.views.filled(None),
            class_insts: IdxVec::default(),
            class_index: HashMap::with_capacity(16),
            type_bindings: IdxVec::default(),
            result_contracts: Default::default(),
            promise_rejections: Default::default(),
            callback_results: HashMap::new(),
            next_func_id: index.max_func_id.saturating_add(1),
            sparse_writes: false,
            dynamic_element_writes: false,
            generated_calls: IdxVec::default(),
            init_calls: Default::default(),
            active_site: None,
            operands: HashMap::new(),
            places_dynamic: false,
            raised: Value::pending(Ty::BOTTOM),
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
        let entry = self.inst_sites[inst].entry(index, SiteEntry::default);
        let loc = match entry.resolution {
            Some(
                SiteResolution::Cell(loc) | SiteResolution::PromiseReaction { result: loc, .. },
            ) => loc,
            Some(SiteResolution::TypedArray(ty))
                if let Some(loc) = self.types.array_storage_loc(ty) =>
            {
                loc
            }
            _ => self.facts.alloc(Ty::BOTTOM),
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
        self.subscriptions
            .read_storage(&self.facts, Some(reader), loc)
            .1
    }

    fn write_loc(&mut self, loc: LocId, value: Ty) {
        self.facts.write(self.types, loc, value);
        if self.facts[loc] == Ty::DYNAMIC {
            self.make_dynamic(value);
        }
    }

    /// Open parameters and fields share one layout across writes. Incompatible references
    /// must keep their identity when read through the shared slot.
    pub(super) fn write_joined(&mut self, reader: InstanceId, loc: LocId, value: Ty) {
        self.write_loc(loc, value);
        let (root, joined) = self.facts.resolve(loc);
        if matches!(self.types.kind(joined), TyKind::Union(_))
            && (self.escaping_type(reader, joined) == Ty::DYNAMIC
                || self.array_receiver(reader, joined) == Ty::DYNAMIC)
        {
            self.facts.set(root, Ty::DYNAMIC);
        }
    }

    fn is_non_site_root(&self, inst_id: InstanceId) -> bool {
        let inst = &self.instances[inst_id];
        inst.caller.is_none()
            || matches!(
                self.index.view(inst.template).kind,
                TemplateKind::ClassConstructor(_) | TemplateKind::FieldInitializers(_)
            )
    }

    fn boxed_builtin_targets(&self) -> impl Iterator<Item = InstanceId> + '_ {
        self.boxed.iter().filter_map(|arm| {
            matches!(
                self.index.view(arm.identity.template).kind,
                TemplateKind::Builtin(..) | TemplateKind::BuiltinCall(..)
            )
            .then_some(arm.target)
        })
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
                self.boxed_builtin_targets().for_each(&mut instance);
            }
            FunctionTarget::Dispatcher(id) => {
                helper(id);
                if let HelperSpec::Dispatcher { arms, .. } = self.helpers[id].spec {
                    for arm in &self.dispatch_arms[arms] {
                        instance(arm.target);
                    }
                }
            }
        };
        let mut callback = |target: CallTarget| target.callee().into_iter().for_each(&mut function);
        let Some(resolution) = entry.resolution else {
            return;
        };
        resolution.immediate_calls().for_each(&mut callback);
        match resolution {
            SiteResolution::DisplayException { cases, .. } => {
                for case in &self.exception_displays[cases] {
                    if let Some(target) = case.method {
                        callback(target);
                    }
                }
            }
            SiteResolution::Boxed { arm, .. } => instance(self.boxed[arm].target),
            SiteResolution::ClassValue(class, member) => {
                if let Some(arm) = self.class_insts[class].boxed {
                    instance(self.boxed[arm].target);
                }
                if let Some(arm) = member {
                    instance(self.boxed[arm].target);
                }
            }
            SiteResolution::ClassNew(class_inst) => {
                self.class_insts[class_inst]
                    .constructor_calls()
                    .for_each(function);
            }
            SiteResolution::Promise {
                plan: PromisePlan::Invoke(executor),
                ..
            } => callback(executor.call),
            SiteResolution::PromiseReaction { helper: id, .. } => {
                if let HelperSpec::PromiseReaction(reaction) = self.helpers[id].spec {
                    for (call, _) in reaction.arguments().into_iter().flatten() {
                        callback(call);
                    }
                    if let Some(target) = reaction.assimilate {
                        instance(target);
                    }
                }
                helper(id);
            }
            SiteResolution::TimerStart { helper: id } => {
                if let HelperSpec::TimerRunner { cb_call, .. } = self.helpers[id].spec {
                    callback(cb_call);
                }
                helper(id);
            }
            _ => {}
        }
    }

    fn analysis_instances(&self) -> BitSet {
        self.live_instances(
            self.result_contracts.iter().map(|contract| contract.inst),
            |_| {},
        )
    }

    fn live_instances(
        &self,
        additional_roots: impl Iterator<Item = InstanceId>,
        mut helper: impl FnMut(HelperId),
    ) -> BitSet {
        let mut live = BitSet::default();
        let mut queue = Vec::new();
        let roots = self
            .instances
            .ids()
            .filter(|&id| self.is_non_site_root(id))
            .chain(
                self.boxed
                    .iter()
                    .filter(|arm| {
                        self.index
                            .view(arm.identity.template)
                            .kind
                            .is_class_member()
                    })
                    .map(|arm| arm.target),
            )
            .chain(additional_roots);
        for id in roots {
            let idx = id.index();
            if !self.inst_superseded.contains(idx) && live.insert(idx) {
                queue.push(id);
            }
        }
        let mut builtin_by_reader = self.instances.filled(Vec::new());
        for (template, reader) in self.index.builtins().zip(&self.builtin_readers) {
            if let Some((reader, BuiltinRead::Exact)) = *reader
                && let Some(arm) = self.boxed_templates[template]
            {
                builtin_by_reader[reader].push(self.boxed[arm].target);
            }
        }
        // A live constructor links its parent constructor as its prototype.
        for arm in self.boxed.iter() {
            if let TemplateKind::Builtin(builtin) = self.index.view(arm.identity.template).kind
                && let Some(name) = builtin.parent()
                && let Some(parent) = self.index.global_builtin(name)
                && let Some(parent) = self.boxed_templates[parent]
            {
                builtin_by_reader[arm.target].push(self.boxed[parent].target);
            }
        }
        for (caller, calls) in self.generated_calls.iter_enumerated() {
            builtin_by_reader[caller].extend(calls.values().map(|call| call.target));
        }
        let mut head = 0usize;
        while let Some(&caller) = queue.get(head) {
            head += 1;
            for &target in &builtin_by_reader[caller] {
                if live.insert(target.index()) {
                    queue.push(target);
                }
            }
            for (_, entry) in &self.inst_sites[caller].0 {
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
        let live = self.analysis_instances();
        self.template_counts.as_mut_slice().fill(0);
        for (id, inst) in self.instances.iter_enumerated() {
            let idx = id.index();
            if live.contains(idx) {
                bump_count(&mut self.template_counts, inst.template);
            } else if self.inst_superseded.insert(idx) {
                self.inst_sites[id].0.clear();
                self.subscriptions.forget(id);
            }
        }
    }

    fn enqueue(&mut self, inst: InstanceId) {
        if !self.inst_superseded.contains(inst.index()) && self.queued.insert(inst.index()) {
            self.worklist.push(inst);
        }
    }

    fn run_worklist(&mut self) -> Result<()> {
        let mut wave = Vec::new();
        let mut waves = 0usize;
        while !self.worklist.is_empty() {
            let wave_limit = 1024usize.max(self.instances.len().saturating_mul(8));
            if waves >= wave_limit {
                return Err(Diagnostic::internal(
                    "type inference solver did not reach a fixed point within the wave limit",
                ));
            }
            waves += 1;
            std::mem::swap(&mut wave, &mut self.worklist);
            for inst_id in wave.drain(..) {
                self.queued.remove(inst_id.index());
                if !self.inst_superseded.contains(inst_id.index()) {
                    self.evaluate_instance(inst_id)?;
                }
            }
            self.activate_builtins()?;
            // Finish discovering requested bodies before replaying their readers.
            // Keep every dirty fact until the queued requests have been visited.
            if self.worklist.is_empty() {
                self.enqueue_affected();
            }
        }
        Ok(())
    }

    /// Queue the instances that read a fact that changed.
    fn enqueue_affected(&mut self) {
        for reader in self.subscriptions.affected(&self.facts.dirty) {
            if !self.inst_superseded.contains(reader.index()) && self.queued.insert(reader.index())
            {
                self.worklist.push(reader);
            }
        }
        self.facts.dirty.iter_mut().for_each(BitSet::make_empty);
    }

    /// At the fixed point, an empty array has element type `never`, and an uninitialized
    /// declared field that no assignment reached, or a constructor parameter that no
    /// construction reached, holds `undefined`.
    fn settle_empty_storage(&mut self) -> bool {
        let empty: Vec<LocId> = (self.types.ids())
            .filter_map(|ty| match self.types.kind(ty) {
                TyKind::Cell { loc, kind } if kind.is_array() => Some(loc),
                _ => None,
            })
            .filter(|&loc| self.facts.resolve(loc).1 == Ty::BOTTOM)
            .collect();
        for &loc in &empty {
            self.write_cell(loc, Ty::NEVER);
        }
        let mut changed = !empty.is_empty();
        for instance in self.class_insts.iter() {
            let fields = &self.index.class(instance.class).fields;
            for (&(field, _), &loc) in fields.iter().zip(&self.field_locs[instance.field_locs]) {
                if field.init.is_none()
                    && !matches!(field.ty, HirType::Any | HirType::Unknown)
                    && self.facts.resolve(loc).1 == Ty::BOTTOM
                {
                    self.facts.write(self.types, loc, Ty::VOID);
                    changed = true;
                }
            }
            let Some(ctor) = instance.ctor_inst else {
                continue;
            };
            let params = self
                .index
                .view(self.instances[ctor].template)
                .fixed_params();
            for loc in self.instances[ctor].activation.locations().take(params) {
                if self.facts.resolve(loc).1 == Ty::BOTTOM {
                    self.facts.write(self.types, loc, Ty::VOID);
                    changed = true;
                }
            }
        }
        if !changed {
            changed = self.settle_references();
        }
        self.enqueue_affected();
        changed
    }

    fn verify_fixed_point(&mut self) -> Result<()> {
        if !cfg!(any(test, debug_assertions)) {
            return Ok(());
        }
        let live = self.analysis_instances();
        let live_ids: Vec<InstanceId> = self
            .instances
            .iter_enumerated()
            .filter_map(|(id, _)| live.contains(id.index()).then_some(id))
            .collect();
        let prev_inst_count = self.instances.len();
        let prev_loc_count = self.facts.len();
        let origin_sizes = self.facts.origins.sizes();
        let prev_collapsed = self.collapsed_closures.clone();
        self.facts.dirty.iter_mut().for_each(BitSet::make_empty);
        for id in live_ids {
            let mut observed = self.subscriptions.inputs[id].clone();
            observed.sort_unstable();
            self.evaluate_instance(id)?;
            if self.subscriptions.inputs[id]
                .iter()
                .any(|fact| observed.binary_search(fact).is_err())
            {
                return Err(Diagnostic::internal(
                    "fixed-point check discovered a dependency",
                ));
            }
        }
        if self.collapsed_closures != prev_collapsed {
            return Err(Diagnostic::internal(
                "fixed-point check collapsed a new closure",
            ));
        }
        if self.instances.len() != prev_inst_count {
            return Err(Diagnostic::internal(
                "fixed-point check spawned a new instance",
            ));
        }
        if self.facts.origins.sizes() != origin_sizes {
            return Err(Diagnostic::internal(
                "fixed-point check extended the origin graph",
            ));
        }
        if self.facts.len() != prev_loc_count {
            return Err(Diagnostic::internal(
                "fixed-point check allocated a storage location",
            ));
        }
        if !self.worklist.is_empty() {
            return Err(Diagnostic::internal(
                "fixed-point check mutated a local frame slot",
            ));
        }
        if self.facts.dirty.iter().any(|bits| !bits.is_empty()) {
            return Err(Diagnostic::internal(
                "fixed-point check changed a solver fact",
            ));
        }
        Ok(())
    }

    pub(super) fn intern_dispatch_arms(&mut self, arms: &[DispatchArm]) -> DispatchArmSpan {
        for &span in &self.dispatch_arm_spans {
            if &self.dispatch_arms[span] == arms {
                return span;
            }
        }
        let span = self.dispatch_arms.extend(arms.iter().copied());
        self.dispatch_arm_spans.push(span);
        span
    }

    pub(super) fn intern_helper(&mut self, spec: HelperSpec, byte_offset: u32) -> HelperId {
        if let Some(&id) = self.helper_index.get(&spec) {
            let offset = &mut self.helpers[id].byte_offset;
            if !hir_compat::has_source_offset(*offset) {
                *offset = byte_offset;
            }
            return id;
        }
        let id = self.helpers.push(HelperEntry { spec, byte_offset });
        self.helper_index.insert(spec, id);
        id
    }

    fn verify_contracts(&mut self, init: InstanceId) -> Result<()> {
        for contract in &self.result_contracts {
            let inst = &self.instances[contract.inst];
            let actual = self
                .callback_results
                .get(&contract.inst)
                .copied()
                .unwrap_or(self.facts[inst.return_loc]);
            let logical = if inst.declared_result.is_none()
                && matches!(
                    self.types.kind(actual),
                    TyKind::Cell {
                        kind: CellKind::Array,
                        ..
                    }
                ) {
                self.facts.written_elements(
                    self.types,
                    init,
                    self.facts.values[inst.return_loc].refs,
                )
            } else {
                None
            };
            let actual = logical.map_or(actual, |element| self.types.array(element));
            if !self
                .types
                .accepts_result(self.ctx, self.decls, contract.expected, actual, |loc| {
                    Some(self.facts.resolve(loc).1)
                })
            {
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
