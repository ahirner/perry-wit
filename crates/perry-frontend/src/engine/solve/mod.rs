//! Worklist monomorphization and storage-join solver over dense indices.
use crate::source::{ArgumentMode, Arguments, ClassHome, MemberKind, SourceCall, SourceModule};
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
mod locations;
pub(crate) use exception::ExceptionDisplays;
use exception::PayloadUse;
mod exports;
mod expr;
mod facts;
mod instances;
mod ir;
mod member_writes;
mod members;
mod methods;
mod origins;
mod promises;
mod protocol;
mod runtime;
mod sites;
mod subscriptions;
mod unify;
mod writes;
use super::BitSet;
use super::boundary::{
    ArgumentsUse, BuiltinKey, GenericOwner, Home, Homes, LocalFlags, ModuleIndex, TemplateKind,
};
use super::builtins;
use super::types::{
    BoxedId, CaptureOwner, CellKind, ClassId, ClassInstId, DispatcherId, FuncIdentity, Idx, IdxVec,
    InstanceId, InvocationId, LocId, LocalIdx, LocationSpan, ObjectProp, Pool, Rebinding,
    TemplateId, Ty, TyKind, TypeContext, TypeTable, placed,
};
use crate::{
    Absence, hir_compat,
    narrowing::{Delivery, Execution, Guards},
    shapes::{self, Declarations},
};
pub(crate) use facts::ProgramFlags;
mod events;
use events::{DynamicSource, Fact, Flag, Point};
use facts::Facts;
pub(crate) use ir::*;
use layouts::ArgumentKey;
use locations::Locations;
use origins::{Origins, Provenance, Selector, Value};
use perry_hir::{
    ir::{CompareOp, Expr, LogicalOp, Stmt},
    types::{LocalId, Type as HirType},
};
use perry_wit_diagnostics::{Diagnostic, Result, codes, diag};
use pliron::context::Context;
use property::{Change, Property};
pub(crate) use protocol::{IteratorTargets, Runtime};
pub(crate) use runtime::GeneratedCalls;
use runtime::Iteration;
use rustc_hash::FxHashMap as HashMap;
pub(crate) use sites::Invocation;
pub(super) use sites::PropertyCall;
mod property;
use property::Write;
use writes::Writes;

const INSTANCE_BUDGET: u16 = 256;

type InstanceKey = (
    TemplateId,
    Option<Receiver<ArgumentKey>>,
    CaptureOwner,
    ArgumentKey,
    ArgumentKey,
    Ty,
    Invocation,
);

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ResultContract<'h> {
    byte_offset: u32,
    inst: InstanceId,
    expected: Ty,
    param_name: &'h str,
}

/// What a reader observes of a property, from least to most.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum MemberRead {
    /// Assignment and deletion can encounter a frozen built-in member.
    Integrity,
    /// A key test observes presence without reading the value.
    Presence,
    /// The value of a member under a key the reader does not name.
    Wildcard,
    /// The value of a member under a key the reader names, so calls through the reader reach it.
    Exact,
}

#[derive(Clone, Copy, Default)]
pub(in crate::engine) struct TemplateUse {
    /// Head of the list of boxed closure identities.
    pub(in crate::engine) arm: Option<BoxedId>,
    reader: Option<(InstanceId, MemberRead)>,
}

impl TemplateUse {
    fn observe(&mut self, reader: InstanceId, observed: MemberRead) -> bool {
        if self.reader.is_none_or(|(_, prior)| observed > prior) {
            self.reader = Some((reader, observed));
            true
        } else {
            false
        }
    }

    pub(in crate::engine) fn installed(self) -> bool {
        self.arm.is_some()
            || self
                .reader
                .is_some_and(|(_, read)| read <= MemberRead::Presence)
    }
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

#[derive(Clone, Copy)]
enum Export<'a> {
    Source(&'a str),
    Wit,
}

#[derive(Clone, Copy)]
struct InstanceReq<'a> {
    witness: Option<Export<'a>>,
    template: TemplateId,
    receiver: Option<Receiver>,
    capture_owner: CaptureOwner,
    args: &'a [Ty],
    explicit_type_args: &'a [Ty],
    call_byte_offset: u32,
    caller: Option<InstanceId>,
    invocation: Invocation,
    /// Exact count before padding omitted parameters, absent for variable argument lists.
    given: Option<usize>,
}

impl<'a> InstanceReq<'a> {
    fn new(template: TemplateId, args: &'a [Ty], caller: Option<InstanceId>) -> Self {
        Self {
            given: Some(args.len()),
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
    fn given(mut self, count: Option<usize>) -> Self {
        self.given = count;
        self
    }
    fn at(mut self, offset: u32) -> Self {
        self.call_byte_offset = offset;
        self
    }
}

struct EvalState {
    inst: InstanceId,
    receiver: Option<Receiver>,
    returned: Ty,
    has_return_value: bool,
    contract_result: Option<Ty>,
    local_changed: bool,
    deferred: bool,
    current_span: Option<swc_common::Span>,
}

impl EvalState {
    fn new(inst: InstanceId, receiver: Option<Receiver>) -> Self {
        Self {
            inst,
            receiver,
            returned: Ty::BOTTOM,
            has_return_value: false,
            contract_result: None,
            local_changed: false,
            deferred: false,
            current_span: None,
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
    index: &ModuleIndex<'h>,
    decls: &Declarations,
    types: &mut TypeTable,
) -> Result<(Solved, hir_compat::Witnesses<'r, ExportRoot>)> {
    let mut solver = Solver::new(ctx, hir, index, decls, types);
    let (init_inst, exports) = solver.infer(witnesses, resources)?;
    Ok((solver.finish(init_inst), exports))
}

mod scheduling;
use events::Reader;

use scheduling::Worklist;

struct Solver<'h, 'a> {
    exception_displays: ExceptionDisplays,
    payload_uses: HashMap<Ty, PayloadUse>,
    resources: hir_compat::ResourceClasses<ClassInstId>,
    ctx: &'a Context,
    hir: &'h SourceModule<'h>,
    index: &'a ModuleIndex<'h>,

    decls: &'a Declarations<'a>,
    types: &'a mut TypeTable,
    iterator_key: Property,
    facts: Facts,
    worklist: Worklist,
    instances: IdxVec<InstanceId, Instance>,
    instance_index: HashMap<InstanceKey, InstanceId>,
    shared_records:
        IdxVec<crate::engine::types::PropertiesId, Option<crate::engine::types::PropertiesId>>,
    template_counts: IdxVec<TemplateId, u16>,
    dispatch_arms: DispatchArms,
    boxed: IdxVec<BoxedId, DispatchArm>,
    template_uses: IdxVec<TemplateId, TemplateUse>,
    activation_state: activation::ActivationState,
    observed_epoch: u32,
    pending_builtins: Vec<TemplateId>,
    pending_class_methods: Vec<(TemplateId, ClassId, ClassHome)>,
    string_iterator_home: Option<MemberRead>,
    dynamic_types: BitSet,
    dynamic_pending: Vec<Ty>,
    dynamic_visited: Vec<LocId>,
    helpers: Helpers,
    collapsed_locals: IdxVec<LocalIdx, Option<LocId>>,
    observations: origins::Observations,
    guards: Guards<'h>,
    writes: Writes,
    inst_sites: IdxVec<InstanceId, InstanceSites>,
    inst_superseded: BitSet,
    collapsed_closures: BitSet,

    class_insts: IdxVec<ClassInstId, ClassInst>,
    class_index: HashMap<(ClassId, ArgumentKey), ClassInstId>,
    type_bindings: IdxVec<InstanceId, Box<[TypeScope]>>,
    result_contracts: std::collections::BTreeSet<ResultContract<'h>>,
    /// Promise fulfillment cells shared through aliases have corresponding rejection storage.
    promise_rejections: HashMap<LocId, LocId>,
    /// Types of fresh callback results before writable fields widen their literals.
    callback_results: HashMap<InstanceId, Ty>,
    function_ids: super::function_ids::FunctionIds,
    generated_calls: GeneratedCalls,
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
        decls: &'a Declarations<'a>,
        types: &'a mut TypeTable,
    ) -> Self {
        let mut facts = Facts::new();
        if index.locations.is_empty() {
            facts.alloc(Ty::VOID);
        } else {
            facts.alloc_locations(std::iter::repeat_n(Ty::BOTTOM, index.locations.len()));
        }
        if hir.sparse_arrays {
            facts.add_source(DynamicSource::SparseArrays);
        }
        for class in index.classes.values().filter(|c| {
            c.hierarchy
                || c.declaration
                    .fields
                    .iter()
                    .any(|field| field.key_expr.is_some())
        }) {
            if let Some(template) = class.identity_template() {
                facts.dynamic.insert(template.index());
            }
            // The class reaches the homes of the built-in class it names. A parent that an
            // expression gives is a value the solver evaluates, which reaches its homes there.
            if let Some(name) = class.declaration.extends_name.as_deref() {
                facts.flags.homes.insert(Homes::binding(name));
            }
        }
        Self {
            resources: Default::default(),
            ctx,
            hir,
            index,
            decls,
            iterator_key: Property::symbol(types, &Expr::WellKnownSymbol("iterator")),
            types,
            facts,
            worklist: Worklist::default(),
            exception_displays: Default::default(),
            payload_uses: Default::default(),
            instances: IdxVec::default(),
            instance_index: HashMap::with_capacity_and_hasher(64, Default::default()),
            shared_records: IdxVec::default(),
            template_counts: index.views.filled(0),
            dispatch_arms: DispatchArms::default(),
            boxed: Default::default(),
            template_uses: index.views.filled(TemplateUse::default()),
            activation_state: Default::default(),
            observed_epoch: 0,
            pending_builtins: Vec::new(),
            pending_class_methods: Vec::new(),
            string_iterator_home: None,
            dynamic_types: BitSet::default(),
            dynamic_pending: Vec::new(),
            dynamic_visited: Vec::new(),
            helpers: Helpers::default(),
            collapsed_locals: index.locals.rows.filled(None),
            guards: Default::default(),
            writes: Writes::default(),
            observations: Default::default(),
            inst_sites: IdxVec::default(),
            inst_superseded: BitSet::default(),
            collapsed_closures: BitSet::default(),

            class_insts: IdxVec::default(),
            class_index: HashMap::with_capacity_and_hasher(16, Default::default()),
            type_bindings: IdxVec::default(),
            result_contracts: Default::default(),
            promise_rejections: Default::default(),
            callback_results: HashMap::default(),
            function_ids: super::function_ids::FunctionIds::after(index.max_func_id),
            generated_calls: GeneratedCalls::default(),
            places_dynamic: false,
            raised: Value::pending(Ty::BOTTOM),
        }
    }

    fn infer<'r: 'h>(
        &mut self,
        witnesses: Vec<hir_compat::SourceWitness<'r>>,
        resources: hir_compat::ResourceClasses<ClassId>,
    ) -> Result<(InstanceId, hir_compat::Witnesses<'r, ExportRoot>)> {
        let (init_inst, exports) = self.seed_roots(witnesses, resources)?;
        self.run_worklist()?;
        let live = self.analysis_instances();
        if !self.instances.iter_enumerated().any(|(id, inst)| {
            live.contains(id.index())
                && matches!(
                    self.index.view(inst.template).kind,
                    TemplateKind::Function | TemplateKind::Closure(_)
                )
        }) {
            // Seed declared guest functions when the entry points reach none.
            for (tid, view) in self.index.views.iter_enumerated() {
                if view.kind == TemplateKind::Function
                    && !self.index.in_runtime(tid)
                    && !view.is_generator
                    && view.type_params.is_empty()
                    && view.params.iter().all(|p| !matches!(p.ty, HirType::Any))
                    && view.result != Ty::OPEN
                {
                    let args = self.declared_arguments(tid)?;
                    let receiver = view.takes_receiver();
                    let request = InstanceReq::new(tid, &args, None)
                        .receiver(receiver.then_some(Receiver::Object(Ty::DYNAMIC)));
                    self.request_instance(request)?;
                }
            }
            self.run_worklist()?;
        }
        while self.settle_empty_storage() || self.share_records(init_inst) {
            self.run_worklist()?;
        }
        self.verify_fixed_point()?;
        self.verify_contracts()?;
        Ok((init_inst, self.boundary_adapters(exports)))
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
            Some(SiteResolution::Cell(loc) | SiteResolution::Promise { value_loc: loc, .. }) => loc,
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
        if kind.is_array() && self.array_reconfigured(inst, expr) {
            return Ok(self.array_object(inst, expr));
        }
        let (site, loc, cell) = self.storage_site(inst, expr, kind)?;
        site.resolution = Some(if kind.is_array() {
            SiteResolution::TypedArray(cell)
        } else {
            SiteResolution::Cell(loc)
        });
        Ok(cell)
    }

    fn write_loc(&mut self, loc: LocId, value: Ty) {
        let value = self.join_arms(self.facts[loc], value);
        self.facts.write(self.types, loc, value);
        self.box_members(loc);
    }

    fn box_outgrown(&mut self) {
        while let Some(ty) = self.facts.values.outgrown.pop() {
            self.make_dynamic(ty);
        }
    }

    /// Makes a location dynamic if its members have no common native representation.
    fn box_members(&mut self, loc: LocId) {
        let stored = self.facts[loc];
        if matches!(self.types.kind(stored), TyKind::Union(_)) && self.boxed_members(stored) {
            self.facts.write(self.types, loc, Ty::DYNAMIC);
        }
    }

    /// Open parameters and fields share one layout across writes. Incompatible references
    /// must keep their identity when read through the shared slot.
    pub(super) fn write_joined(&mut self, reader: InstanceId, loc: LocId, value: Ty) {
        self.write_loc(loc, value);
        let (root, joined) = self.facts.resolve(loc);
        let shared = self.shared_slot(reader, joined);
        if shared != joined {
            self.facts.set(root, shared);
        }
    }

    pub(super) fn shared_slot(&mut self, reader: InstanceId, joined: Ty) -> Ty {
        let joined = self.join_arms(joined, joined);
        let joined = self.facts.join_layouts(self.types, joined);
        if matches!(self.types.kind(joined), TyKind::Union(_))
            && self.escaping_type(reader, joined) == Ty::DYNAMIC
        {
            Ty::DYNAMIC
        } else {
            joined
        }
    }

    fn is_non_site_root(&self, inst_id: InstanceId) -> bool {
        let inst = &self.instances[inst_id];
        if !self.index.view(inst.template).kind.constructs_instance() {
            return inst.caller.is_none();
        }
        let class = inst.receiver.and_then(Receiver::class);
        !class.is_some_and(|id| self.replaced_class(&self.class_insts[id]))
    }

    fn boxed_builtin_targets(&self) -> impl Iterator<Item = InstanceId> + '_ {
        self.boxed.iter().filter_map(|arm| {
            matches!(
                self.index.view(arm.identity.template).kind,
                TemplateKind::Builtin(..)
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
            FunctionTarget::Boxed => {
                helper(HelperId::Boxed);
                self.boxed_builtin_targets().for_each(&mut instance);
            }
            FunctionTarget::Dispatcher(id) => {
                helper(HelperId::Dispatcher(id));
                for arm in &self.dispatch_arms[self.helpers.dispatchers[id].arms] {
                    instance(arm.target);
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
            SiteResolution::ClassValue(class, _) | SiteResolution::ClassNew(class) => {
                self.class_insts[class]
                    .constructor_calls()
                    .for_each(function);
                if let SiteResolution::ClassValue(_, Some(arm)) = resolution {
                    instance(self.boxed[arm].target);
                }
            }
            SiteResolution::Promise { executor, .. } => {
                callback(executor.call);
                for handle in executor.handles.into_iter().flatten() {
                    if let FunctionValue::Boxed(arm) = handle {
                        instance(self.boxed[arm].target)
                    }
                }
            }
            SiteResolution::TimerStart { helper: id } => {
                callback(self.helpers.timers[id].cb_call);
                helper(HelperId::Timer(id));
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
            if live.insert(idx) {
                queue.push(id);
            }
        }
        let mut builtin_by_reader = self.instances.filled(Vec::new());
        for (template, _) in self.index.builtins() {
            let usage = self.template_uses[template];
            if let Some((reader, MemberRead::Exact)) = usage.reader
                && let Some(arm) = usage.arm
            {
                builtin_by_reader[reader].push(self.boxed[arm].target);
            }
        }
        // A live constructor links its parent constructor as its prototype.
        for arm in self.boxed.iter() {
            if let TemplateKind::Builtin(builtin) = self.index.view(arm.identity.template).kind
                && let Some(name) = builtin.parent()
                && let Some(parent) = self.index.global_builtin(name)
                && let Some(parent) = self.template_uses[parent].arm
            {
                builtin_by_reader[arm.target].push(self.boxed[parent].target);
            }
        }
        for (caller, calls) in self.generated_calls.by_body.iter_enumerated() {
            builtin_by_reader[caller].extend(calls.values().copied());
        }
        for (&(_, caller), targets) in &self.generated_calls.iterations {
            builtin_by_reader.as_mut_slice()[caller as usize].extend([
                targets.open,
                targets.step,
                targets.value,
                targets.close,
            ]);
        }
        let mut head = 0usize;
        while let Some(&caller) = queue.get(head) {
            head += 1;
            for &target in &builtin_by_reader[caller] {
                if live.insert(target.index()) {
                    queue.push(target);
                }
            }
            for (_, entry) in self.inst_sites[caller].iter() {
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

    fn refresh_reachability(&mut self) {
        let live = self.analysis_instances();
        let mut retired = false;
        self.template_counts.as_mut_slice().fill(0);
        for id in self.instances.ids() {
            let idx = id.index();
            if live.contains(idx) {
                bump_count(&mut self.template_counts, self.instances[id].template);
                if self.inst_superseded.remove(idx) {
                    self.enqueue(id);
                }
            } else if self.inst_superseded.insert(idx) {
                self.facts.origins.retire_instance(id);
                retired = true;
            }
        }
        if retired {
            let origins = &self.facts.origins;
            self.facts
                .subscriptions
                .retain(|reader| live.contains(reader.site(origins).0.index()));
        }
        self.facts.include_callbacks(&mut self.worklist);
    }

    fn enqueue(&mut self, inst: InstanceId) {
        if !self.inst_superseded.contains(inst.index()) {
            self.worklist.insert(Reader::Body(inst));
        }
    }

    fn run_worklist(&mut self) -> Result<()> {
        let mut wave = std::collections::VecDeque::new();
        let mut waves = 0usize;
        let mut reached = 0;
        loop {
            self.box_outgrown();
            // Solve newly requested instances before replaying their readers.
            if self.worklist.is_empty()
                && (reached != self.instances.len() || self.facts.pending.is_empty())
            {
                self.refresh_reachability();
                reached = self.instances.len();
            }
            if !self.worklist.is_empty() {
                self.worklist.drain(&mut wave);
            } else if !self.facts.pending.is_empty() {
                self.facts.pending.drain(&mut wave);
            } else {
                return Ok(());
            }
            let wave_limit = 1024usize.max(self.instances.len().saturating_mul(8));
            if waves >= wave_limit {
                return Err(Diagnostic::internal(
                    "type inference solver did not reach a fixed point within the wave limit",
                ));
            }
            waves += 1;
            for &reader in &wave {
                self.evaluate_reader(reader)?;
            }
            self.activate_builtins()?;
        }
    }

    /// At the fixed point, an empty array has element type `never`, and an uninitialized
    /// declared field that no assignment reached, or a constructor parameter that no
    /// construction reached, holds `undefined`.
    fn settle_empty_storage(&mut self) -> bool {
        let empty: Vec<LocId> = (self.types.ids())
            .filter_map(|ty| match self.types.kind(ty) {
                TyKind::Cell { loc, .. } => Some(loc),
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
            for (&(field, _), loc) in fields.iter().zip(instance.field_locs.locations()) {
                if field.init.is_none() && !matches!(field.ty, HirType::Any | HirType::Unknown) {
                    changed |= self.facts.settle(loc, Ty::VOID);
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
                changed |= self.facts.settle(loc, Ty::VOID);
            }
        }
        // A lexical initializer may be unreachable. At convergence its
        // cell can remain uninitialized, with no possible payload.
        for (owner, inst) in self.instances.iter_enumerated() {
            if self.inst_superseded.contains(owner.index()) {
                continue;
            }
            for &(local, _) in self.index.bindings(inst.template) {
                if self.index.locals.rows[local].sharing.guard().is_none() {
                    continue;
                }
                let location = self.local_location(owner, local);
                for loc in location.into_iter().chain(self.collapsed_locals[local]) {
                    changed |= self.facts.settle(loc, Ty::NEVER);
                }
            }
        }
        if !changed {
            changed = self.settle_references();
        }
        changed || !self.worklist.is_empty() || !self.facts.pending.is_empty()
    }

    fn verify_fixed_point(&mut self) -> Result<()> {
        if !cfg!(any(test, debug_assertions)) {
            return Ok(());
        }
        let live = self.analysis_instances();
        let prev_inst_count = self.instances.len();
        let prev_loc_count = self.facts.len();
        let origin_sizes = self.facts.origins.sizes();
        self.facts.subscriptions.changed = false;
        let observed = self.facts.subscriptions.count();
        let mut readers = Worklist::default();
        for id in self.instances.ids().filter(|id| live.contains(id.index())) {
            readers.insert(Reader::Body(id));
        }
        self.facts.include_callbacks(&mut readers);
        let mut wave = std::collections::VecDeque::new();
        readers.drain(&mut wave);
        for reader in wave {
            self.evaluate_reader(reader)?;
        }
        if self.facts.subscriptions.count() != observed {
            return Err(Diagnostic::internal(
                "fixed-point check discovered a dependency",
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
        if self.facts.subscriptions.changed || !self.facts.pending.is_empty() {
            return Err(Diagnostic::internal(
                "fixed-point check changed a solver fact",
            ));
        }
        Ok(())
    }

    fn resolve_call<R>(
        &mut self,
        call: CallTarget,
        mut result: R,
        mut apply: impl FnMut(&mut Self, InstanceId) -> R,
        mut join: impl FnMut(&mut Self, R, R) -> R,
        boxed: impl FnOnce(&mut Self) -> R,
    ) -> Option<R> {
        if let CallTarget::Builtin { direct, .. } = call {
            let original = apply(self, direct);
            let replacement = boxed(self);
            return Some(join(self, original, replacement));
        }
        match call.callee()? {
            FunctionTarget::Direct(id) | FunctionTarget::Closure(id) => Some(apply(self, id)),
            FunctionTarget::Boxed => Some(boxed(self)),
            FunctionTarget::Dispatcher(id) => {
                let arms = self.helpers.dispatchers[id].arms;
                for i in 0..self.dispatch_arms[arms].len() {
                    let arm = apply(self, self.dispatch_arms[arms][i].target);
                    result = join(self, result, arm);
                }
                Some(result)
            }
        }
    }

    fn verify_contracts(&mut self) -> Result<()> {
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
                self.facts
                    .written_elements(self.types, self.facts.values[inst.return_loc].origin)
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
