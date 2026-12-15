//! Bind solved instances to borrowed source declarations and native MIR operation plans.
use crate::source::{Bodies, InstanceBodies, InstanceClass, InstanceFunction};
mod async_helpers;
mod expressions;
mod funcs;
mod stmts;
use super::boundary::{ModuleIndex, TemplateKind};
use super::solve::Invocation;
use super::solve::{ClassInst, Receiver, SiteEntry, Solved};
use super::types::{
    Capture, CaptureOwner, CellKind, ClassId, Idx, IdxVec, InstanceId, LocId, LocalFlags, Ty,
    TyKind, TypeTable,
};
use perry_hir::types::{FuncId, LocalId, Type as HirType};
use perry_wit_diagnostics::{Diagnostic, Result, codes, diag};
use pliron::context::Context;

use crate::hir_compat::Witnesses;

pub(super) fn build<'h, 'r>(
    bodies: &'h Bodies,
    locations: &mut crate::hir_compat::Locations<'_>,
    index: &mut ModuleIndex<'h>,
    types: &TypeTable,
    (solved, exports): (&Solved, Witnesses<'r, super::solve::ExportRoot>),
    layouts: (&Context, &mut perry_mir::RecordLayouts),
) -> Result<(
    InstanceBodies<'h>,
    super::InstancePlans<'h>,
    Witnesses<'r, FuncId>,
)> {
    let mut cells = super::BitSet::default();
    for (id, instance) in solved.instances.iter_enumerated() {
        if !solved.live_instances.contains(id.index()) {
            continue;
        }
        let template = instance.template;
        index.share_module_bindings(template);
        if !solved.escaping_env_templates.contains(template.index()) {
            continue;
        }
        for &local in index.template_captures(template) {
            let binding = index.locals.rows[local];
            if binding.capture == Capture::BeforeDeclaration || binding.reassigned() {
                cells.insert(local.index());
            }
        }
    }
    for id in index.locals.checked.iter() {
        let Some(local) = index.local_idx(id as LocalId) else {
            continue;
        };
        let row = &mut index.locals.rows[local];
        match row.storage {
            super::types::LocalStorage::Module(_) => row.flags.insert(LocalFlags::GLOBAL_SLOT),
            super::types::LocalStorage::Activation(_) => {
                cells.insert(local.index());
            }
        }
    }
    let mut planner = InstancePlanner {
        cells,
        bodies,
        locations,
        index,
        types,
        solved,
        last_func_id: solved.last_func_id,
        layouts,

        native: Default::default(),
        plans: super::InstancePlans {
            targets: super::CallTargets {
                instances: solved.instances.filled(None),
                helpers: Default::default(),
            },
            ..Default::default()
        },
    };
    let (bodies, exports) = planner.build_all(exports)?;
    planner.finalize_bodies()?;
    let mut plans = planner.plans;
    plans.decisions.expressions = std::mem::take(&mut index.expressions);
    plans.locals = std::mem::take(&mut index.locals);
    Ok((bodies, plans, exports))
}

struct InstancePlanner<'h, 'a, 's> {
    cells: super::BitSet,
    bodies: &'h Bodies,
    locations: &'a mut crate::hir_compat::Locations<'s>,
    index: &'a ModuleIndex<'h>,
    types: &'a TypeTable,
    solved: &'a Solved,
    last_func_id: FuncId,
    layouts: (&'a Context, &'a mut perry_mir::RecordLayouts),

    native: Vec<(FuncId, super::NativeFunction)>,
    plans: super::InstancePlans<'h>,
}

impl<'h> InstancePlanner<'h, '_, '_> {
    fn is_resolved(&self, ty: Ty) -> bool {
        !self
            .types
            .is_open_with(ty, |loc| (loc, self.solved.locations[loc]))
    }

    fn annotate_local(&self, err: Diagnostic, id: LocalId) -> Diagnostic {
        match self.index.locals.row(id).and_then(|r| r.span) {
            Some(span) => self.locations.annotate(err, span),
            None => err,
        }
    }

    fn attach_inst_chain(&self, err: Diagnostic, inst_id: InstanceId) -> Diagnostic {
        super::solve::attach_inst_chain(
            &self.solved.instances,
            self.index,
            self.locations,
            err,
            inst_id,
        )
    }

    fn build_all<'r>(
        &mut self,
        roots: Witnesses<'r, super::solve::ExportRoot>,
    ) -> Result<(InstanceBodies<'h>, Witnesses<'r, FuncId>)> {
        let mut new_functions = indexmap::IndexMap::new();
        for (inst_id, inst) in self.solved.instances.iter_enumerated() {
            if !self.solved.live_instances.contains(inst_id.index()) {
                continue;
            }
            let view = self.index.view(inst.template);
            match view.kind {
                TemplateKind::Settler { site, .. } => {
                    let body = self.solved.inst_sites[inst_id]
                        .get(site)
                        .and_then(SiteEntry::settler)
                        .ok_or_else(|| Diagnostic::internal("missing settlement plan"))?;
                    self.promise_handle_function(inst, body)?;
                    self.plans.targets.instances[inst_id] = Some(inst.emitted_func_id);
                }
                TemplateKind::Function
                | TemplateKind::Closure(_)
                | TemplateKind::ClassMember(..) => {
                    let function = self.plan_function(inst_id, None)?;
                    new_functions.insert(function.id, function);
                }
                _ => {}
            }
        }
        if let Some(f) = self.bodies.functions.iter().find(|f| f.is_generator) {
            let name = self.locations.display_function_name(&f.name);
            return Err(self.locations.annotate_caller(
                Diagnostic::unsupported(format!("generator function {name} is not supported yet"))
                    .with_fallback_span(self.locations.function_span(&f.name)),
                &f.name,
            ));
        }
        let mut new_classes = IdxVec::default();
        let mut emitted_classes = std::collections::HashSet::new();
        for cinst in self.solved.class_insts.iter() {
            emitted_classes.insert(cinst.class);
            new_classes.push(self.plan_class(cinst.class, Some(cinst))?);
        }
        for (&id, class) in &self.index.classes {
            let decl = class.declaration;
            if !emitted_classes.contains(&id)
                && (!decl.static_fields.is_empty() || decl.extends_name.is_some())
            {
                new_classes.push(self.plan_class(id, None)?);
            }
        }
        for &id in &self.solved.live_helpers {
            self.prepare_helper(id)?;
        }
        let mut exports = Vec::with_capacity(roots.len());
        for (i, witness) in roots.into_iter().enumerate() {
            use crate::engine::{NativeBody, NativeFunction, NativeParam, solve::ExportRoot};
            exports.push(witness.try_map(|decl, root| match root {
                ExportRoot::Function(id) => self.plans.targets.instance(id),
                ExportRoot::Adapter {
                    target,
                    params,
                    result,
                } => {
                    use crate::hir_compat::{ExportDeclaration, Target};
                    let id = super::fresh_func_id(&mut self.last_func_id)?;
                    let name = crate::hir_compat::adapter_name(i);
                    if let Target::Function(id) = target {
                        let template = self
                            .index
                            .view(self.solved.instances[id].template)
                            .raw_name();
                        self.locations
                            .record_instantiation(name.clone(), template, 0, None);
                    }
                    // An adapter of an async function awaits its promise before converting.
                    let is_async = target.result_function().is_some_and(|id| {
                        self.index.view(self.solved.instances[id].template).is_async
                    });
                    let wit_result = match decl {
                        ExportDeclaration::Function(entry, _) => entry
                            .function
                            .result
                            .and_then(|ty| perry_contract::result_type(entry.resolve, ty))
                            .is_some(),
                        _ => false,
                    };
                    self.native.push((
                        id,
                        NativeFunction {
                            name,
                            params: self
                                .types
                                .ty_slice(params)
                                .iter()
                                .copied()
                                .map(NativeParam::Value)
                                .collect(),
                            result,
                            is_async,
                            body: NativeBody::Export { target, wit_result },
                        },
                    ));
                    Ok(id)
                }
            })?);
        }
        Ok((
            InstanceBodies {
                native: std::mem::take(&mut self.native),
                init: &self.bodies.init,
                functions: new_functions,
                classes: new_classes,
            },
            exports,
        ))
    }

    fn plan_class(
        &mut self,
        cid: ClassId,
        instantiated: Option<&ClassInst>,
    ) -> Result<InstanceClass<'h>> {
        let class = self.index.class(cid);
        let orig = class.declaration;
        let own_init = instantiated.and_then(|i| i.initializer);
        let mut cls = InstanceClass {
            ty: instantiated.map_or(class.ty, |instance| instance.ty),
            declaration: orig,
            name: instantiated.map_or(&orig.name, |i| &i.emitted_name).clone(),
            fields: Vec::new(),
            mode: instantiated.map_or_else(Default::default, |i| i.mode),
            per_evaluation: class.per_evaluation,
            members: Vec::new(),
            initializer: own_init.map(|i| self.solved.instances[i].emitted_func_id),
            parent: instantiated.and_then(|i| i.parent),
            constructor: None,
            direct_constructor: false,
        };
        let Some(cinst) = instantiated else {
            cls.fields
                .extend(class.fields.iter().map(|(field, _)| (*field, None)));
            return Ok(cls);
        };
        if cls.mode.reflective() {
            for &(member, template) in &class.members {
                let usage = self.solved.template_uses[template];
                if usage.installed() {
                    cls.members.push((member, usage.arm));
                }
            }
        }
        cls.constructor = cinst
            .ctor_inst
            .or(own_init)
            .map(|id| {
                self.plan_function(
                    id,
                    Some(if cls.mode.reflective() {
                        Ty::DYNAMIC
                    } else {
                        cls.ty
                    }),
                )
            })
            .transpose()?;
        if cls.mode.reflective() {
            return Ok(cls);
        }
        cls.direct_constructor = class.direct_constructor;
        for (&(field, annotation), loc) in class.fields.iter().zip(cinst.field_locs.locations()) {
            let resolved = self.solved.locations[loc];
            let storage = if self.is_zero_sized_func(resolved) {
                cls.direct_constructor = false;
                continue;
            } else if self.is_resolved(resolved) {
                (resolved != annotation).then_some(resolved)
            } else if matches!(
                self.types.kind(resolved),
                TyKind::Cell {
                    kind: CellKind::Array,
                    ..
                }
            ) {
                return Err(diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "an empty array literal needs a declared element type"
                )
                .with_help(format!(
                    "Add a concrete element type annotation to field '{}'.",
                    field.name
                )));
            } else if resolved == Ty::BOTTOM && matches!(field.ty, HirType::Any | HirType::Unknown)
            {
                return Err(diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "the value type cannot be inferred in field '{}.{}'",
                    orig.name, field.name
                )
                .with_help(
                    "Add a concrete type annotation to this binding, parameter, or function return.",
                ));
            } else {
                None
            };
            cls.fields.push((field, storage));
        }
        Ok(cls)
    }

    fn plan_function(
        &mut self,
        inst_id: InstanceId,
        constructed: Option<Ty>,
    ) -> Result<InstanceFunction<'h>> {
        let inst = &self.solved.instances[inst_id];
        let view = self.index.view(inst.template);
        let is_env_fn = self.is_env_template(inst.template);
        let self_ident = inst.identity();
        let environment = is_env_fn.then_some(self_ident);
        if let Some(identity) = environment {
            self.environment(identity)?;
        }
        let receiver = match inst.receiver.filter(|_| !view.captures_this) {
            Some(Receiver::Class(id)) if self.solved.class_insts[id].mode.reflective() => {
                Some(Ty::DYNAMIC)
            }
            Some(Receiver::Class(id)) if constructed.is_none() => {
                Some(self.solved.class_insts[id].ty)
            }
            Some(Receiver::Object(ty)) => Some(ty),
            _ => None,
        };

        let ret_ty = self.solved.locations[inst.return_loc];
        let void_return = self.is_zero_sized_func(ret_ty);
        let result = if let Some(class) = constructed {
            super::InstanceResult::Value(class)
        } else if void_return {
            super::InstanceResult::ErasedFunction
        } else if self.is_resolved(ret_ty) {
            super::InstanceResult::Value(ret_ty)
        } else if self
            .solved
            .self_nested_locs
            .contains(inst.return_loc.index())
        {
            let err = diag!(
                codes::MISSING_TYPE_ANNOTATION,
                "cannot infer return type of '{}': inferred type nests itself",
                view.display_name(self.locations)
            )
            .with_help("Add a concrete return type annotation to this function.");
            let err = match self.locations.declaration_span(&view.raw_name()) {
                Some(span) => err.with_span(span),
                None => err,
            };
            return Err(self.attach_inst_chain(err, inst_id));
        } else if let Some(partial) = inst.partial_record_result {
            super::InstanceResult::Value(partial)
        } else {
            super::InstanceResult::Source
        };
        if !inst.is_witness
            && let Some(caller) = inst.caller
        {
            let caller = &self.solved.instances[caller];
            self.locations.record_instantiation(
                inst.emitted_name.clone(),
                view.raw_name(),
                inst.call_byte_offset,
                (caller.template != super::types::TemplateId::INIT)
                    .then(|| caller.emitted_name.clone()),
            );
        }

        let needs_frame = |template| {
            !self.is_env_template(template) && !self.index.template_captures(template).is_empty()
        };
        let captures_frame = inst.capture_owner.is_some()
            || needs_frame(inst.template)
            || self.types.tuple_slice(inst.args).iter().any(
                |&arg| matches!(self.types.kind(arg), TyKind::Func(id) if needs_frame(id.template)),
            );
        let inline = constructed.is_none() && !is_env_fn && captures_frame;
        self.plans.targets.instances[inst_id] = Some(inst.emitted_func_id);
        Ok(InstanceFunction {
            template: inst.template,
            inline,
            environment,
            receiver,
            result,
            id: inst.emitted_func_id,
            name: if inst.emitted_name == view.name {
                view.name.clone()
            } else {
                inst.emitted_name.clone().into()
            },
            is_exported: inst.is_witness,
            builtin_arm: (inst.invocation == Invocation::Builtin).then_some(inst_id),
        })
    }
}
