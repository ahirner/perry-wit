//! Select guest roots and adapt their solved results to the selected world.
use super::*;
use crate::engine::types::{ChildPairs, ExportParams, TypeListId, WitView};
use crate::wit::{ResourceId, WitValue};
use hir_compat::{ExportDeclaration, Target, Witness, Witnesses};

#[derive(Clone, Copy)]
struct Position {
    ty: Ty,
    resource: Option<ResourceId>,
}

type Parameters = Pool<ExportParams, Position>;

pub(super) enum Seed {
    Ready(ExportRoot),
    Check {
        id: InstanceId,
        params: TypeListId,
        result: Ty,
    },
    Infer {
        target: Target<InstanceId>,
        params: TypeListId,
        result: LocId,
    },
}

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn seed_roots<'r: 'h>(
        &mut self,
        witnesses: Vec<hir_compat::SourceWitness<'r>>,
        mut pending: hir_compat::ResourceClasses<ClassId>,
    ) -> Result<(InstanceId, Witnesses<'r, Seed>)> {
        let init_inst = self.request_instance(InstanceReq::new(TemplateId::INIT, &[], None))?;
        self.facts.origins.module = Some(init_inst);
        let mut constructors = HashMap::default();
        let mut bindings = Vec::with_capacity(witnesses.len());
        let mut inputs = Parameters::default();
        for witness in witnesses {
            bindings.push(witness.try_map(|decl, target| {
                let target = target.try_map(|id| {
                    self.index
                        .template_of_func(id)
                        .ok_or_else(|| Diagnostic::internal("missing export template"))
                })?;
                let (params, result) = match decl {
                    ExportDeclaration::Function(entry, _) => {
                        let resolve = entry.resolve;
                        let mut project = |ty| {
                            let value = WitValue { resolve, ty }.canonical();
                            Position {
                                ty: self.types.wit_type(self.ctx, value, WitView::Reference),
                                resource: value.resource(),
                            }
                        };
                        let params =
                            inputs.extend(entry.function.params.iter().map(|p| project(p.ty)));
                        (params, entry.function.result.map(project))
                    }
                    ExportDeclaration::Destructor(_) => (
                        inputs.extend([Position {
                            ty: Ty::NUMBER,
                            resource: None,
                        }]),
                        None,
                    ),
                    ExportDeclaration::Source(_) => (inputs.extend([]), None),
                };
                match target {
                    Target::Constructor(owner) => {
                        constructors.entry(owner).or_insert(params);
                    }
                    Target::Function(id) if self.index.returns_empty_list.contains(id.index()) => {
                        let ty = result.map(|r| r.ty);
                        let previous = self.list_exports.entry(id).or_insert(ty);
                        if *previous != ty {
                            *previous = None;
                        }
                    }
                    _ => {}
                }
                Ok((target, params, result))
            })?);
        }
        while let Some((owner, resource)) = pending.pop_first() {
            self.exported_class(
                owner,
                resource,
                &mut pending,
                &constructors,
                &inputs,
                &mut Vec::new(),
            )?;
        }
        let mut exports = Vec::with_capacity(bindings.len());
        for binding in bindings {
            exports.push(binding.try_map(|decl, (target, params, result)| {
                self.seed_export(decl, target, &inputs[params], result)
            })?);
        }
        Ok((init_inst, exports))
    }

    fn seed_export(
        &mut self,
        decl: &ExportDeclaration<'_>,
        target: Target<TemplateId>,
        inputs: &[Position],
        output: Option<Position>,
    ) -> Result<Seed> {
        let result = output.map(|p| p.ty);
        let result_class = output
            .and_then(|p| self.resources.get(&p.resource?))
            .is_some();
        let mut list_result = false;
        let mut adapter = result_class || !matches!(target, Target::Function(_));
        let receiver = match target {
            Target::Method(owner, _) | Target::Destructor(owner, _) => {
                Some(Receiver::Class(*self.resources.get(&owner).ok_or_else(
                    || Diagnostic::internal("missing resource receiver"),
                )?))
            }
            _ => None,
        };
        let mut args = Vec::with_capacity(inputs.len());
        let target = target.try_map(|tid| {
            let view = self.index.view(tid);
            match decl {
                ExportDeclaration::Source(_) => args = self.declared_arguments(tid)?,
                ExportDeclaration::Destructor(_) => (),
                ExportDeclaration::Function(..) => {
                    // A callback can return a list with wider physical storage.
                    // Preserve that list until the boundary converts its elements.
                    list_result = view.explicit_return && self.types.kind(view.result).is_array();
                    for (i, &p) in inputs
                        .iter()
                        .skip(usize::from(receiver.is_some()))
                        .enumerate()
                    {
                        let ty = if let Some(resource) =
                            p.resource.and_then(|id| self.resources.get(&id))
                        {
                            adapter = true;
                            self.types.class_inst(*resource)
                        } else if let Some(local) = view
                            .params
                            .get(i)
                            .and_then(|param| self.index.locals.row(param.id))
                            && local.flags.contains(LocalFlags::PARAM_ANNOTATED)
                        {
                            local.declared
                        } else {
                            p.ty
                        };
                        args.push(self.instantiate_annotated_class(ty, 0, None)?);
                    }
                }
            }
            let mut request = InstanceReq::new(tid, &args, None).receiver(receiver);
            if !adapter && !list_result {
                request.witness = Some(match decl {
                    ExportDeclaration::Source(name) => Export::Source(name),
                    _ => Export::Wit(result),
                });
            }
            self.request_instance(request)
        })?;
        let mut params = || {
            args.clear();
            args.extend(inputs.iter().map(|p| p.ty));
            self.types.type_list(&args)
        };
        if let Target::Function(id) = target
            && !adapter
        {
            return Ok(match result {
                Some(result) if list_result || self.instances[id].declared_result.is_none() => {
                    Seed::Check {
                        id,
                        params: params(),
                        result,
                    }
                }
                _ => Seed::Ready(ExportRoot::Function(id)),
            });
        }
        let params = params();
        if !result_class
            && result.is_some()
            && let Some(id) = target.result_function()
        {
            return Ok(Seed::Infer {
                target,
                params,
                result: self.instances[id].return_loc,
            });
        }
        Ok(Seed::Ready(ExportRoot::Adapter {
            target,
            params,
            result: result.unwrap_or(Ty::VOID),
        }))
    }

    /// Convert dynamic results after the guest call, once per WIT declaration.
    pub(super) fn boundary_adapters<'r>(
        &mut self,
        exports: Witnesses<'r, Seed>,
    ) -> Witnesses<'r, ExportRoot> {
        let mut bound = Vec::with_capacity(exports.len());
        for witness in exports {
            bound.push(match witness {
                Witness::Command(entry) => Witness::Command(entry),
                Witness::Export(decl, seed) => Witness::Export(decl, self.bind_export(seed)),
            });
        }
        // One implementation can back a direct export and an adapted one.
        for witness in &bound {
            if let Witness::Export(_, ExportRoot::Function(id)) = witness {
                self.instances[*id].is_witness = true;
            }
        }
        bound
    }

    fn bind_export(&mut self, seed: Seed) -> ExportRoot {
        match seed {
            Seed::Ready(root) => root,
            Seed::Infer {
                target,
                params,
                result,
            } => ExportRoot::Adapter {
                target,
                params,
                result: self.facts[result],
            },
            Seed::Check { id, params, result } => {
                let inferred = self.facts[self.instances[id].return_loc];
                let inferred = self.awaited_type(id, inferred);
                let normalized = self.resolve_tracked_arrays(inferred, &mut Vec::new());
                let result = self.instances[id]
                    .declared_result
                    .unwrap_or_else(|| self.boundary_type(normalized, result));
                let root = match self.types.kind(normalized) {
                    TyKind::Array(element) => {
                        let returned = self.facts.values[self.instances[id].return_loc].origin;
                        self.facts
                            .list_root(id, params, returned, normalized, element, result)
                    }
                    _ => None,
                }
                .unwrap_or_else(|| {
                    export_root(
                        id,
                        params,
                        result,
                        result == normalized || self.types.is_open(normalized),
                    )
                });
                if matches!(root, ExportRoot::Adapter { .. }) {
                    self.instances[id].is_witness = false;
                }
                root
            }
        }
    }

    fn resolve_tracked_arrays(&mut self, ty: Ty, visiting: &mut Vec<LocId>) -> Ty {
        if let Some(loc) = self.types.array_storage_loc(ty) {
            let (root, elem) = self.facts.resolve(loc);
            if visiting.contains(&root) {
                return Ty::OPEN;
            }
            visiting.push(root);
            let elem = self.resolve_tracked_arrays(elem, visiting);
            visiting.pop();
            return self.types.array(elem);
        }
        self.map_children(ty, |solver, child| {
            solver.resolve_tracked_arrays(child, visiting)
        })
    }

    /// Adapt dynamic parts at the boundary. The guest can keep its own storage,
    /// including an ordinary number array for WIT `list<u8>`.
    fn boundary_type(&mut self, inferred: Ty, declared: Ty) -> Ty {
        if inferred == Ty::NEVER {
            return declared;
        }
        let (present, absence) = self.types.strip_nullish(inferred);
        let dynamic = present == Ty::DYNAMIC;
        let wit = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .structure(declared)
            .unwrap_or(declared);
        if !dynamic
            && absence == Some(Absence::Undefined)
            && present != Ty::NEVER
            && (self.types.kind(wit).scalar().is_some()
                || matches!(
                    self.types.kind(wit),
                    TyKind::Array(_) | TyKind::Object { .. }
                ))
        {
            return self.boundary_type(present, declared);
        }
        match (self.types.kind(inferred), self.types.kind(wit)) {
            // A mutable slot can carry several scalar kinds. Check its active value at the
            // boundary without narrowing internal callers or relaxing explicit annotations.
            (_, TyKind::Number | TyKind::Boolean | TyKind::String)
                if let TyKind::Union(members) = self.types.kind(present)
                    && self.types.ty_slice(members).contains(&wit) =>
            {
                declared
            }
            (TyKind::Array(item), TyKind::Named(name)) if name.get(self.ctx) == "Uint8Array" => {
                let item = self.boundary_type(item, Ty::NUMBER);
                self.types.array(item)
            }
            (_, TyKind::Array(_) | TyKind::Object { index: None, .. } | TyKind::Union(_))
                if dynamic =>
            {
                self.map_children(wit, |solver, part| solver.boundary_type(Ty::DYNAMIC, part))
            }
            _ if dynamic => declared,
            (left @ (TyKind::Array(_) | TyKind::Object { index: None, .. }), right)
                if let Some(pairs) = ChildPairs::new(left, right) =>
            {
                pairs.map_left(self, inferred, None, |solver, value, target, _| {
                    solver.boundary_type(value, target)
                })
            }
            _ => inferred,
        }
    }

    fn exported_class(
        &mut self,
        owner: ResourceId,
        class: ClassId,
        pending: &mut hir_compat::ResourceClasses<ClassId>,
        constructors: &HashMap<ResourceId, ExportParams>,
        inputs: &Parameters,
        active: &mut Vec<(ResourceId, ClassId)>,
    ) -> Result<ClassInstId> {
        if self.index.class(class).hierarchy {
            return Err(Diagnostic::unsupported(
                "WIT resource classes cannot participate in inheritance",
            ));
        }
        active.push((owner, class));
        let mut args = Vec::new();
        if let Some(params) = constructors.get(&owner) {
            for position in &inputs[*params] {
                let ty = match position.resource {
                    Some(id)
                        if let Some(&(_, class)) = active.iter().find(|(key, _)| *key == id) =>
                    {
                        self.index.class(class).ty
                    }
                    Some(id) if let Some(declaration) = pending.remove(&id) => {
                        let instance = self.exported_class(
                            id,
                            declaration,
                            pending,
                            constructors,
                            inputs,
                            active,
                        )?;
                        self.types.class_inst(instance)
                    }
                    Some(id) if let Some(done) = self.resources.get(&id) => {
                        self.types.class_inst(*done)
                    }
                    _ => position.ty,
                };
                args.push(ty);
            }
        }
        active.pop();
        let instance = self.construct_class(class, &args, Vec::new(), 0, None)?;
        self.bind_constructor(instance, &args, classes::Construction::Resource);
        self.resources.insert(owner, instance);
        Ok(instance)
    }
}
