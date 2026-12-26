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
        result: Option<Ty>,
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
                if let Target::Constructor(owner) = target {
                    constructors.entry(owner).or_insert(params);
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
                    for (i, &p) in inputs
                        .iter()
                        .skip(usize::from(receiver.is_some()))
                        .enumerate()
                    {
                        let ty = if let Some(resource) =
                            p.resource.and_then(|id| self.resources.get(&id))
                        {
                            adapter = true;
                            self.class_insts[*resource].ty
                        } else if let Some(local) =
                            (view.params.get(i)).and_then(|param| self.index.local_idx(param.id))
                            && let flags = self.index.locals.rows[local].flags
                            && flags.contains(LocalFlags::PARAM_ANNOTATED)
                        {
                            self.declared_local(None, local)
                        } else {
                            p.ty
                        };
                        args.push(self.realize(Ty::BOTTOM, ty));
                    }
                }
            }
            let mut request = InstanceReq::new(tid, &args, None).receiver(receiver);
            if !adapter {
                request.witness = Some(match decl {
                    ExportDeclaration::Source(name) => Export::Source(name),
                    _ => Export::Wit,
                });
            }
            self.request_instance(request)
        })?;
        let params: Vec<_> = inputs.iter().map(|p| p.ty).collect();
        let params = self.types.type_list(&params);
        if let Target::Function(id) = target
            && !adapter
        {
            return Ok(Seed::Check { id, params, result });
        }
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
                result: self.held(result),
            },
            Seed::Check { id, params, result } => {
                let inferred = self.held(self.instances[id].return_loc);
                let inferred = self.awaited_type(inferred);
                let stored = self.stored_type(inferred, &mut Vec::new());
                let (kept, result) = if let Some(result) = result
                    && !self.types.is_open(stored)
                {
                    if let Some(declared) = self.instances[id].declared_result {
                        let awaited = self.awaited_type(declared);
                        let outbound = self.outbound_type(awaited, &mut Vec::new());
                        (self.keeps_declaration(stored, awaited), outbound)
                    } else {
                        let result = self.boundary_type(stored, result, &mut Vec::new());
                        (result == stored, result)
                    }
                } else {
                    (true, result.unwrap_or(Ty::VOID))
                };
                let inputs = self.instances[id].args;
                let kept = kept
                    && self
                        .types
                        .tuple_slice(inputs)
                        .to_vec()
                        .into_iter()
                        .all(|input| {
                            let declared = self.declared_type(input);
                            let stored = self.stored_type(input, &mut Vec::new());
                            self.keeps_declaration(stored, declared)
                        });
                if kept {
                    return ExportRoot::Function(id);
                }
                self.instances[id].is_witness = false;
                ExportRoot::Adapter {
                    target: Target::Function(id),
                    params,
                    result,
                }
            }
        }
    }

    /// The type of a value with the declared type `ty` for the host. The slots of a declared
    /// record can have widened in the guest.
    fn outbound_type(&mut self, ty: Ty, outer: &mut Vec<Ty>) -> Ty {
        if outer.contains(&ty) {
            return Ty::OPEN;
        }
        let written = self.declared_type(ty);
        if self.types.is_text_or_bytes(written) {
            let absence = self.types.strip_nullish(written).1;
            let bytes = self.types.host_bytes(self.ctx);
            return self.types.with_absences(bytes, absence);
        }
        if !matches!(
            self.types.kind(written),
            TyKind::Layout(Layout::Array(_) | Layout::Object { index: None, .. })
                | TyKind::Union(_)
        ) {
            return ty;
        }
        outer.push(ty);
        let outbound = self.map_children(written, |solver, part| solver.outbound_type(part, outer));
        outer.pop();
        outbound
    }

    fn keeps_declaration(&mut self, stored: Ty, declared: Ty) -> bool {
        let layout = self.stored_type(declared, &mut Vec::new());
        self.types.is_open(layout) || {
            let plain = self.boundary_type(Ty::DYNAMIC, declared, &mut Vec::new());
            let [stored, plain] = [stored, plain].map(|ty| {
                (self.types).rewrite(ty, &mut |types, ty| {
                    let wide = types.widened(ty);
                    (wide != ty).then_some(wide)
                })
            });
            stored == plain
        }
    }

    fn stored_type(&mut self, ty: Ty, outer: &mut Vec<Ty>) -> Ty {
        let ty = self.types.canonical(ty);
        if outer.contains(&ty) {
            return Ty::OPEN;
        }
        let current = match self.types.layout(ty) {
            Some(Layout::Promise(value, _)) => self.types.promise(value),
            Some(layout) => self.types.describe(layout),
            _ => ty,
        };
        outer.push(ty);
        let stored = self.map_children(current, |solver, child| solver.stored_type(child, outer));
        outer.pop();
        stored
    }

    /// Adapt dynamic parts at the boundary. The guest can keep its own storage,
    /// including an ordinary number array for WIT `list<u8>`.
    fn boundary_type(&mut self, inferred: Ty, declared: Ty, outer: &mut Vec<Ty>) -> Ty {
        if inferred == Ty::NEVER {
            return declared;
        }
        if outer.contains(&declared) {
            return Ty::OPEN;
        }
        let (present, absence) = self.types.strip_nullish(inferred);
        let dynamic = present == Ty::DYNAMIC;
        let wit = self.declared_type(declared);
        if self.types.is_text_or_bytes(wit) {
            let absence = self.types.strip_nullish(wit).1;
            let bytes = self.types.host_bytes(self.ctx);
            return self.types.with_absences(bytes, absence);
        }
        if !dynamic
            && absence == Some(Absence::Undefined)
            && present != Ty::NEVER
            && (self.types.kind(wit).scalar().is_some()
                || matches!(
                    self.types.layout(wit),
                    Some(Layout::Array(_) | Layout::Object { .. })
                ))
        {
            return self.boundary_type(present, declared, outer);
        }
        outer.push(declared);
        let adapted = match (self.types.kind(inferred), self.types.kind(wit)) {
            // A mutable slot can carry several scalar kinds. Check its active value at the
            // boundary without narrowing internal callers or relaxing explicit annotations.
            (_, TyKind::Number | TyKind::Boolean | TyKind::String)
                if let TyKind::Union(members) = self.types.kind(present)
                    && self.types.ty_slice(members).contains(&wit) =>
            {
                declared
            }
            (TyKind::Layout(Layout::Array(item)), TyKind::Native(Home::Uint8ArrayPrototype)) => {
                let item = self.boundary_type(item, Ty::NUMBER, outer);
                self.types.array(item)
            }
            (
                _,
                TyKind::Layout(Layout::Array(_) | Layout::Object { index: None, .. })
                | TyKind::Union(_),
            ) if dynamic => self.map_children(wit, |solver, part| {
                solver.boundary_type(Ty::DYNAMIC, part, outer)
            }),
            (_, TyKind::Native(Home::Uint8ArrayPrototype)) if dynamic => {
                self.types.host_bytes(self.ctx)
            }
            _ if dynamic => declared,
            (TyKind::Layout(left), TyKind::Layout(right))
                if matches!(left, Layout::Array(_) | Layout::Object { index: None, .. })
                    && ChildPairs::new(left, right).is_some() =>
            {
                let adapted = self.map_slots(left, Some(right), |solver, value, target| {
                    target.map_or(value, |target| solver.boundary_type(value, target, outer))
                });
                self.types.describe(adapted)
            }
            (TyKind::Union(_), TyKind::Union(_)) => self.map_children(inferred, |solver, arm| {
                let choices = solver.types.alternatives(wit).iter().copied();
                let peer = { choices }.find(|&choice| solver.types.pairs(arm, choice));
                peer.map_or(arm, |peer| solver.boundary_type(arm, peer, outer))
            }),
            _ => inferred,
        };
        outer.pop();
        adapted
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
                        let instance = self.class_instance(class, &[], None);
                        self.class_insts[instance].ty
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
                        self.class_insts[instance].ty
                    }
                    Some(id) if let Some(done) = self.resources.get(&id) => {
                        self.class_insts[*done].ty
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
