//! Select guest roots and adapt their solved results to the selected world.
use super::*;
use crate::engine::types::{ChildPairs, ExportParams, WitView};
use crate::wit::{ResourceId, WitValue};
use hir_compat::{ExportDeclaration, Target, Witness, Witnesses};

#[derive(Clone, Copy)]
struct Position {
    ty: Ty,
    resource: Option<ResourceId>,
}

type Parameters = Pool<ExportParams, Position>;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn seed_roots<'r: 'h>(
        &mut self,
        witnesses: Vec<hir_compat::SourceWitness<'r>>,
        mut pending: hir_compat::ResourceClasses<ClassId>,
    ) -> Result<(InstanceId, Witnesses<'r, ExportRoot>)> {
        let init_inst = self.request_instance(InstanceReq::new(TemplateId::INIT, &[], None))?;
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
    ) -> Result<ExportRoot> {
        let receiver = match target {
            Target::Method(owner, _) | Target::Destructor(owner, _) => {
                Some(Receiver::Class(*self.resources.get(&owner).ok_or_else(
                    || Diagnostic::internal("missing resource receiver"),
                )?))
            }
            _ => None,
        };
        let mut args = Vec::with_capacity(inputs.len());
        let mut params: Vec<_> = inputs.iter().map(|p| p.ty).collect();
        let target = target.try_map(|tid| {
            let view = self.index.view(tid);
            let mut witness = Export::Wit;
            match decl {
                ExportDeclaration::Source(name) => {
                    args = self.declared_arguments(tid)?;
                    witness = Export::Source(name);
                }
                ExportDeclaration::Destructor(_) => (),
                ExportDeclaration::Function(..) => {
                    let first = usize::from(receiver.is_some());
                    for (i, &p) in inputs.iter().skip(first).enumerate() {
                        let ty = if let Some(resource) =
                            p.resource.and_then(|id| self.resources.get(&id))
                        {
                            self.class_insts[*resource].ty
                        } else if let Some(local) =
                            (view.params.get(i)).and_then(|param| self.index.local_idx(param.id))
                            && let flags = self.index.locals.rows[local].flags
                            && flags.contains(LocalFlags::PARAM_ANNOTATED)
                        {
                            let declared = self.declared_local(None, local);
                            params[first + i] = self.inbound(declared, p.ty);
                            declared
                        } else {
                            p.ty
                        };
                        args.push(self.realize(Ty::BOTTOM, ty));
                    }
                }
            }
            let mut request = InstanceReq::new(tid, &args, None).receiver(receiver);
            request.witness = Some(witness);
            self.request_instance(request)
        })?;
        Ok(match (decl, target) {
            (ExportDeclaration::Source(_), Target::Function(id)) => ExportRoot::Source(id),
            _ => ExportRoot::Wit {
                target,
                params: self.types.type_list(&params),
                result: output.map_or(Ty::VOID, |p| p.ty),
            },
        })
    }

    pub(super) fn bind_results(&mut self, exports: &mut Witnesses<'_, ExportRoot>) {
        for witness in exports {
            let Witness::Export(
                ExportDeclaration::Function(entry, _),
                ExportRoot::Wit { target, result, .. },
            ) = witness
            else {
                continue;
            };
            let Some(id) = target.result_function() else {
                continue;
            };
            let mut returned = self.held(self.instances[id].return_loc);
            if self.index.view(self.instances[id].template).is_async {
                returned = self.awaited_type(returned);
            }
            let contract = (entry.function.result)
                .and_then(|ty| perry_contract::result_type(entry.resolve, ty));
            let host = match contract {
                Some(contract) if returned != Ty::DYNAMIC && !self.is_explicit_result(returned) => {
                    contract.ok.map_or(Ty::VOID, |ty| {
                        let value = WitValue {
                            resolve: entry.resolve,
                            ty,
                        }
                        .canonical();
                        self.types.wit_type(self.ctx, value, WitView::Reference)
                    })
                }
                _ => *result,
            };
            *result = self.outbound(returned, host);
            if std::env::var("DUMP").is_ok() { eprintln!("returned {}\nhost {}\nresult {}", self.dump(returned, 0), self.dump(host, 0), self.dump(*result, 0)); }
        }
    }

    pub(super) fn dump_locals(&mut self) {
        if std::env::var("DUMP").is_err() { return; }
        for owner in self.instances.ids().collect::<Vec<_>>() {
            if std::env::var("DUMP").as_deref() != Ok("all") && self.runs_natively(owner) { continue; }
            for local in self.index.locals.rows.ids().collect::<Vec<_>>() {
                if self.index.locals.rows[local].owner != self.instances[owner].template { continue; }
                if let Some(slot) = self.local_location(owner, local) {
                    let ty = self.facts.values[slot];
                    eprintln!("{owner:?} {}: {}", local.index(), self.dump(ty, 0));
                }
            }
        }
    }

    pub(super) fn dump(&self, ty: Ty, depth: usize) -> String {
        if depth > 5 { return "..".into(); }
        let id = self.types.canonical(ty).raw();
        let object = if self.types.object_of(ty).is_some() { format!("@{id}{}", if self.is_boxed(ty) {"!"} else {""}) } else { String::new() };
        let body = match self.types.kind(ty) {
            TyKind::Union(_) => self.types.alternatives(ty).iter().map(|&t| self.dump(t, depth + 1)).collect::<Vec<_>>().join(" | "),
            TyKind::Layout(Layout::Record(props)) => format!("{{{}}}", self.types.object_slice(props).iter().map(|p| format!("{}{}: {}", self.types.name_str(p.name), if p.optional {"?"} else {""}, self.dump(p.ty, depth + 1))).collect::<Vec<_>>().join(", ")),
            TyKind::Layout(Layout::Array(item)) => format!("[{}]", self.dump(item, depth + 1)),
            TyKind::Layout(Layout::Tuple(items)) => format!("({})", self.types.ty_slice(items).iter().map(|&t| self.dump(t, depth + 1)).collect::<Vec<_>>().join(", ")),
            kind => format!("{kind:?}").chars().take(60).collect(),
        };
        format!("{object}{}{body}", if matches!(self.types.kind(ty), TyKind::Union(_)) && self.is_boxed(ty) {"BOXED "} else {""})
    }

    /// Whether a function returns the cases of a WIT result, rather than the success payload.
    fn is_explicit_result(&self, ty: Ty) -> bool {
        self.types.alternatives(ty).iter().any(|&arm| {
            self.types.closed_record(arm).is_some_and(|props| {
                (self.types.object_slice(props).iter())
                    .any(|field| self.types.name_str(field.name) == perry_mir::RESULT_TAG)
            })
        })
    }

    /// The slots of a declared record can have widened in the guest.
    fn inbound(&mut self, ty: Ty, host: Ty) -> Ty {
        let written = self.declared_type(ty);
        if self.types.is_text_or_bytes(written) {
            return host;
        }
        match self.types.kind(written) {
            TyKind::Union(_)
            | TyKind::Layout(Layout::Array(_) | Layout::Record(_) | Layout::Dictionary(_)) => {
                self.map_pairs(written, host, Self::inbound)
            }
            _ => ty,
        }
    }

    /// The form of a result at the boundary. A part that the host admits keeps its own. Any other
    /// takes that of the host, and the adapter checks its value.
    fn outbound(&mut self, ty: Ty, host: Ty) -> Ty {
        let (present, absence) = self.types.strip_nullish(ty);
        let (wanted, admitted) = self.types.strip_nullish(host);
        if host == Ty::VOID {
            return ty;
        }
        if present == Ty::NEVER || matches!(self.types.kind(wanted), TyKind::WitCarrier(_)) {
            return host;
        }
        let form = self.outbound_present(present, wanted);
        self.types.with_absences(form, admitted.map(|state| absence.unwrap_or(state)))
    }

    fn outbound_present(&mut self, ty: Ty, host: Ty) -> Ty {
        let boxed = self.is_boxed(ty);
        match (self.types.kind(ty), self.types.kind(host)) {
            (_, TyKind::Native(Home::Uint8ArrayPrototype))
                if boxed || self.types.is_text_or_bytes(ty) =>
            {
                self.types.host_bytes(self.ctx)
            }
            (TyKind::Layout(Layout::Array(item)), TyKind::Native(Home::Uint8ArrayPrototype)) => {
                let item = self.outbound(item, Ty::NUMBER);
                self.types.array(item)
            }
            _ if boxed || !self.admits(host, ty) => {
                self.map_children(host, |solver, part| solver.outbound(Ty::DYNAMIC, part))
            }
            _ => self.map_pairs(host, ty, |solver, host, ty| solver.outbound(ty, host)),
        }
    }

    /// Whether every value of `ty` has the outer form that `host` describes.
    fn admits(&self, host: Ty, ty: Ty) -> bool {
        let types = &self.types;
        let (arms, choices) = (types.alternatives(ty), types.alternatives(host));
        if let ([arm], [choice]) = (arms, choices) {
            return self.admits_arm(*choice, *arm);
        }
        arms.iter().all(|&arm| {
            choices.iter().any(|&choice| {
                arm == choice
                    || types.widened(arm) == choice
                    || self.names_choice(choice, arm) && self.admits_arm(choice, arm)
            })
        })
    }

    /// Whether the layout of `ty` tells `choice` from the other choices of a host type.
    fn names_choice(&self, choice: Ty, ty: Ty) -> bool {
        let types = &self.types;
        let (TyKind::Layout(Layout::Record(own)), TyKind::Layout(Layout::Record(wanted))) =
            (types.kind(ty), types.kind(choice))
        else {
            return types.pairs(ty, choice);
        };
        types.object_slice(wanted).iter().all(|field| {
            types.widened(field.ty) == field.ty
                || (types.object_slice(own).iter())
                    .any(|own| own.name == field.name && own.ty == field.ty)
        })
    }

    fn admits_arm(&self, host: Ty, ty: Ty) -> bool {
        let types = &self.types;
        match (types.kind(ty), types.kind(host)) {
            (TyKind::Layout(Layout::Record(own)), TyKind::Layout(Layout::Record(wanted))) => {
                let absent = |field: &ObjectProp| {
                    field.optional || types.may_be_absent(field.ty, Absence::Both)
                };
                types.object_slice(wanted).iter().all(|field| {
                    let own = types.object_slice(own).iter().find(|own| own.name == field.name);
                    own.is_some_and(|own| !own.optional || absent(field))
                })
            }
            (kind, target) => !kind.lists() || !target.lists() || kind.is_array() == target.is_array(),
        }
    }

    fn map_pairs(&mut self, ty: Ty, host: Ty, map: fn(&mut Self, Ty, Ty) -> Ty) -> Ty {
        match (self.types.kind(ty), self.types.kind(host)) {
            (TyKind::Layout(layout), TyKind::Layout(other))
                if ChildPairs::new(layout, other).is_some() =>
            {
                let optional: Vec<_> = match layout {
                    Layout::Record(props) => (self.types.object_slice(props).iter())
                        .map(|field| field.optional)
                        .collect(),
                    _ => Vec::new(),
                };
                let mut optional = optional.into_iter();
                let mapped = self.declared_slots(ty, layout);
                let mapped = self.map_slots(mapped, Some(other), |solver, slot, part| {
                    let optional = optional.next() == Some(true);
                    let Some(part) = part else {
                        return slot;
                    };
                    if !optional {
                        return map(solver, slot, part);
                    }
                    let (present, absence) = solver.types.strip_nullish(slot);
                    let wanted = solver.types.strip_nullish(part).0;
                    let present = map(solver, present, wanted);
                    solver.types.with_absences(present, absence)
                });
                if mapped == layout {
                    ty
                } else {
                    self.types.describe(mapped)
                }
            }
            (TyKind::Union(_), TyKind::Union(_)) => self.map_children(ty, |solver, arm| {
                let choices = solver.types.alternatives(host).iter().copied();
                let peer = { choices }.find(|&choice| solver.types.pairs(arm, choice));
                peer.map_or(arm, |peer| map(solver, arm, peer))
            }),
            _ => ty,
        }
    }

    /// Dynamic code can have written an absence that the declared type excludes.
    fn declared_slots(&mut self, ty: Ty, layout: Layout) -> Layout {
        let declared = self.types.layout(self.types.annotation(ty));
        self.map_slots(layout, declared, |solver, slot, declared| match declared {
            Some(ty) if !solver.types.may_be_absent(ty, Absence::Both) => {
                solver.types.exclude_absences(slot, Absence::Both)
            }
            _ => slot,
        })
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
