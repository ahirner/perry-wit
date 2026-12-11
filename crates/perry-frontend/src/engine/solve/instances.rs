//! Seed reachable functions and specialize function and class instances.
use super::*;
use hir_compat::Target;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn seed_roots<'r: 'h>(
        &mut self,
        witnesses: Vec<hir_compat::SourceWitness<'r>>,
        mut pending: hir_compat::ResourceClasses<ClassId>,
    ) -> Result<(InstanceId, hir_compat::Witnesses<'r, ExportRoot>)> {
        let init_inst = self.request_instance(InstanceReq::new(TemplateId::INIT, &[], None))?;
        self.enqueue(init_inst);
        let mut constructors = HashMap::new();
        for w in &witnesses {
            if let Some(sig) = &w.signature {
                match w.target {
                    Some(Target::Constructor(owner)) => {
                        constructors.entry(owner).or_insert(sig.params.as_slice());
                    }
                    Some(Target::Function(id)) => {
                        let tid = self
                            .index
                            .template_of_func(id)
                            .ok_or_else(|| Diagnostic::internal("missing export template"))?;
                        let previous = self.list_exports[tid].get_or_insert(sig.result);
                        if previous.map(|v| v.ty) != sig.result.map(|v| v.ty) {
                            *previous = None;
                        }
                    }
                    _ => {}
                }
            }
        }
        while let Some((owner, resource)) = pending.pop_first() {
            self.exported_class(
                owner,
                resource,
                &mut pending,
                &constructors,
                &mut Vec::new(),
            )?;
        }
        let mut exports = Vec::with_capacity(witnesses.len());
        for witness in witnesses {
            let Some(target) = witness.target else {
                exports.push(witness.with_target(None));
                continue;
            };
            let signature = witness.signature.as_ref();
            let adapter = !matches!(target, Target::Function(_))
                || signature.is_some_and(|sig| {
                    sig.params
                        .iter()
                        .chain(&sig.result)
                        .any(|&value| self.exported_instance(value).is_some())
                });
            let receiver = match target {
                Target::Method(owner, _) | Target::Destructor(owner, _) => Some(Receiver::Class(
                    self.resources
                        .get(&owner)
                        .map(|r| r.class)
                        .ok_or_else(|| Diagnostic::internal("missing resource receiver"))?,
                )),
                _ => None,
            };
            let target = target.try_map(|fid| {
                let tid = self
                    .index
                    .template_of_func(fid)
                    .ok_or_else(|| Diagnostic::internal("missing export template"))?;
                let view = self.index.view(tid);
                let args = if let Some(sig) = signature {
                    let mut args = Vec::with_capacity(sig.params.len());
                    for (i, &value) in sig
                        .params
                        .iter()
                        .skip(usize::from(receiver.is_some()))
                        .enumerate()
                    {
                        let ty = if let Some(class) = self.exported_instance(value) {
                            self.types.class_inst(class)
                        } else if let Some(p) = view.params.get(i).filter(|p| {
                            self.index.local_idx(p.id).is_some_and(|id| {
                                self.index.locals.rows[id]
                                    .flags
                                    .contains(LocalFlags::PARAM_ANNOTATED)
                            })
                        }) {
                            self.index.locals.rows[self.index.param_local(p)?].declared
                        } else {
                            self.types.export_type(self.ctx, value)
                        };
                        args.push(self.instantiate_annotated_class(ty, 0, None)?);
                    }
                    args
                } else {
                    self.declared_arguments(tid)?
                };
                let mut request = InstanceReq::new(tid, &args, None).receiver(receiver);
                request.witness = (!adapter).then_some(&witness);
                self.request_instance(request)
            })?;
            let root = match target {
                Target::Function(id) if !adapter => ExportRoot::Function(id),
                _ => {
                    let signature = signature.ok_or_else(|| {
                        Diagnostic::internal("resource export requires a WIT signature")
                    })?;
                    let params: Vec<_> = signature
                        .params
                        .iter()
                        .map(|&value| self.types.export_type(self.ctx, value))
                        .collect();
                    let params = self.types.tuple(&params);
                    let result = match (signature.result, target) {
                        (Some(value), _) if self.exported_instance(value).is_some() => {
                            AdapterResult::Declared(self.types.export_type(self.ctx, value))
                        }
                        (
                            Some(_),
                            Target::Function(id) | Target::Method(_, id) | Target::Static(_, id),
                        ) => AdapterResult::Inferred(self.instances[id].return_loc),
                        _ => AdapterResult::Declared(Ty::VOID),
                    };
                    ExportRoot::Adapter {
                        target,
                        params,
                        result,
                    }
                }
            };
            exports.push(witness.with_target(Some(root)));
        }
        Ok((init_inst, exports))
    }

    /// Route each unannotated export whose result has dynamic or undefined parts through an
    /// adapter that converts those parts to their WIT types after the call, and after its
    /// promise settles for an async function. The function's instance keeps its guest result,
    /// so internal calls observe no conversion and each WIT export of the function converts to
    /// its own result type.
    pub(super) fn boundary_adapters<'r>(
        &mut self,
        exports: hir_compat::Witnesses<'r, ExportRoot>,
    ) -> hir_compat::Witnesses<'r, ExportRoot> {
        let mut adapted = Vec::new();
        let exports: Vec<_> = exports
            .into_iter()
            .map(|witness| {
                let (Some(&ExportRoot::Function(id)), Some(signature)) =
                    (witness.target.as_ref(), witness.signature.as_ref())
                else {
                    return witness;
                };
                let instance = &self.instances[id];
                let Some(declared) = signature
                    .result
                    .filter(|_| instance.declared_result.is_none())
                else {
                    return witness;
                };
                let inferred = self.facts[instance.return_loc];
                let inferred = self.awaited_type(id, inferred);
                let normalized = self.resolve_tracked_arrays(inferred);
                let declared = self.types.export_type(self.ctx, declared);
                let result = self.boundary_type(normalized, declared);
                if result == normalized || self.types.is_open(normalized) {
                    return witness;
                }
                let params: Vec<_> = signature
                    .params
                    .iter()
                    .map(|&value| self.types.export_type(self.ctx, value))
                    .collect();
                let params = self.types.tuple(&params);
                adapted.push(id);
                witness.with_target(Some(ExportRoot::Adapter {
                    target: Target::Function(id),
                    params,
                    result: AdapterResult::Declared(result),
                }))
            })
            .collect();
        for id in adapted {
            self.instances[id].is_witness = exports
                .iter()
                .any(|witness| matches!(witness.target, Some(ExportRoot::Function(direct)) if direct == id));
        }
        exports
    }

    fn resolve_tracked_arrays(&mut self, ty: Ty) -> Ty {
        self.resolve_tracked_arrays_inner(ty, &mut Vec::new())
    }

    fn resolve_tracked_arrays_inner(&mut self, ty: Ty, visiting: &mut Vec<LocId>) -> Ty {
        if let Some(loc) = self.types.tracked_array(ty) {
            let (root, elem) = self.facts.resolve(loc);
            if visiting.contains(&root) {
                return Ty::OPEN;
            }
            visiting.push(root);
            let elem = self.resolve_tracked_arrays_inner(elem, visiting);
            visiting.pop();
            return self.types.array(elem);
        }
        let Ok(rebuilt) = self.try_map_children(ty, |solver, child| {
            Ok::<_, std::convert::Infallible>(solver.resolve_tracked_arrays_inner(child, visiting))
        });
        rebuilt
    }

    /// An export's inferred result with each dynamic part replaced by that part of its WIT
    /// type. A dynamic `list<u8>` part is a `Uint8Array`, which the adapter converts as
    /// `new Uint8Array(value)` does, from a byte view or an array of numbers alike. An
    /// undefined part where the WIT type is a string, a list or a record converts by throwing a
    /// `TypeError`, as a JavaScript component's binding does.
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
            && present != Ty::VOID
            && (declared == Ty::STRING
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
            (_, TyKind::Array(item)) if dynamic => {
                let item = self.boundary_type(Ty::DYNAMIC, item);
                self.types.array(item)
            }
            (_, TyKind::Object { props, index: None }) if dynamic => {
                let fields: Vec<_> = self
                    .types
                    .object_slice(props)
                    .to_vec()
                    .into_iter()
                    .map(|field| ObjectProp {
                        ty: self.boundary_type(Ty::DYNAMIC, field.ty),
                        ..field
                    })
                    .collect();
                self.types.object(&fields, None)
            }
            (_, TyKind::Union(members)) if dynamic => {
                let members: Vec<_> = self
                    .types
                    .ty_slice(members)
                    .to_vec()
                    .into_iter()
                    .map(|member| self.boundary_type(Ty::DYNAMIC, member))
                    .collect();
                self.types.union(&members)
            }
            _ if dynamic => declared,
            (TyKind::Object { props, index: None }, TyKind::Object { props: wit, .. }) => {
                let fields = self.types.object_slice(props).to_vec();
                let wit = self.types.object_slice(wit).to_vec();
                let merged: Vec<_> = fields
                    .into_iter()
                    .map(|field| match wit.iter().find(|w| w.name == field.name) {
                        Some(w) => ObjectProp {
                            ty: self.boundary_type(field.ty, w.ty),
                            ..field
                        },
                        None => field,
                    })
                    .collect();
                self.types.object(&merged, None)
            }
            (TyKind::Array(item), TyKind::Array(wit)) => {
                let item = self.boundary_type(item, wit);
                self.types.array(item)
            }
            _ => inferred,
        }
    }

    pub(super) fn declared_arguments(&mut self, template: TemplateId) -> Result<Vec<Ty>> {
        let bindings = self.default_type_param_bindings(template);
        self.index
            .view(template)
            .params
            .iter()
            .map(|p| {
                let declared = self.index.locals.rows[self.index.param_local(p)?].declared;
                let ty = self.types.substitute(declared, &bindings);
                self.instantiate_annotated_class(ty, 0, None)
            })
            .collect()
    }

    fn exported_instance(&self, value: crate::wit::WitValue<'_>) -> Option<ClassInstId> {
        Some(self.resources.get(&value.resource()?)?.class)
    }

    fn exported_class(
        &mut self,
        owner: crate::wit::ResourceId,
        resource: hir_compat::ResourceClass<ClassId>,
        pending: &mut hir_compat::ResourceClasses<ClassId>,
        constructors: &HashMap<crate::wit::ResourceId, &[crate::wit::WitValue<'_>]>,
        active: &mut Vec<(crate::wit::ResourceId, ClassId)>,
    ) -> Result<ClassInstId> {
        if self.index.class(resource.class).hierarchy {
            return Err(Diagnostic::unsupported(
                "WIT resource classes cannot participate in inheritance",
            ));
        }
        active.push((owner, resource.class));
        let mut args = Vec::new();
        for &param in constructors.get(&owner).copied().unwrap_or_default() {
            let ty = match param.resource() {
                Some(id) if let Some(&(_, class)) = active.iter().find(|(key, _)| *key == id) => {
                    self.index.class(class).ty
                }
                Some(id) if let Some(declaration) = pending.remove(&id) => {
                    let instance =
                        self.exported_class(id, declaration, pending, constructors, active)?;
                    self.types.class_inst(instance)
                }
                Some(id) if let Some(done) = self.resources.get(&id) => {
                    self.types.class_inst(done.class)
                }
                _ => self.types.export_type(self.ctx, param),
            };
            args.push(ty);
        }
        active.pop();
        let instance = self.construct_class(resource.class, &args, Vec::new(), 0, None)?;
        self.resources.insert(owner, resource.with_class(instance));
        Ok(instance)
    }

    fn default_type_param_bindings(&mut self, tid: TemplateId) -> Vec<(shapes::TypeName, Ty)> {
        let view = self.index.view(tid);
        view.type_params
            .iter()
            .filter_map(|tp| {
                Some((
                    shapes::TypeName::new(self.ctx, tp.name.clone()),
                    self.types.intern_hir(
                        self.ctx,
                        tp.constraint.as_deref().or(tp.default.as_deref())?,
                        true,
                    ),
                ))
            })
            .collect()
    }

    pub(super) fn instantiate_annotated_class(
        &mut self,
        ty: Ty,
        byte_offset: u32,
        caller: Option<InstanceId>,
    ) -> Result<Ty> {
        let kind = self.types.kind(ty);
        let resolved = match kind {
            TyKind::Array(_) | TyKind::Promise(..) | TyKind::Union(_) | TyKind::Generic { .. } => {
                self.try_map_children(ty, |s, child| {
                    s.instantiate_annotated_class(child, byte_offset, caller)
                })?
            }
            _ => ty,
        };
        let Some((base, args)) = self.types.kind(resolved).nominal() else {
            return Ok(resolved);
        };
        let Some(class) = self.decls.symbol(base).and_then(|s| s.class_id()) else {
            return Ok(resolved);
        };
        if self.index.class(class).hierarchy {
            return Ok(Ty::DYNAMIC);
        }
        let args = args.map_or_else(Vec::new, |s| self.types.ty_slice(s).to_vec());
        let instance = self.request_class_inst(class, &args, byte_offset, caller)?;
        Ok(self.types.class_inst(instance))
    }

    /// Signatures describe calls. Storage for a function holds its identity and captures.
    pub(super) fn callable_layout(&mut self, declared: Ty, actual: Ty) -> Result<Ty> {
        if self.types.is_open(actual) || matches!(actual, Ty::DYNAMIC | Ty::NEVER) {
            return Ok(actual);
        }
        let Some(wanted) = self.types.closed_record(declared) else {
            if matches!(self.types.kind(declared), TyKind::Signature { .. })
                && !self.types.is_function_set(actual)
            {
                return Err(diag!(
                    codes::TYPE_MISMATCH,
                    "expected a function in the return value"
                ));
            }
            return Ok(actual);
        };
        let fields = self.types.closed_record(actual).ok_or_else(|| {
            diag!(
                codes::TYPE_MISMATCH,
                "expected a record in the return value"
            )
        })?;
        let mut props = self.types.object_slice(wanted).to_vec();
        for (i, prop) in props.iter_mut().enumerate() {
            if !self.types.annotates_function(prop.ty) {
                continue;
            }
            if let Some(value) = self
                .types
                .matching_field(fields, i, |name| name == prop.name)
            {
                prop.ty = self.callable_layout(prop.ty, value.ty)?;
            } else if prop.optional {
                prop.ty = Ty::VOID;
            } else {
                return Err(diag!(
                    codes::MISSING_REQUIRED_FIELD,
                    "missing required record field '{}'",
                    self.types.name_str(prop.name)
                ));
            }
        }
        Ok(self.types.object(&props, None))
    }

    pub(super) fn regex_annotation(&self, ty: Ty) -> bool {
        matches!(self.types.kind(ty), TyKind::Regex(_))
            || self.types.kind(ty).nominal().is_some_and(|(name, _)| {
                self.decls.unshadowed(name) && name.get(self.ctx) == "RegExp"
            })
    }

    fn specialized_argument(&mut self, ty: Ty, declared: Option<Ty>) -> bool {
        match self.types.kind(ty) {
            _ if self.types.view_properties(ty).is_some() => true,
            TyKind::ClassConstructor(_) | TyKind::Func(_) => true,
            TyKind::Promise(_, reason) if reason != Ty::BOXED_REASON => true,
            TyKind::Array(seed) => {
                let actual = self
                    .types
                    .tracked_array(ty)
                    .map_or(seed, |loc| self.facts[loc]);
                declared.is_some_and(|annotation| {
                    matches!(self.types.kind(annotation),
                        TyKind::Array(expected) if actual != expected && self.types.accepts(actual, expected)
                    )
                })
            }
            TyKind::Dynamic => declared.is_some_and(|ty| {
                let structure = shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                    .structure(ty)
                    .unwrap_or(ty);
                let element = match self.types.kind(structure) {
                    TyKind::Array(element) => element,
                    _ => structure,
                };
                self.types.kind(element).nominal().is_some_and(|(name, _)| {
                    self.decls.unshadowed(name)
                        && crate::source::CollectionKind::from_type_name(name.get(self.ctx))
                            .is_some()
                }) || self.hierarchy_annotation(ty)
            }),
            TyKind::Regex(_) => {
                declared.is_none_or(|d| self.types.is_open(d) || self.regex_annotation(d))
            }
            _ => self.arrays.contains(self.types, ty),
        }
    }

    fn annotated_argument(
        &mut self,
        declared: Ty,
        value: Ty,
        caller: Option<InstanceId>,
    ) -> Option<Ty> {
        let element = self.constrain_array_element(value, declared);
        if let Some(reader) = caller {
            if let Some(promise) = self.contextual_promise(reader, declared, value) {
                return Some(promise);
            }
            if !self.types.is_open(declared) && !self.types.annotates_function(declared) {
                self.observe_erased_rejections(reader, value, declared);
            }
        }
        match self.types.kind(declared) {
            TyKind::Dynamic => {
                if value != Ty::BOTTOM {
                    self.make_dynamic(value);
                }
                Some(declared)
            }
            TyKind::Array(Ty::DYNAMIC) if element.is_some() || value == declared => Some(declared),
            TyKind::Array(_)
                if element.is_some()
                    && self.types.tracked_array(value).is_none()
                    && !self.arrays.contains(self.types, value) =>
            {
                Some(self.resolve_cell_read(caller?, value))
            }
            _ => None,
        }
    }

    /// The runtime accepts a boxed operand when the source has no concrete native layout.
    /// The source expression is still checked when it is lowered at the call site.
    fn runtime_argument(&mut self, ty: Ty) -> Ty {
        if ty != Ty::BOTTOM && self.types.is_open(ty) {
            self.make_dynamic(ty);
            Ty::DYNAMIC
        } else {
            ty
        }
    }

    pub(super) fn request_instance(&mut self, req: InstanceReq<'_>) -> Result<InstanceId> {
        self.request_instance_inner(req, false).map(|(id, _)| id)
    }

    pub(super) fn request_call(&mut self, req: InstanceReq<'_>) -> Result<(InstanceId, Ty)> {
        self.request_instance_inner(req, true)
    }

    fn request_instance_inner(
        &mut self,
        req: InstanceReq<'_>,
        read_result: bool,
    ) -> Result<(InstanceId, Ty)> {
        let InstanceReq {
            witness,
            template,
            receiver,
            capture_owner,
            args,
            explicit_type_args,
            call_byte_offset,
            caller,
            invocation,
            given,
        } = req;
        let view = self.index.view(template);
        let runtime = self.index.in_runtime(template);
        let receiver = if view.captures_this {
            capture_owner.receiver(&self.instances)
        } else if let Some(Receiver::Object(ty)) = receiver
            && runtime
        {
            Some(Receiver::Object(self.runtime_argument(ty)))
        } else {
            receiver
        };
        let receiver = match (receiver, caller) {
            (Some(Receiver::Object(ty)), Some(reader)) => {
                Some(Receiver::Object(self.array_receiver(reader, ty)))
            }
            _ => receiver,
        };
        let argc = match view.argc {
            None => Ty::VOID,
            Some(_) if invocation == Invocation::VariableArity || invocation.boxed() => Ty::NUMBER,
            Some(_) => self.types.number_literal(given as f64),
        };
        let index = self.index;
        // Switch parameters keep their literal arguments; dynamic parameters take their declared
        // type; others take the widened type.
        let widened: Vec<Ty> = args
            .iter()
            .enumerate()
            .map(|(i, &ty)| {
                if witness.is_none()
                    && let Some(param) = view.params.get(i)
                {
                    use crate::engine::boundary::ParameterUse;
                    match index.parameter_use(template, param) {
                        ParameterUse::Unused => return Ty::DYNAMIC,
                        ParameterUse::Dynamic => {
                            self.constrain_array_element(ty, Ty::DYNAMIC);
                            self.make_dynamic(ty);
                            return Ty::DYNAMIC;
                        }
                        ParameterUse::Typed => {}
                    }
                }
                if let TyKind::Func(identity) = self.types.kind(ty) {
                    self.capture_at_call(identity, caller, view.is_async);
                }
                let ty = if runtime {
                    self.runtime_argument(ty)
                } else {
                    ty
                };
                let value = self.shared_array_argument(ty);
                let local = view
                    .params
                    .get(i)
                    .filter(|p| !p.is_rest)
                    .and_then(|p| index.local_idx(p.id))
                    .and_then(|id| index.locals.rows.get(id));
                if let Some(declared) =
                    local.and_then(|row| self.annotated_argument(row.declared, value, caller))
                {
                    return declared;
                }
                let wide = self.types.widened(value);
                let switch =
                    local.is_some_and(|row| row.flags.contains(LocalFlags::SWITCH_PARAMETER));
                if wide != value && switch { value } else { wide }
            })
            .collect();
        let args = widened.as_slice();
        let is_monomorphic_plain = matches!(view.kind, TemplateKind::Function)
            && !args.iter().any(|&ty| self.types.widened(ty) != ty)
            && view.type_params.is_empty()
            && !args.iter().enumerate().any(|(i, &ty)| {
                let annotation = view
                    .params
                    .get(i)
                    .and_then(|param| index.local_idx(param.id))
                    .map(|local| index.locals.rows[local].declared);
                self.specialized_argument(ty, annotation)
            })
            && view.params.iter().all(|p| {
                let declared = (index.param_local(p).ok())
                    .and_then(|id| index.locals.rows.get(id))
                    .map(|row| row.declared);
                !matches!(p.ty, HirType::Any | HirType::Unknown)
                    && declared.is_some_and(|ty| {
                        !self.types.is_open(ty) && !self.types.annotates_function(ty)
                    })
                    && !p.is_rest
                    && p.default.is_none()
            });
        let canonical_buf: Vec<Ty>;
        let args = if is_monomorphic_plain
            && receiver.is_none()
            && capture_owner.is_none()
            && explicit_type_args.is_empty()
            && !view.params.is_empty()
        {
            canonical_buf = self
                .declared_arguments(template)?
                .into_iter()
                .enumerate()
                .map(|(i, decl)| {
                    if let Some(&actual) = args.get(i)
                        && let Some(loc) = self.types.tracked_array(actual)
                        && let TyKind::Array(expected) = self.types.kind(decl)
                        && self.facts[loc] == expected
                    {
                        actual
                    } else {
                        decl
                    }
                })
                .collect();
            canonical_buf.as_slice()
        } else {
            args
        };
        let is_promise_handle = matches!(
            view.kind,
            TemplateKind::PromiseResolve(_) | TemplateKind::PromiseReject(_)
        );
        let args = if is_promise_handle {
            args.get(..1).unwrap_or(&[])
        } else {
            args
        };
        let inputs = self.types.tuple(args);
        let (mut args_key, mut args_bindings, args_open) = self.array_argument_key(inputs, caller);
        let list_result =
            if self.index.returns_empty_list.contains(template.index()) && !view.explicit_return {
                let result = match witness {
                    Some(w) => w.signature.as_ref().and_then(|s| s.result),
                    None => self.list_exports[template].flatten(),
                };
                caller
                    .and_then(|id| self.instances.get(id))
                    .filter(|i| i.template == template)
                    .and_then(|i| i.list_result)
                    .or_else(|| {
                        let ty = self.types.export_type(self.ctx, result?);
                        matches!(self.types.kind(ty), TyKind::Array(_)).then_some(ty)
                    })
            } else {
                None
            };
        let mut recv_bindings = Vec::new();
        let mut recv_open = false;
        let mut receiver_key = receiver.map(|receiver| match receiver {
            Receiver::Object(ty) => {
                let (key, bindings, open) = self.array_argument_key(ty, caller);
                recv_bindings = bindings;
                recv_open = open;
                Receiver::Object(key)
            }
            Receiver::Class(class) => Receiver::Class(class),
        });
        // While any array input is still unresolved, keep all caller array cells directly so
        // transitional instances cannot write temporary parameter cells into the open array.
        if args_open || recv_open {
            args_key = ArgumentKey(inputs);
            args_bindings.clear();
            receiver_key = receiver.map(|receiver| match receiver {
                Receiver::Object(ty) => Receiver::Object(ArgumentKey(ty)),
                Receiver::Class(class) => Receiver::Class(class),
            });
            recv_bindings.clear();
        }
        let declaration = GenericOwner::Function(template);
        let mut arguments = vec![Ty::OPEN; view.type_params.len()];
        for (slot, &ty) in arguments.iter_mut().zip(explicit_type_args) {
            if !self.types.is_open(ty) {
                *slot = ty;
            }
        }
        if arguments.contains(&Ty::OPEN) {
            self.unify_params(view.params, args, declaration, &mut arguments, caller)?;
        }
        // An argument the call does not infer takes the parameter's default, as TypeScript
        // does; a witness, which has no call, also takes its constraint.
        for (slot, tp) in arguments.iter_mut().zip(view.type_params) {
            let fallback = match witness {
                Some(_) => tp.constraint.as_deref().or(tp.default.as_deref()),
                None => tp.default.as_deref(),
            };
            if *slot == Ty::OPEN
                && let Some(default) = fallback
            {
                *slot = self.types.intern_hir(self.ctx, default, true);
            }
        }
        let type_arguments = self.types.tuple(&arguments);
        let type_arguments_key =
            self.array_type_arguments_key(type_arguments, &args_bindings, &recv_bindings);
        let key: InstanceKey = (
            template,
            receiver_key,
            capture_owner,
            args_key,
            type_arguments_key,
            list_result,
            argc,
            invocation,
        );
        if let Some(&id) = self.instance_index.get(&key) {
            if let Some(caller) = caller {
                self.propagate_instance_arrays(caller, id, &args_bindings, &recv_bindings);
            } else {
                self.share_array_layouts(inputs, self.instances[id].args);
                if let (Some(Receiver::Object(actual)), Some(Receiver::Object(original))) =
                    (receiver, self.instances[id].receiver)
                {
                    self.share_array_layouts(actual, original);
                }
            }
            self.instances[id].is_witness |= witness.is_some();
            if self.inst_superseded.remove(id.index()) {
                bump_count(&mut self.template_counts, template);
                self.enqueue(id);
            }
            let result = caller.filter(|_| read_result).map_or(Ty::BOTTOM, |reader| {
                self.read_instance_result(reader, id, &args_bindings, &recv_bindings)
            });
            return Ok((id, result));
        }

        if self.template_counts[template] >= INSTANCE_BUDGET {
            self.prune_unreachable();
            if self.template_counts[template] >= INSTANCE_BUDGET {
                return Err(self.budget_error(template, args, caller, call_byte_offset));
            }
        }
        let first_instance = self.template_counts[template] == 0;
        bump_count(&mut self.template_counts, template);

        if let Some(caller) = caller
            && let Some((param, _)) = view
                .type_params
                .iter()
                .zip(&arguments)
                .find(|(_, ty)| **ty == Ty::OPEN)
        {
            let err = diag!(
                codes::MISSING_TYPE_ANNOTATION,
                "cannot infer type argument '{}' for generic function '{}'",
                param.name,
                hir_compat::display_name(&view.name)
            );
            let err = self.hir.locations.annotate_call(err, call_byte_offset);
            return Err(attach_inst_chain(
                &self.instances,
                self.index,
                &self.hir.locations,
                err,
                caller,
            ));
        }
        let (param_inputs, param_args_locs) = self.parameterize_array_cells(inputs, &args_bindings);
        let (param_receiver, param_recv_locs) = match receiver {
            Some(Receiver::Object(ty)) => {
                let (rewritten, params) = self.parameterize_array_cells(ty, &recv_bindings);
                (Some(Receiver::Object(rewritten)), params)
            }
            other => (other, Box::default()),
        };
        let param_args_buf: Vec<Ty>;
        let args = if param_args_locs.is_empty() {
            args
        } else {
            param_args_buf = self.types.tuple_slice(param_inputs).to_vec();
            param_args_buf.as_slice()
        };
        let mut type_bindings = Vec::new();
        if !arguments.is_empty() {
            let bound = self.rewrite_array_cells(type_arguments, &args_bindings, &param_args_locs);
            let bound = self.rewrite_array_cells(bound, &recv_bindings, &param_recv_locs);
            type_bindings.push(TypeScope {
                declaration,
                arguments: bound,
            });
        }
        if let Some(class) = receiver.and_then(Receiver::class) {
            let instance = &self.class_insts[class];
            let declaration = GenericOwner::Class(instance.class);
            if !self.types.tuple_slice(instance.args).is_empty() {
                type_bindings.push(TypeScope {
                    declaration,
                    arguments: instance.args,
                });
            }
        }
        if let Some(owner) = capture_owner.instance() {
            type_bindings.extend_from_slice(&self.type_bindings[owner]);
        }
        let activation_slots = self.index.activation_slots(template);
        let mut local_slots = Vec::with_capacity(activation_slots);
        let fixed_count = view
            .params
            .iter()
            .position(|p| p.is_rest)
            .unwrap_or(view.params.len());
        for (p_idx, param) in view.params.iter().enumerate() {
            let local = self.index.param_local(param)?;
            let declared = self.index.locals.rows[local].declared;
            let declared = self.index.substitute(self.types, declared, &type_bindings);
            let bound_ty = if Some(param.id) == view.argc {
                argc
            } else if param.is_rest {
                let extra_args = args.get(fixed_count..).unwrap_or(&[]);
                if !extra_args.is_empty() {
                    let elem = extra_args.iter().fold(Ty::BOTTOM, |acc, &x| {
                        let norm = self.types.normalize_for_storage(self.ctx, self.decls, x);
                        self.types.join(acc, norm)
                    });
                    let elem = caller.map_or(elem, |reader| self.escaping_type(reader, elem));
                    if elem == Ty::DYNAMIC {
                        for &argument in extra_args {
                            self.make_dynamic(argument);
                        }
                    }
                    self.types.array(elem)
                } else if !self.types.is_open(declared) {
                    declared
                } else {
                    self.types.array(Ty::NEVER)
                }
            } else {
                let incoming = args.get(p_idx).copied().unwrap_or(Ty::VOID);
                let incoming = if self.index.locals.rows[local]
                    .flags
                    .intersects(LocalFlags::WRITTEN)
                {
                    self.types.widened(incoming)
                } else {
                    incoming
                };
                if incoming == Ty::OPEN || incoming == Ty::BOTTOM {
                    declared
                } else if self.types.widened(incoming) != incoming
                    || self.specialized_argument(incoming, Some(declared))
                {
                    incoming
                } else if param.default.is_some() {
                    if !self.types.is_open(declared) {
                        declared
                    } else {
                        let s = self.types.exclude_absences(incoming, Absence::Undefined);
                        if s == Ty::NEVER { Ty::BOTTOM } else { s }
                    }
                } else if !self.types.is_open(declared) && !self.types.annotates_function(declared)
                {
                    self.preserve_returned_array_cells(declared, incoming)
                } else {
                    incoming
                }
            };
            // A generic annotation takes its type arguments here; a closed one took its element
            // above, at every call.
            if let Some(&incoming) = args.get(p_idx).filter(|_| !param.is_rest) {
                self.constrain_array_element(incoming, declared);
            }
            local_slots.push(bound_ty);
            if let Some(cloc) = self.collapsed_locals[local] {
                self.write_loc(cloc, bound_ty);
            }
        }
        local_slots.resize(activation_slots, Ty::BOTTOM);

        let explicit_return = if invocation.boxed() && !view.is_async {
            Some(Ty::DYNAMIC)
        } else if view.explicit_return {
            let ret = self
                .index
                .substitute(self.types, view.result, &type_bindings);
            // A return annotation resolves like a parameter's, so a subclass of a built-in is
            // dynamic here too.
            let ret = self.instantiate_annotated_class(ret, 0, None)?;
            let ret = if self.types.kind(ret).nominal().is_some() {
                crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                    .structure(ret)
                    .filter(|&layout| layout == Ty::OPEN || self.types.annotates_function(layout))
                    .unwrap_or(ret)
            } else {
                ret
            };
            (!self.types.is_open(ret)).then_some(ret)
        } else {
            None
        };
        let return_loc = if view.is_async && explicit_return.is_none() {
            let inner_loc = self.facts.alloc(Ty::BOTTOM);
            let cell = self.types.cell(inner_loc, CellKind::Promise);
            self.facts.alloc(cell)
        } else {
            let initial = explicit_return.filter(|&ty| {
                view.body.is_empty()
                    || ((view.is_async || witness.is_some() || invocation.boxed())
                        && !self.types.annotates_function(ty))
            });
            let initial = initial.unwrap_or(Ty::BOTTOM);
            let initial = if let TyKind::Promise(value, _) = self.types.kind(initial) {
                self.types.promise_rejecting(value, Ty::BOTTOM)
            } else {
                initial
            };
            self.facts.alloc(initial)
        };

        let keep_original = first_instance && (witness.is_some() || is_monomorphic_plain);
        let emitted_func_id = if keep_original {
            view.func_id
        } else {
            let id = self.next_func_id;
            self.next_func_id = self.next_func_id.saturating_add(1);
            id
        };
        let emitted_name = if let Some(w) = witness.filter(|w| w.signature.is_none()) {
            w.name.clone()
        } else if !pliron::identifier::Identifier::is_valid(&view.name)
            || view.kind.is_class_member()
            || matches!(
                view.kind,
                TemplateKind::ClassConstructor(_) | TemplateKind::FieldInitializers(_)
            )
        {
            format!("{}{emitted_func_id}", self.hir.member_prefix)
        } else if template == TemplateId::INIT || keep_original {
            view.raw_name()
        } else {
            format!("{}_instance_{emitted_func_id}", view.raw_name())
        };
        let activation = self.facts.activation(local_slots);
        if invocation.boxed() {
            for loc in activation.locations().take(view.params.len()) {
                if self.facts[loc] == Ty::DYNAMIC {
                    self.facts.declare(loc, Ty::DYNAMIC);
                }
            }
        }
        let inst_id = self.instances.push(Instance {
            activation,
            is_witness: witness.is_some(),
            list_result,
            template,
            receiver: param_receiver,
            capture_owner,
            args: param_inputs,
            return_loc,
            reject_payload: None,
            throw_loc: self.facts.alloc(Ty::BOTTOM),
            partial_record_result: None,
            declared_result: explicit_return,
            caller,
            call_byte_offset,
            invocation,
            emitted_func_id,
            emitted_name,
        });
        self.record_instance_array_params(inst_id, param_args_locs, param_recv_locs);
        if let Some(caller) = caller {
            self.propagate_instance_arrays(caller, inst_id, &args_bindings, &recv_bindings);
        }
        self.type_bindings.push(type_bindings.into_boxed_slice());
        self.instance_index.insert(key, inst_id);
        self.inst_written.push(BitSet::default());
        let mut sites = InstanceSites::default();
        for &(site, kind, resolve_tid, reject_tid) in self.index.promises(template) {
            let resolution = SiteResolution::Promise {
                value_loc: self.facts.alloc(Ty::BOTTOM),
                settlers: [resolve_tid, reject_tid],
                plan: match kind {
                    crate::engine::boundary::PromiseSiteKind::New => PromisePlan::PendingExecutor,
                    crate::engine::boundary::PromiseSiteKind::Await => PromisePlan::AwaitValue,
                },
            };
            sites.0.push((
                site,
                SiteEntry {
                    resolution: Some(resolution),
                    ..SiteEntry::default()
                },
            ));
        }
        self.inst_sites.push(sites);
        self.generated_calls.push(GeneratedCalls::default());
        self.subscriptions.inputs.push(Vec::new());
        self.enqueue(inst_id);
        let result = caller.filter(|_| read_result).map_or(Ty::BOTTOM, |reader| {
            self.read_instance_result(reader, inst_id, &args_bindings, &recv_bindings)
        });
        Ok((inst_id, result))
    }

    pub(super) fn unify_params(
        &mut self,
        params: &[perry_hir::ir::Param],
        args: &[Ty],
        owner: GenericOwner,
        bindings: &mut [Ty],
        reader: Option<InstanceId>,
    ) -> Result<()> {
        for skip_open in [true, false] {
            for (index, param) in params.iter().enumerate() {
                // A rest parameter holds the array of the arguments from its position on.
                let arg_ty = match args.get(index..) {
                    Some(rest @ [_, ..]) if param.is_rest => {
                        let element = rest.iter().fold(Ty::NEVER, |element, &ty| {
                            let ty = self.types.widened(ty);
                            self.types.join(element, ty)
                        });
                        self.types.array(element)
                    }
                    Some([arg_ty, ..]) => *arg_ty,
                    _ => continue,
                };
                let cell_rejection = match self.types.kind(arg_ty) {
                    TyKind::Cell {
                        loc,
                        kind: CellKind::Promise,
                    } => Some(self.rejection_location(loc)),
                    _ => None,
                };
                let mut read = |loc| {
                    let (root, value) = self.facts.resolve(loc);
                    if let Some(reader) = reader {
                        self.subscriptions.read(reader, Fact::Storage(root));
                    }
                    (root, value)
                };
                // An array that holds nothing is TypeScript's `never[]`, which any other
                // argument outranks.
                let holds_nothing = match self.types.kind(arg_ty) {
                    TyKind::Cell { loc, kind } => kind.is_array() && read(loc).1 == Ty::NEVER,
                    _ => false,
                };
                if skip_open
                    && (holds_nothing
                        || self.types.is_open_with(arg_ty, &mut read, &self.dict_reads))
                {
                    continue;
                }
                let pat = self.index.locals.rows[self.index.param_local(param)?].declared;
                let pat = if matches!(self.types.kind(pat), TyKind::Generic { .. })
                    && matches!(self.types.kind(arg_ty), TyKind::Object { .. })
                {
                    // A pattern still contains the callee's free parameters. Keep them
                    // symbolic while expanding the declaration under its own bindings.
                    let pat = self
                        .types
                        .rewrite(pat, &mut |types, ty| match types.kind(ty) {
                            TyKind::TypeVar(name) => {
                                Some(types.named(self.ctx, name.get(self.ctx)))
                            }
                            _ => None,
                        });
                    shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                        .structure(pat)
                        .unwrap_or(pat)
                } else {
                    pat
                };
                let resolved_arg = match (self.types.kind(arg_ty), cell_rejection) {
                    (TyKind::Cell { loc, .. }, Some(rejected)) => {
                        let value = read(loc).1;
                        let reason = read(rejected).1;
                        self.types.promise_rejecting(
                            if value == Ty::BOTTOM { Ty::VOID } else { value },
                            reason,
                        )
                    }
                    _ => arg_ty,
                };
                self.types.unify(
                    pat,
                    resolved_arg,
                    &|name| self.index.type_slots.get(&(owner, name)).copied(),
                    &mut |loc| read(loc).1,
                    bindings,
                );
            }
        }
        Ok(())
    }

    fn budget_error(
        &self,
        template: TemplateId,
        next_args: &[Ty],
        caller: Option<InstanceId>,
        call_byte_offset: u32,
    ) -> Diagnostic {
        let view = self.index.view(template);
        let name = hir_compat::function_label(&view.name);
        let mut err = Diagnostic::unsupported(format!(
            "generic specialization limit of {INSTANCE_BUDGET} distinct argument lists reached for {name}"
        ));
        if let Some(caller_inst) = caller
            .map(|c| &self.instances[c])
            .filter(|i| i.template == template)
        {
            let prev_args = self.types.tuple_slice(caller_inst.args);
            for (idx, (&prev, &next)) in prev_args.iter().zip(next_args).enumerate() {
                if prev != next && self.types.contains_ty(next, prev) {
                    let param_name = view
                        .params
                        .get(idx)
                        .and_then(|p| first_type_var_name(&p.ty))
                        .or_else(|| view.type_params.get(idx).map(|tp| tp.name.as_str()))
                        .or_else(|| view.params.get(idx).map(|p| p.name.as_str()))
                        .unwrap_or("T");
                    err = err.with_note(format!("this recursive call grows type argument {param_name} by nesting its previous type"));
                    break;
                }
            }
        }
        self.hir.locations.annotate_call(err, call_byte_offset)
    }
}
