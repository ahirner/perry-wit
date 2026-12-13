//! Specialize function and class instances.
use super::*;
use crate::engine::types::ChildPairs;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn defaulted_argument(&mut self, incoming: Ty) -> Ty {
        let value = self.types.exclude_absences(incoming, Absence::Undefined);
        if value == Ty::NEVER {
            Ty::BOTTOM
        } else {
            value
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
        let mut pairs = ChildPairs::fields(wanted, fields);
        let mut props = Vec::with_capacity(self.types.object_slice(wanted).len());
        while let Some((mut prop, value)) = pairs.next_left(self.types) {
            if self.types.annotates_function(prop.ty) {
                prop.ty = match value {
                    Some(value) => self.callable_layout(prop.ty, value.ty)?,
                    None if prop.optional => Ty::VOID,
                    None => {
                        return Err(diag!(
                            codes::MISSING_REQUIRED_FIELD,
                            "missing required record field '{}'",
                            self.types.name_str(prop.name)
                        ));
                    }
                };
            }
            props.push(prop);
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
            TyKind::Object { index: None, .. }
            | TyKind::ClassInst(_)
            | TyKind::Generic { .. }
            | TyKind::Union(_)
                if declared.is_some_and(|d| self.identity_view(d, ty)) =>
            {
                true
            }
            TyKind::ClassConstructor(_) | TyKind::Func(_) => true,
            TyKind::Promise(_, reason) if reason != Ty::BOXED_REASON => true,
            TyKind::Array(seed) => {
                let actual = self
                    .types
                    .tracked_array(ty)
                    .map_or(seed, |loc| self.facts[loc]);
                declared.is_some_and(|annotation| {
                    matches!(self.types.kind(annotation),
                        TyKind::Array(expected) if actual != expected
                            && self.facts.can_share_elements(self.types, actual, expected)
                            && self.types.accepts(actual, expected)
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
                self.collection_kind(element).is_some()
                    || self
                        .index
                        .hierarchy_annotation(self.decls, self.types.kind(ty))
            }),
            TyKind::Regex(_) => {
                declared.is_none_or(|d| self.types.is_open(d) || self.regex_annotation(d))
            }
            _ => self.types.has_tracked_array(ty) && self.types.contains_func(ty),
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
            if self.types.fixes_layout(declared) {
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
        let argc = match view.arguments {
            Some(ArgumentsUse::Count(_))
                if invocation == Invocation::VariableArity || invocation.boxed() =>
            {
                Ty::NUMBER
            }
            Some(ArgumentsUse::Count(_)) => self.types.number_literal(given as f64),
            Some(ArgumentsUse::Object(_)) => {
                self.require_shared(Runtime::ArgumentObject)?;
                for &ty in args {
                    self.make_dynamic(ty);
                }
                Ty::DYNAMIC
            }
            None => Ty::VOID,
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
                    && declared.is_some_and(|ty| self.types.fixes_layout(ty))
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
            let mut declared = self.declared_arguments(template)?;
            for (slot, &actual) in declared.iter_mut().zip(args) {
                *slot = self.declared_storage(caller, *slot, actual);
            }
            canonical_buf = declared;
            canonical_buf.as_slice()
        } else {
            args
        };
        let is_promise_handle = matches!(
            view.kind,
            TemplateKind::PromiseResolve(_) | TemplateKind::PromiseReject(_)
        );
        let args = match args {
            [first, ..] if is_promise_handle => std::slice::from_ref(first),
            _ => args,
        };
        let inputs = self.types.tuple(args);
        let args_key = self.argument_key(inputs, caller);
        let list_result = if self.index.returns_empty_list.contains(template.index())
            && !view.explicit_return
        {
            let result = match witness {
                Some(Export::Wit(result)) => result,
                Some(Export::Source(_)) => None,
                None => self.list_exports.get(&template).copied().flatten(),
            };
            caller
                .and_then(|id| self.instances.get(id))
                .filter(|i| i.template == template)
                .and_then(|i| i.list_result)
                .or_else(|| result.filter(|&ty| matches!(self.types.kind(ty), TyKind::Array(_))))
        } else {
            None
        };
        let receiver_key = receiver.map(|receiver| match receiver {
            Receiver::Object(ty) => Receiver::Object(self.argument_key(ty, caller)),
            Receiver::Class(class) => Receiver::Class(class),
        });
        let declaration = GenericOwner::Function(template);
        let mut arguments = vec![Ty::OPEN; view.type_params.len()];
        for (slot, &ty) in arguments.iter_mut().zip(explicit_type_args) {
            if !self.types.is_open(ty) {
                *slot = ty;
            }
        }
        if arguments.contains(&Ty::OPEN) {
            self.unify_params(view, args, declaration, &mut arguments, caller)?;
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
        let type_arguments_key = self.argument_key(type_arguments, caller);
        let key: InstanceKey = (
            template,
            receiver_key,
            self.capture_key(capture_owner, caller, &mut Vec::new()),
            args_key,
            type_arguments_key,
            list_result,
            argc,
            invocation,
        );
        if let Some(&id) = self.instance_index.get(&key) {
            self.require_layout(inputs, self.instances[id].args);
            if let Some(scope) = self.type_bindings[id].first()
                && scope.declaration == declaration
            {
                self.require_layout(type_arguments, scope.arguments);
            }
            if let (Some(Receiver::Object(actual)), Some(Receiver::Object(original))) =
                (receiver, self.instances[id].receiver)
            {
                self.require_layout(actual, original);
            }
            self.instances[id].is_witness |= witness.is_some();
            if self.inst_superseded.remove(id.index()) {
                bump_count(&mut self.template_counts, template);
                self.enqueue(id);
            }
            let result = caller.filter(|_| read_result).map_or(Ty::BOTTOM, |reader| {
                self.read_loc(self.instances[id].return_loc, reader)
            });
            return Ok((id, result));
        }

        if self.template_counts[template] >= INSTANCE_BUDGET {
            self.prune_unreachable();
            if self.template_counts[template] >= INSTANCE_BUDGET {
                return Err(self.budget_error(template, args_key, caller, call_byte_offset));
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
        let param_inputs = self.formal_layout(inputs, caller);
        let param_receiver = receiver.map(|receiver| match receiver {
            Receiver::Object(ty) => Receiver::Object(self.formal_layout(ty, caller)),
            Receiver::Class(class) => Receiver::Class(class),
        });
        let mut type_bindings = Vec::new();
        if !arguments.is_empty() {
            type_bindings.push(TypeScope {
                declaration,
                arguments: self.formal_layout(type_arguments, caller),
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
        for (p_idx, param) in view.params.iter().enumerate() {
            let local = self.index.param_local(param)?;
            let declared = self.index.locals.rows[local].declared;
            let declared = self.index.substitute(self.types, declared, &type_bindings);
            let supplied = self.types.tuple_slice(param_inputs).get(p_idx).copied();
            let bound_ty = if param.arguments_object.is_some() {
                argc
            } else if matches!(view.kind, TemplateKind::ClassConstructor(_)) {
                // The receiver supplies type arguments. Each construction writes its values
                // into the same parameter slots and the same rest element cell.
                if self.types.fixes_layout(declared)
                    && (!param.is_rest || matches!(self.types.kind(declared), TyKind::Array(_)))
                {
                    declared
                } else if param.is_rest {
                    self.types
                        .cell(self.facts.alloc(Ty::NEVER), CellKind::Array)
                } else if view.class_capture(p_idx).is_some() {
                    // The class environment supplies captures, including those after a rest.
                    Ty::DYNAMIC
                } else {
                    Ty::BOTTOM
                }
            } else if param.is_rest {
                if supplied.is_some()
                    && let TyKind::Tuple(items) = self.types.kind(param_inputs)
                {
                    let extra_args = self.types.items(items).skip(p_idx);
                    let elem = extra_args.clone().fold(Ty::BOTTOM, |acc, id| {
                        let norm =
                            self.types
                                .normalize_for_storage(self.ctx, self.decls, self.types[id]);
                        self.types.join(acc, norm)
                    });
                    let elem = caller.map_or(elem, |reader| self.escaping_type(reader, elem));
                    if elem == Ty::DYNAMIC {
                        for id in extra_args {
                            self.make_dynamic(self.types[id]);
                        }
                    }
                    self.types.array(elem)
                } else if !self.types.is_open(declared) {
                    declared
                } else {
                    self.types.array(Ty::NEVER)
                }
            } else {
                let incoming = supplied.unwrap_or(Ty::VOID);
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
                        self.defaulted_argument(incoming)
                    }
                } else if self.types.fixes_layout(declared) {
                    self.declared_storage(caller, declared, incoming)
                } else {
                    incoming
                }
            };
            // A generic annotation takes its type arguments here; a closed one took its element
            // above, at every call.
            if let Some(incoming) = supplied.filter(|_| !param.is_rest) {
                self.constrain_array_element(incoming, declared);
            }
            let bound_ty = if invocation.boxed() || param.is_rest {
                self.declaration_layout(bound_ty)
            } else {
                bound_ty
            };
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
                    || ((witness.is_some() || invocation.boxed())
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
            crate::engine::fresh_func_id(&mut self.last_func_id)?
        };
        let emitted_name = if let Some(Export::Source(name)) = witness {
            name.to_owned()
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
        let activation = self.facts.alloc_locations(local_slots.into_iter());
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
        self.type_bindings.push(type_bindings.into_boxed_slice());
        self.instance_index.insert(key, inst_id);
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
        self.facts.origins.scopes.push(Default::default());
        self.enqueue(inst_id);
        let result = caller.filter(|_| read_result).map_or(Ty::BOTTOM, |reader| {
            self.read_loc(self.instances[inst_id].return_loc, reader)
        });
        Ok((inst_id, result))
    }

    fn budget_error(
        &mut self,
        template: TemplateId,
        next_args: ArgumentKey,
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
            let prev = self.argument_key(caller_inst.args, None);
            let prev_args = self.types.tuple_slice(prev.0);
            let next_args = self.types.tuple_slice(next_args.0);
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
