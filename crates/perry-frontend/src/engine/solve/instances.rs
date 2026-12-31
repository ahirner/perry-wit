//! Specialize function and class instances.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn declared_arguments(&mut self, template: TemplateId) -> Result<Vec<Ty>> {
        let view = self.index.view(template);
        let mut arguments: Vec<(&'h str, Ty)> = Vec::new();
        for parameter in view.type_params {
            let bound = (parameter.constraint.as_deref()).or(parameter.default.as_deref());
            let bound = bound.map_or(Ty::OPEN, |ty| {
                self.written_in(&arguments.as_slice().into(), ty)
            });
            arguments.push((&parameter.name, bound));
        }
        let arguments = arguments.into();
        (view.params.iter())
            .map(|param| Ok(self.declared_in(&arguments, self.index.param_local(param)?)))
            .collect()
    }

    pub(super) fn regex_annotation(&self, ty: Ty) -> bool {
        matches!(self.types.kind(ty), TyKind::Regex(_))
    }

    fn annotated_argument(&mut self, declared: Ty, value: Ty, inferred: bool) -> Option<Ty> {
        match self.types.kind(declared) {
            TyKind::Dynamic if !inferred => {
                if value != Ty::BOTTOM {
                    self.make_dynamic(value);
                }
                Some(declared)
            }
            _ if value == Ty::DYNAMIC && self.types.kind(declared).dynamic_view().is_some() => {
                Some(declared)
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

    pub(super) fn request_call(&mut self, req: InstanceReq<'_>) -> Result<(InstanceId, Ty)> {
        let caller = req.caller;
        let target = self.request_instance(req)?;
        let result = match caller {
            Some(reader) => self.read_slot(reader, self.instances[target].return_loc),
            None => Ty::BOTTOM,
        };
        Ok((target, result))
    }

    pub(super) fn request_instance(&mut self, req: InstanceReq<'_>) -> Result<InstanceId> {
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
        let settle = view.kind.resolve_site().and_then(|site| {
            let ty = self.index.expressions.promise_argument(site)?;
            let ty = self.written(capture_owner.instance()?, ty);
            Some(self.types.dynamic_any(ty))
        });
        let settle = if settle.is_some()
            && let (Some(&input), Some(reader)) = (args.first(), caller)
            && self.may_have_then(reader, input)?
        {
            None
        } else {
            settle
        };
        let args = if matches!(view.kind, TemplateKind::Settler { .. }) {
            &args[..args.len().min(view.input_arity())]
        } else {
            args
        };
        let receiver = if view.captures_this {
            captured_receiver(capture_owner, &self.instances)
        } else if let Some(Receiver::Object(ty)) = receiver
            && runtime
        {
            Some(Receiver::Object(self.runtime_argument(ty)))
        } else {
            receiver
        };
        let receiver = match receiver {
            Some(Receiver::Object(ty)) => Some(Receiver::Object(self.types.canonical(ty))),
            _ => receiver,
        };
        let argc = match view.arguments {
            Some(ArgumentsUse::Count(_)) => {
                given.map_or(Ty::NUMBER, |n| self.types.number_literal(n as f64))
            }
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
        let mut outer = receiver
            .and_then(Receiver::class)
            .map_or_else(Vec::new, |class| self.class_arguments(class));
        if let Some(owner) = capture_owner.instance() {
            outer.extend_from_slice(&self.type_bindings[owner]);
        }
        let mut dynamic: Vec<_> = (view.type_params.iter())
            .map(|p| (p.name.as_str(), Ty::DYNAMIC))
            .collect();
        dynamic.extend_from_slice(&outer);
        let dynamic: declared::Arguments<'h> = dynamic.into();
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
                            self.make_dynamic(ty);
                            return Ty::DYNAMIC;
                        }
                        ParameterUse::Typed => {}
                    }
                }
                if let Some(Layout::Function(Callee::Body(identity))) = self.types.layout(ty) {
                    self.capture_at_call(identity, caller, view.is_async);
                }
                let ty = if runtime {
                    self.runtime_argument(ty)
                } else {
                    ty
                };
                let value = self.types.canonical(ty);
                if let Some(declared) = settle {
                    let actual = self.types.widened(value);
                    return if self.types.is_promise_ty(actual) {
                        actual
                    } else {
                        self.stored_layout(declared, actual)
                    };
                }
                let wide = self.types.widened(value);
                let Some(param) = view.params.get(i).filter(|param| !param.is_rest) else {
                    return wide;
                };
                let Some(local) = index.local_idx(param.id) else {
                    return wide;
                };
                let declared = self.declared_in(&dynamic, local);
                let inferred = hir_compat::mentions(&param.ty, view.type_params);
                if let Some(declared) = self.annotated_argument(declared, value, inferred) {
                    return declared;
                }
                let flags = index.local(local).flags;
                if wide != value && flags.contains(LocalFlags::SWITCH_PARAMETER) {
                    value
                } else if !inferred
                    && self.types.fixes_layout(declared)
                    && !self.types.may_reference(wide)
                {
                    self.stored_layout(declared, wide)
                } else {
                    wide
                }
            })
            .collect();
        let args = widened.as_slice();
        let inputs = self.types.tuple(args);
        let args_key = self.argument_key(inputs);
        if let Some(args) = self.recursive_arguments(template, (args_key, req.args), caller) {
            return self.request_instance(InstanceReq { args: &args, ..req });
        }
        let receiver_key = receiver.map(|receiver| match receiver {
            Receiver::Object(ty) => Receiver::Object(self.argument_key(ty)),
            Receiver::Class(class) => Receiver::Class(class),
        });
        let mut arguments = vec![Ty::OPEN; view.type_params.len()];
        for (slot, &ty) in arguments.iter_mut().zip(explicit_type_args) {
            if !self.types.is_open(ty) {
                *slot = ty;
            }
        }
        if arguments.contains(&Ty::OPEN) {
            self.unify_params(view, args, (view.type_params, &outer), &mut arguments);
        }
        // An argument the call does not infer takes the parameter's default, as TypeScript
        // does; a witness, which has no call, also takes its constraint.
        let mut type_bindings: Vec<(&'h str, Ty)> =
            Vec::with_capacity(arguments.len() + outer.len());
        for (slot, parameter) in arguments.iter_mut().zip(view.type_params) {
            let fallback = match witness {
                Some(_) => (parameter.constraint.as_deref()).or(parameter.default.as_deref()),
                None => parameter.default.as_deref(),
            };
            if *slot == Ty::OPEN
                && let Some(default) = fallback
            {
                *slot = self.written_in(&type_bindings.as_slice().into(), default);
            }
            type_bindings.push((&parameter.name, *slot));
        }
        type_bindings.extend(outer);
        let type_bindings: declared::Arguments<'h> = type_bindings.into();
        let type_arguments = self.types.tuple(&arguments);
        let type_arguments_key = self.argument_key(type_arguments);
        let mut key: InstanceKey = (
            template,
            receiver_key,
            self.capture_key(capture_owner),
            args_key,
            type_arguments_key,
            argc,
            invocation,
        );
        if self.template_counts[template] >= SEPARATE_INSTANCES
            && !self.instance_index.contains_key(&key)
        {
            if let Some(Receiver::Object(ty)) = receiver {
                key.1 = Some(Receiver::Object(self.shared_key(ty)));
            }
            key.3 = self.shared_key(inputs);
        }
        if let Some(&id) = self.instance_index.get(&key) {
            self.types.connect(inputs, self.instances[id].args);
            for (&argument, (_, bound)) in arguments.iter().zip(&*self.type_bindings[id].clone()) {
                self.types.connect(argument, *bound);
            }
            if let (Some(Receiver::Object(actual)), Some(Receiver::Object(original))) =
                (receiver, self.instances[id].receiver)
            {
                self.types.connect(actual, original);
            }
            if witness.is_some() && !std::mem::replace(&mut self.instances[id].is_witness, true) {
                self.enqueue(id);
            }
            if caller.is_none() {
                self.detach(id);
            }
            return Ok(id);
        }

        if self.template_counts[template] >= INSTANCE_BUDGET {
            self.refresh_reachability();
            if self.template_counts[template] >= INSTANCE_BUDGET {
                let name = hir_compat::function_label(&view.name);
                let err = Diagnostic::unsupported(format!(
                    "generic specialization limit of {INSTANCE_BUDGET} distinct argument lists reached for {name}"
                ));
                return Err(self.hir.locations.annotate_call(err, call_byte_offset));
            }
        }
        bump_count(&mut self.template_counts, template);

        let mut local_slots = vec![Ty::BOTTOM; self.index.activation_slots(template)];
        for (p_idx, param) in view.params.iter().enumerate() {
            let local = self.index.param_local(param)?;
            let declared = self.declared_in(&type_bindings, local);
            let supplied = self.types.tuple_slice(inputs).get(p_idx).copied();
            let bound_ty = if param.arguments_object.is_some() {
                argc
            } else if matches!(view.kind, TemplateKind::ClassConstructor(_)) {
                // The receiver supplies type arguments. Each construction writes its values
                // into the same parameter slots and the same rest element cell.
                if view.class_capture(p_idx).is_some() {
                    Ty::DYNAMIC
                } else if self.fixes_slot(declared) {
                    declared
                } else if param.is_rest {
                    self.types.allocate(Layout::Array(Ty::NEVER), Ty::OPEN)
                } else {
                    Ty::BOTTOM
                }
            } else if param.is_rest {
                if supplied.is_some()
                    && let Some(Layout::Tuple(items)) = self.types.layout(inputs)
                {
                    let extra_args = self.types.items(items).skip(p_idx);
                    let elem = extra_args.clone().fold(Ty::BOTTOM, |acc, id| {
                        let norm = self.types.normalize_for_storage(self.types[id]);
                        self.types.join(acc, norm)
                    });
                    self.share_slot(elem);
                    if elem == Ty::DYNAMIC {
                        for id in extra_args {
                            self.make_dynamic(self.types[id]);
                        }
                    }
                    self.types.array(elem)
                } else if self.types.fixes_layout(declared) {
                    declared
                } else {
                    self.types.array(Ty::NEVER)
                }
            } else {
                let incoming = supplied.unwrap_or(Ty::VOID);
                let incoming = if self.index.local(local).reassigned() {
                    self.types.widened(incoming)
                } else {
                    incoming
                };
                if incoming == Ty::OPEN || incoming == Ty::BOTTOM {
                    declared
                } else if self.types.widened(incoming) != incoming {
                    incoming
                } else {
                    self.stored_layout(declared, incoming)
                }
            };
            let bound_ty = if param.default.is_some()
                && supplied.is_none_or(|ty| self.types.may_be_absent(ty, Absence::Undefined))
            {
                self.types.with_absences(bound_ty, Absence::Undefined)
            } else {
                bound_ty
            };
            let bound_ty = if param.is_rest
                && !self.types.fixes_layout(declared)
                && let Some(Layout::Array(element)) = self.types.layout(bound_ty)
            {
                self.types.allocate(Layout::Array(element), Ty::OPEN)
            } else {
                self.realize(Ty::BOTTOM, bound_ty)
            };
            self.annotate_lists(declared, bound_ty);
            if !self.index.local(local).address.initialize(
                template,
                p_idx,
                &mut local_slots,
                bound_ty,
            ) {
                return Err(perry_wit_diagnostics::internal!(
                    "invalid slot for parameter {}",
                    param.name
                ));
            }
            if let Some(cloc) = self.collapsed_locals[local] {
                self.write_loc(cloc, bound_ty);
            }
        }

        let explicit_return = if invocation.boxed() && !view.is_async {
            Some(Ty::DYNAMIC)
        } else if view.explicit_return {
            let ret = self.written_in(&type_bindings, view.result);
            (!self.types.is_open(ret)).then_some(ret)
        } else {
            None
        };
        let promised = |ty| matches!(self.types.layout(ty), Some(Layout::Promise(..)));
        let return_loc =
            if view.is_async && !view.body.is_empty() && explicit_return.is_none_or(promised) {
                let promise = Layout::Promise(Ty::BOTTOM, Ty::BOTTOM);
                let promise = self.types.allocate(promise, Ty::OPEN);
                self.facts.alloc(promise)
            } else {
                let initial = explicit_return.filter(|&ty| {
                    view.body.is_empty() || invocation.boxed() && !self.types.annotates_function(ty)
                });
                let initial = initial.unwrap_or(Ty::BOTTOM);
                let initial = if let Some(Layout::Promise(value, _)) = self.types.layout(initial) {
                    self.types.promise_rejecting(value, Ty::BOTTOM)
                } else {
                    initial
                };
                let initial = self.realize(Ty::BOTTOM, initial);
                self.facts.alloc(initial)
            };

        let original = (witness.is_some() || matches!(view.kind, TemplateKind::Function))
            .then_some(view.func_id);
        let emitted_func_id = self.function_ids.assign(original)?;
        let emitted_name = if let Some(Export::Source(name)) = witness {
            name.to_owned()
        } else if !pliron::identifier::Identifier::is_valid(&view.name)
            || view.kind.is_class_member()
            || view.kind.constructs_instance()
        {
            format!("{}{emitted_func_id}", self.hir.member_prefix)
        } else if template == TemplateId::INIT || emitted_func_id == view.func_id {
            view.raw_name()
        } else {
            format!("{}_instance_{emitted_func_id}", view.raw_name())
        };
        let activation = self.facts.values.append_locations(local_slots);
        let inst_id = self.instances.push(Instance {
            activation,
            is_witness: witness.is_some(),
            detached: false,
            template,
            receiver,
            capture_owner,
            args: inputs,
            return_loc,
            throw_loc: self.facts.alloc(Ty::BOTTOM),
            partial_record_result: None,
            declared_result: explicit_return,
            caller,
            call_byte_offset,
            invocation,
            emitted_func_id,
            emitted_name,
        });
        self.type_bindings.push(type_bindings);
        self.instance_index.insert(key, inst_id);
        self.inst_sites.push(InstanceSites::default());
        self.generated_calls.register_body();
        self.effects.register();
        if caller.is_none() {
            self.detach(inst_id);
        }
        self.enqueue(inst_id);
        Ok(inst_id)
    }

    fn recursive_arguments(
        &mut self,
        template: TemplateId,
        (next, args): (ArgumentKey, &[Ty]),
        caller: Option<InstanceId>,
    ) -> Option<Vec<Ty>> {
        let replaced = |at: usize, value: Ty| {
            let kept = args.iter().enumerate();
            kept.map(|(i, &arg)| if i == at { value } else { arg })
                .collect()
        };
        let outer: Vec<_> = std::iter::successors(caller, |&id| self.instances[id].caller)
            .filter(|&id| self.instances[id].template == template)
            .map(|id| self.instances[id].args)
            .collect();
        let next = self.types.tuple_slice(next.0).to_vec();
        let mut growing = None;
        for inputs in outer {
            let previous = self.argument_key(inputs);
            let previous = self.types.tuple_slice(previous.0).to_vec();
            let given = self.types.tuple_slice(inputs).to_vec();
            let pairs = previous.iter().zip(&next).zip(given.iter().zip(args));
            for (index, ((&previous, &next), (&outer, &arg))) in pairs.enumerate() {
                if previous == next || !self.types.may_reference(previous) {
                    continue;
                }
                let grows = self.types.contains_ty(next, previous);
                if !grows && !self.types.names_new_object(next) {
                    continue;
                }
                if self.types.connect(outer, arg) {
                    return Some(replaced(index, self.types.canonical(arg)));
                }
                if grows {
                    growing.get_or_insert((index, arg));
                }
            }
        }
        let (index, arg) = growing?;
        self.make_dynamic(arg);
        Some(replaced(index, Ty::DYNAMIC))
    }
}
