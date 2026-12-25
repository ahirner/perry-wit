//! Specialize function and class instances.
use super::*;
use crate::engine::types::ChildPairs;

impl<'h, 'a> Solver<'h, 'a> {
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
            TyKind::Array(_)
            | TyKind::Tuple(_)
            | TyKind::Object { .. }
            | TyKind::Promise(..)
            | TyKind::Union(_)
            | TyKind::Generic { .. } => self.try_map_children(ty, |s, child| {
                s.instantiate_annotated_class(child, byte_offset, caller)
            })?,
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
    }

    fn annotated_argument(
        &mut self,
        declared: Ty,
        value: Ty,
        caller: Option<InstanceId>,
    ) -> Option<Ty> {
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
            TyKind::Array(Ty::DYNAMIC) if value == declared => Some(declared),
            _ if value == Ty::DYNAMIC
                && builtins::dynamic_view(self.ctx, self.decls, self.types, declared) =>
            {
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
            let ty = *self.index.expressions.annotations.get(site)?;
            let owner = capture_owner.instance()?;
            Some(
                self.index
                    .substitute(self.types, ty, &self.type_bindings[owner]),
            )
        });
        let settle = if settle.is_some()
            && let (Some(&input), Some(reader)) = (args.first(), caller)
            && self.may_have_then(reader, input, call_byte_offset)?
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
            capture_owner.receiver(&self.instances)
        } else if let Some(Receiver::Object(ty)) = receiver
            && runtime
        {
            Some(Receiver::Object(self.runtime_argument(ty)))
        } else {
            receiver
        };
        let receiver = match receiver {
            Some(Receiver::Object(ty)) => {
                Some(Receiver::Object(self.facts.join_layouts(self.types, ty)))
            }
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
                if let TyKind::Func(identity) = self.types.kind(ty) {
                    self.capture_at_call(identity, caller, view.is_async);
                }
                let ty = if runtime {
                    self.runtime_argument(ty)
                } else {
                    ty
                };
                let value = self.facts.join_layouts(self.types, ty);
                if let Some(declared) = settle
                    && let Some(reader) = caller
                {
                    let actual = self.types.widened(value);
                    if self.types.is_promise_ty(actual) {
                        return self.promise_layout(reader, declared, actual);
                    }
                    return self.stored_layout(declared, actual);
                }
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
                match local {
                    Some(row)
                        if wide != value && row.flags.contains(LocalFlags::SWITCH_PARAMETER) =>
                    {
                        value
                    }
                    Some(row)
                        if self.types.fixes_layout(row.declared)
                            && !self.types.may_reference(wide) =>
                    {
                        self.stored_layout(row.declared, wide)
                    }
                    _ => wide,
                }
            })
            .collect();
        let args = widened.as_slice();
        let inputs = self.types.tuple(args);
        let args_key = self.argument_key(inputs, caller);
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
            argc,
            invocation,
        );
        if let Some(&id) = self.instance_index.get(&key) {
            self.connect_inputs(inputs, self.instances[id].args);
            if let Some(scope) = self.type_bindings[id].first()
                && scope.declaration == declaration
            {
                self.connect_inputs(type_arguments, scope.arguments);
            }
            if let (Some(Receiver::Object(actual)), Some(Receiver::Object(original))) =
                (receiver, self.instances[id].receiver)
            {
                self.connect_inputs(actual, original);
            }
            self.instances[id].is_witness |= witness.is_some();
            if caller.is_none() && !std::mem::replace(&mut self.instances[id].hosted, true) {
                self.enqueue(id);
            }
            return Ok(id);
        }

        if let Some(index) = self.growing_argument(template, args_key, caller) {
            let mut args = req.args.to_vec();
            args[index] = self.settled_argument(template, index, args[index]);
            return self.request_instance(InstanceReq { args: &args, ..req });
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
                if view.class_capture(p_idx).is_some() && self.array_annotation(declared) {
                    Ty::DYNAMIC
                } else if self.fixes_slot(declared) {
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
                let incoming = if self.index.locals.rows[local].reassigned() {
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
                && supplied.is_none_or(|ty| self.types.may_be_undefined(ty))
            {
                self.types.with_absences(bound_ty, Absence::Undefined)
            } else {
                bound_ty
            };
            let bound_ty = if param.is_rest
                && !self.types.fixes_layout(declared)
                && let TyKind::Array(element) = self.types.kind(bound_ty)
            {
                self.types.cell(self.facts.alloc(element), CellKind::Array)
            } else if invocation.boxed() || param.is_rest {
                self.declaration_layout(bound_ty)
            } else {
                bound_ty
            };
            self.annotate_lists(declared, bound_ty);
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
        let promised = |ty| matches!(self.types.kind(ty), TyKind::Promise(..));
        let return_loc =
            if view.is_async && !view.body.is_empty() && explicit_return.is_none_or(promised) {
                let inner_loc = self.facts.alloc(Ty::BOTTOM);
                let cell = self.types.cell(inner_loc, CellKind::Promise);
                self.facts.alloc(cell)
            } else {
                let initial = explicit_return.filter(|&ty| {
                    view.body.is_empty() || invocation.boxed() && !self.types.annotates_function(ty)
                });
                let initial = initial.unwrap_or(Ty::BOTTOM);
                let initial = if let TyKind::Promise(value, _) = self.types.kind(initial) {
                    self.types.promise_rejecting(value, Ty::BOTTOM)
                } else {
                    initial
                };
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
        let activation = self.facts.alloc_locations(local_slots.into_iter());
        let inst_id = self.instances.push(Instance {
            activation,
            is_witness: witness.is_some(),
            hosted: caller.is_none(),
            template,
            receiver: param_receiver,
            capture_owner,
            args: param_inputs,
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
        self.type_bindings.push(type_bindings.into_boxed_slice());
        self.instance_index.insert(key, inst_id);
        self.inst_sites.push(InstanceSites::default());
        self.generated_calls.register_body();
        self.facts.origins.scopes.push(Default::default());
        self.enqueue(inst_id);
        Ok(inst_id)
    }

    /// The argument of a recursive call that contains the argument of the calling instance.
    fn growing_argument(
        &mut self,
        template: TemplateId,
        next: ArgumentKey,
        caller: Option<InstanceId>,
    ) -> Option<usize> {
        let earlier = std::iter::successors(caller, |&id| self.instances[id].caller)
            .find(|&id| self.instances[id].template == template)?;
        let previous = self.argument_key(self.instances[earlier].args, None);
        let [previous, next] = [previous, next].map(|key| self.types.tuple_slice(key.0));
        (previous.iter().zip(next)).position(|(&previous, &next)| {
            previous != next
                && self.types.may_reference(previous)
                && self.types.contains_ty(next, previous)
        })
    }

    fn settled_argument(&mut self, template: TemplateId, index: usize, value: Ty) -> Ty {
        let declared = (self.index.view(template).params.get(index))
            .and_then(|param| self.index.locals.row(param.id))
            .map_or(Ty::OPEN, |local| local.declared);
        if let Some(loc) = self.types.record_layout(value)
            && let Some(shared) = self.record_location(declared)
        {
            let [layout, own] = [shared, loc].map(|loc| self.types.kind(self.facts.resolve(loc).1));
            if self.types.describe_one_object(layout, own)
                && self.facts.can_share_locations(self.types, shared, loc)
            {
                self.facts.merge_layouts(self.types, shared, loc);
                self.box_members(shared);
                return declared;
            }
        }
        self.make_dynamic(value);
        Ty::DYNAMIC
    }
}
