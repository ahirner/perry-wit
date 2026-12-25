//! Method call resolution on classes, resources, function properties, and built-ins.
use super::*;
impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn member_function(
        &self,
        receiver: Ty,
        key: BuiltinKey,
    ) -> Result<Option<TemplateId>> {
        self.types
            .common(receiver, |kind| {
                crate::engine::boundary::script_member(self.prototypes(kind), key)
            })
            .map(|function| self.index.runtime_template(function))
            .transpose()
    }

    /// A call of the `builtins.ts` function `template`, as a method of a value of type
    /// `receiver` if any, specialized to the receiver and argument types as a source call is.
    pub(super) fn member_call(
        &mut self,
        inst_id: InstanceId,
        site: &'h Expr,
        template: TemplateId,
        receiver: Option<Ty>,
        inputs: (Vec<Ty>, Option<usize>),
    ) -> Result<Ty> {
        if inputs.0.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let (target, ret) = self.request_member(inst_id, site, template, receiver, inputs)?;
        let call_target = FunctionTarget::Direct(target).call(receiver.is_some());
        self.record_site(inst_id, site, SiteResolution::Call(call_target));
        Ok(ret)
    }

    /// Give the arguments that a call of `template` stores in the collection `receiver` the
    /// storage of its entries.
    fn place_entries(
        &mut self,
        inst: InstanceId,
        template: TemplateId,
        receiver: Ty,
        inputs: &mut [Ty],
    ) {
        let (Some(call), Some(kind), TyKind::Generic { args, .. }) = (
            self.index.view(template).property_call,
            self.collection_kind(receiver),
            self.types.kind(receiver),
        ) else {
            return;
        };
        let Some(entry) = kind.entry(self.types.ty_slice(args)) else {
            return;
        };
        for (position, input) in inputs.iter_mut().enumerate() {
            if call.write_slot(position).is_some()
                && let Some(entry) = entry.key_value().get(position).copied()
                && self.types.has_layout(*input)
            {
                let place = Placement::Entry {
                    inferred: self.types.has_layout(entry),
                };
                if place.declares() {
                    *input = self.placed_storage(place, inst, entry, *input, None);
                }
            }
        }
    }

    pub(super) fn request_member(
        &mut self,
        inst_id: InstanceId,
        site: &'h Expr,
        template: TemplateId,
        receiver: Option<Ty>,
        inputs: (Vec<Ty>, Option<usize>),
    ) -> Result<(InstanceId, Ty)> {
        let view = self.index.view(template);
        let (args, given) = self.call_parameters(inst_id, view, inputs);
        self.request_call(InstanceReq {
            invocation: Invocation::Member,
            ..InstanceReq::new(template, view.accepted_inputs(&args), Some(inst_id))
                .given(given)
                .receiver(receiver.map(|ty| Receiver::Object(self.types.widened(ty))))
                .at(site.byte_offset().unwrap_or(0))
        })
    }

    /// The array of the elements of the tuple `expr` of type `ty`, which lowering copies the
    /// tuple into where code reads it as one; another value reads as it is.
    pub(super) fn tuple_elements(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) -> Ty {
        let (present, absences) = self.types.strip_nullish(ty);
        let TyKind::Tuple(span) = self.types.kind(present) else {
            return ty;
        };
        let element = self.types.union_span(span);
        let array = self.types.array(element);
        let array = self.types.with_absences(array, absences);
        let conversion = ValueCoercion::Elements(array);
        self.record_conversion(inst, expr, conversion);
        array
    }

    /// `f.call(receiver, ...args)` and `f.apply(receiver, args)` call the known functions `f`
    /// with `receiver`, as a call of `f` would.
    fn eval_forwarded_call(
        &mut self,
        s: &mut EvalState,
        call: SourceCall<'h>,
        function: &'h Expr,
        callee: Ty,
        apply: bool,
    ) -> Result<Ty> {
        let method = if apply { "apply" } else { "call" };
        let Some(
            forwarded @ SourceCall {
                callee: crate::source::Callee::Apply { receiver, .. },
                args,
                ..
            },
        ) = call.forwarded(apply)
        else {
            return self.eval_dynamic_method(s, call, function, callee, method);
        };
        let receiver = match receiver {
            Some(expr) => self.eval_expr(s, expr)?,
            None => Ty::VOID,
        };
        let mut non_sequence_apply = false;
        let mut inputs = (Vec::new(), None);
        for (expr, mode) in args.inputs() {
            let ty = self.push_input(s, &mut inputs, expr, mode, None)?;
            if mode != ArgumentMode::Single
                && (matches!(expr, Expr::IndexGet { .. })
                    || self.types.strip_nullish(ty).1.is_some()
                    || (self.types.instance_test(self.ctx, ty, "Array") != Some(true)
                        && !matches!(self.types.kind(ty), TyKind::Tuple(_))))
            {
                non_sequence_apply = true;
            }
        }
        if non_sequence_apply {
            return self.eval_dynamic_method(s, call, function, callee, method);
        }
        let (inputs, spread) = inputs;
        let origin = calls::CallOrigin::Source(forwarded, spread);
        let (result, target) =
            self.resolve_invocation(s, callee, Some(receiver), &inputs, origin)?;
        // Without a function or an argument value the call never runs, as a call of `undefined`.
        let unreached = callee == Ty::BOTTOM || inputs.contains(&Ty::BOTTOM);
        if let Some(target) = target.or(unreached.then_some(CallTarget::ThrowTypeError)) {
            self.record_site(s.inst, call.site, SiteResolution::Forward { target, apply });
        }
        Ok(result)
    }

    fn eval_dynamic_method(
        &mut self,
        s: &mut EvalState,
        call: SourceCall<'h>,
        object: &'h Expr,
        obj_ty: Ty,
        name: &str,
    ) -> Result<Ty> {
        self.clear_site(s.inst, call.site);
        if let crate::source::Callee::Value(member) = call.callee {
            self.dynamic_property_plan(s.inst, member, Homes::ALL, name)?;
        }
        self.make_dynamic(obj_ty);
        self.record_coercion(s.inst, object, obj_ty, Ty::DYNAMIC);
        let (arg_tys, spread) = self.call_inputs(s, call.args)?;
        self.eval_callable(s, call, Ty::DYNAMIC, Some(Ty::DYNAMIC), &arg_tys, spread)
    }

    /// A call of the built-in method `name` that guest code may have replaced. The result has
    /// the type that the built-in gives it, or any type if the built-in returns nothing.
    fn eval_replaceable_method(
        &mut self,
        s: &mut EvalState,
        call: SourceCall<'h>,
        object: &'h Expr,
        receiver: Ty,
        name: &str,
    ) -> Result<Ty> {
        let homes = Homes::of(self.prototypes(self.types.kind(receiver)));
        let (Some(template), Some(original), Some(args), crate::source::Callee::Value(member)) = (
            self.member_function(receiver, BuiltinKey::Name(name))?,
            self.index.builtin_at(homes, name),
            call.args.plain(),
            call.callee,
        ) else {
            return self.eval_dynamic_method(s, call, object, receiver, name);
        };
        let Some(mut inputs) = self.reachable_call_inputs(s, call, Some((template, receiver)))?
        else {
            return Ok(Ty::NEVER);
        };
        self.place_entries(s.inst, template, receiver, &mut inputs.0);
        self.dynamic_property_plan(s.inst, member, Homes::ALL, name)?;
        self.make_dynamic(receiver);
        self.record_coercion(s.inst, object, receiver, Ty::DYNAMIC);
        self.coerce_arguments(s.inst, args, &inputs.0, Ty::DYNAMIC);
        self.boxed_dispatcher();
        if inputs.0.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let original = self.boxed_arm(original.uncaptured(), s.inst)?;
        let (direct, result) =
            self.request_member(s.inst, call.site, template, Some(receiver), inputs)?;
        self.record_site(
            s.inst,
            call.site,
            SiteResolution::Call(CallTarget::Builtin { direct, original }),
        );
        Ok(if result == Ty::VOID {
            Ty::DYNAMIC
        } else {
            result
        })
    }

    pub(super) fn eval_method_call(
        &mut self,
        s: &mut EvalState,
        call: SourceCall<'h>,
        callee: &'h Expr,
        object: &'h Expr,
        name: &'h str,
    ) -> Result<Ty> {
        let SourceCall {
            site: expr,
            offset: byte_offset,
            ..
        } = call;

        if let Some(args) = call.args.plain() {
            if matches!(object, Expr::GlobalGet(0))
                && matches!(name, "log" | "info" | "debug" | "error" | "warn")
            {
                self.eval_args(s, args)?;
                return Ok(Ty::VOID);
            }
            if name == "toWeb"
                && matches!(
                    self.index
                        .expressions
                        .symbol(self.decls, object)
                        .and_then(|s| s.import),
                    Some(crate::shapes::Imported::Writable)
                )
            {
                self.eval_args(s, args)?;
                return Ok(self.types.named(self.ctx, "WritableStream"));
            }
        }
        let key = hir_compat::MemberKey::Named(name, byte_offset);
        let obj_ty = if matches!(name, "call" | "apply") {
            let receiver = self.eval_receiver(s, object, key)?;
            if self.types.is_function_set(receiver) {
                self.clear_site(s.inst, callee);
                return self.eval_forwarded_call(s, call, object, receiver, name == "apply");
            }
            receiver
        } else {
            self.eval_object(s, object, key)?
        };
        let present = self.types.strip_nullish(obj_ty).0;
        let obj_ty = if matches!(self.types.kind(present), TyKind::Tuple(_))
            && self
                .member_function(present, BuiltinKey::Name(name))?
                .is_some()
        {
            if matches!(
                name,
                "push"
                    | "pop"
                    | "shift"
                    | "unshift"
                    | "splice"
                    | "sort"
                    | "reverse"
                    | "fill"
                    | "copyWithin"
            ) {
                return Err(self.annotate_expr_error(
                    s,
                    Diagnostic::unsupported(format!(
                        "Array.prototype.{name}, which changes its receiver, is not supported on a tuple yet"
                    )),
                    byte_offset,
                ));
            }
            self.tuple_elements(s.inst, object, obj_ty)
        } else {
            obj_ty
        };
        self.clear_site(s.inst, callee);
        if obj_ty == Ty::BOTTOM {
            self.call_argument_types(s, call.args)?;
            return Ok(Ty::BOTTOM);
        }
        let (stripped, _) = self.types.strip_nullish(obj_ty);
        let stripped = self.member_receiver(stripped);

        if self.hir.declarations.using_sites.contains(&byte_offset)
            && matches!(name, "__perry_using_check__" | "__perry_dispose__")
        {
            let resource = self.resource_owner(stripped);
            let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
            let disposer = class.and_then(|id| self.disposal_template(id));
            if name == "__perry_using_check__" {
                if !matches!(call.args.plain(), Some([Expr::Bool(false)])) {
                    return Err(self.annotate_expr_error(
                        s,
                        Diagnostic::unsupported("await using is unsupported"),
                        byte_offset,
                    ));
                }
                if resource.is_none()
                    && disposer.is_none()
                    && !matches!(stripped, Ty::VOID | Ty::NEVER)
                {
                    return Err(self.annotate_expr_error(
                        s,
                        Diagnostic::unsupported("using requires a synchronous disposable"),
                        byte_offset,
                    ));
                }
                self.record_site(s.inst, expr, SiteResolution::UsingCheck);
                return Ok(Ty::VOID);
            }
            if let Some(template) = disposer {
                return self.class_call(s.inst, call, template, class, &[]);
            }
            if let Some(member) = resource.and_then(|owner| self.decls.world.destructor(owner)) {
                return Ok(self.import_method(s.inst, expr, member));
            }
            if matches!(stripped, Ty::VOID | Ty::NEVER) {
                self.record_site(s.inst, expr, SiteResolution::UsingCheck);
                return Ok(Ty::VOID);
            }
        }

        if obj_ty.is_nullish_or_never() {
            self.record_site(s.inst, callee, SiteResolution::DynamicMember(None));
            return self.eval_callable(s, call, Ty::NEVER, Some(obj_ty), &[], None);
        }

        if let Some(owner) = self.resource_owner(stripped) {
            return self.resource_call(s, call, owner, key);
        }
        self.check_timer_member(stripped, byte_offset)?;

        if self.hides_builtin(s.inst, object, stripped, Some(name)) {
            return self.eval_replaceable_method(s, call, object, stripped, name);
        }
        if let Some(template) = self.member_function(stripped, BuiltinKey::Name(name))? {
            if self.native_error(stripped)
                || events::conversion_key(name)
                    && self.may_be_object(stripped)
                    && self.conversion_may_change(s.inst, stripped)
            {
                return self.eval_dynamic_method(s, call, object, stripped, name);
            }
            let Some(mut inputs) =
                self.reachable_call_inputs(s, call, Some((template, stripped)))?
            else {
                return Ok(Ty::NEVER);
            };
            self.place_entries(s.inst, template, stripped, &mut inputs.0);
            return self.member_call(s.inst, call.site, template, Some(stripped), inputs);
        }
        let prototypes = Homes::of(self.prototypes(self.types.kind(stripped)));
        if prototypes.intersects(Homes::of(&[
            Home::ArrayBufferPrototype,
            Home::DataViewPrototype,
            Home::TypedArrayPrototype,
        ])) || !self.types.may_reference(stripped)
            && crate::engine::boundary::prototype_method(name)
        {
            return self.eval_dynamic_method(s, call, object, stripped, name);
        }
        let (arg_tys, spread) = self.call_inputs(s, call.args)?;
        if let Some(args) = call.args.plain()
            && hir_compat::is_array_insertion(name)
        {
            if self.push_values(s.inst, stripped, args, &arg_tys) {
                return Ok(Ty::NUMBER);
            }
            if stripped == Ty::DYNAMIC {
                let base = self.operand(object);
                for arg in args {
                    let item = self.operand(arg);
                    if !matches!(item.ty, Ty::BOTTOM | Ty::DYNAMIC | Ty::OPEN) {
                        self.store(
                            s.inst,
                            base.origin,
                            Selector::Member(origins::Part::Data, origins::Property::Any),
                            item,
                        );
                    }
                }
            }
        }
        if matches!(object, Expr::GlobalGet(0))
            && matches!(name, "addEventListener" | "removeEventListener")
        {
            self.check_host_arguments(s, name, &arg_tys, byte_offset)?;
        }
        let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
        if let Some(cinst_id) = class
            && let Some(method_tid) = self.index.prototype_member(
                self.class_insts[cinst_id].class,
                name,
                MemberKind::Method,
            )
        {
            return self.class_call(s.inst, call, method_tid, Some(cinst_id), &arg_tys);
        }

        let member = self.member_type(s.inst, callee, stripped, name, class)?;
        if member.is_some_and(|ty| self.types.may_call(ty))
            || matches!(stripped, Ty::DYNAMIC | Ty::OPEN)
            || self.boxed_members(stripped)
            || self.types.closed_record(stripped).is_some()
            || matches!(self.types.kind(stripped), TyKind::Union(_))
        {
            let ty = member.unwrap_or_else(|| {
                self.record_site(s.inst, callee, SiteResolution::DynamicMember(None));
                Ty::DYNAMIC
            });
            return self.eval_callable(s, call, ty, Some(stripped), &arg_tys, spread);
        }

        if call.args.plain().is_none() {
            return Ok(match name {
                "max" | "min" => Ty::NUMBER,
                _ => Ty::OPEN,
            });
        }
        let is_known_js_cb_method = matches!(name, "then" | "catch" | "finally" | "groupBy");
        let is_collection = matches!(
            self.types.kind(stripped),
            TyKind::Array(_) | TyKind::Cell { .. }
        ) || self.collection_kind(stripped).is_some();
        let skip_host_cb = is_collection || (self.types.is_open(stripped) && is_known_js_cb_method);
        if hir_compat::has_source_offset(byte_offset) && !skip_host_cb {
            self.check_host_arguments(s, name, &arg_tys, byte_offset)?;
        }
        Ok(Ty::OPEN)
    }
}
