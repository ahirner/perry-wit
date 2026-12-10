//! Method call resolution on classes, resources, function properties, and built-ins.
use super::*;
impl<'h, 'a> Solver<'h, 'a> {
    /// The `builtins.ts` function of the member `key` of a value of type `receiver`, called
    /// from the nearest built-in prototype that defines it.
    pub(super) fn member_function(
        &self,
        receiver: Ty,
        key: BuiltinKey,
    ) -> Result<Option<TemplateId>> {
        if let TyKind::Union(span) = self.types.kind(receiver) {
            let Some((&first, others)) = self.types.ty_slice(span).split_first() else {
                return Ok(None);
            };
            let Some(target) = self.member_function(first, key)? else {
                return Ok(None);
            };
            for &member in others {
                if self.member_function(member, key)? != Some(target) {
                    return Ok(None);
                }
            }
            return Ok(Some(target));
        }
        let homes = match self.types.kind(receiver) {
            TyKind::String | TyKind::Literal(_) => &[Home::StringPrototype],
            TyKind::Number | TyKind::NumberLiteral(_) | TyKind::Int32 | TyKind::Integer(_) => {
                &[Home::NumberPrototype]
            }
            TyKind::BigInt => &[Home::BigIntPrototype],
            TyKind::Regex(_) => &[Home::RegExpPrototype],
            TyKind::Array(_)
            | TyKind::Tuple(_)
            | TyKind::Cell {
                kind: CellKind::Array | CellKind::LocalArray,
                ..
            } => &[Home::ArrayPrototype],
            kind => kind
                .nominal()
                .filter(|(name, _)| self.decls.unshadowed(*name))
                .map_or(&[][..], |(name, _)| Home::prototype(name.get(self.ctx))),
        };
        (crate::engine::boundary::script_member(homes, key))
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
        mut inputs: Vec<Ty>,
    ) -> Result<Ty> {
        if inputs.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let view = self.index.view(template);
        let given = view.accepted_inputs(&inputs).len();
        inputs.truncate(given);
        inputs.resize(given.max(view.fixed_params()), Ty::VOID);
        let (target, ret) = self.request_call(InstanceReq {
            invocation: Invocation::Member,
            ..InstanceReq::new(template, &inputs, Some(inst_id))
                .given(given)
                .receiver(receiver.map(|ty| Receiver::Object(self.types.widened(ty))))
                .at(site.byte_offset().unwrap_or(0))
        })?;
        let call_target = FunctionTarget::Direct(target).call(receiver.is_some());
        self.record_site(inst_id, site, SiteResolution::Call(call_target));
        Ok(ret)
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
        s: &mut EvalState<'h>,
        call: SourceCall<'h>,
        function: &'h Expr,
        callee: Ty,
        apply: bool,
    ) -> Result<Ty> {
        let method = if apply { "apply" } else { "call" };
        let Some((receiver, args)) = call.args.forwarded(apply) else {
            return Err(self.annotate_expr_error(
                s,
                Diagnostic::unsupported(format!(
                    "Function.prototype.{method} on a known function takes a receiver that is not spread, and for apply one argument list"
                )),
                call.offset,
            ));
        };
        let receiver = match receiver {
            Some(expr) => self.eval_expr(s, expr)?,
            None => Ty::VOID,
        };
        let mut non_sequence_apply = false;
        let mut inputs = (Vec::new(), None);
        for (expr, spread) in args {
            let ty = self.push_input(s, &mut inputs, expr, spread, None)?;
            if spread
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
        let forwarded = SourceCall {
            callee: crate::source::Callee::Value(function),
            args,
            ..call
        };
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
        s: &mut EvalState<'h>,
        call: SourceCall<'h>,
        object: &'h Expr,
        obj_ty: Ty,
        name: &str,
    ) -> Result<Ty> {
        self.clear_site(s.inst, call.site);
        self.make_dynamic(obj_ty);
        self.record_coercion(s.inst, object, obj_ty, Ty::DYNAMIC);
        self.read_builtins(s.inst, |key| key.named(name));
        let (arg_tys, spread) = self.call_inputs(s, call.args)?;
        self.eval_callable(s, call, Ty::DYNAMIC, Some(Ty::DYNAMIC), &arg_tys, spread)
    }

    pub(super) fn eval_method_call(
        &mut self,
        s: &mut EvalState<'h>,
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
            if matches!(object, Expr::GlobalGet(_)) {
                match name {
                    "log" | "info" | "debug" | "error" | "warn"
                        if matches!(object, Expr::GlobalGet(0)) =>
                    {
                        self.eval_args(s, args)?;
                        return Ok(Ty::VOID);
                    }
                    "fetch" => {
                        self.eval_args(s, args)?;
                        let resp = self.types.named(self.ctx, "Response");
                        return Ok(self.types.promise(resp));
                    }
                    _ => {}
                }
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
        let obj_ty = self.eval_object(s, object, hir_compat::MemberKey::Named(name, 0))?;
        let present = self.types.strip_nullish(obj_ty).0;
        let obj_ty = if matches!(self.types.kind(present), TyKind::Tuple(_))
            && crate::engine::boundary::script_member(
                &[Home::ArrayPrototype],
                BuiltinKey::Name(name),
            )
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
        let (present, abs) = self.types.strip_nullish(obj_ty);
        let obj_ty = if self.types.kind(present).nominal().is_some()
            && let Some(array) =
                crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                    .structure(present)
            && matches!(self.types.kind(array), TyKind::Array(_))
        {
            self.types.with_absences(array, abs)
        } else {
            obj_ty
        };
        self.clear_site(s.inst, callee);
        if obj_ty == Ty::BOTTOM {
            self.call_argument_types(s, call.args)?;
            return Ok(Ty::BOTTOM);
        }
        let (stripped, _) = self.types.strip_nullish(obj_ty);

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
            if let Some(member) = resource
                .and_then(|owner| crate::wit::MemberGroupId::Drop.member(self.decls.world, owner))
            {
                self.record_site(s.inst, expr, SiteResolution::ResourceCall(member));
                return Ok(Ty::VOID);
            }
            if matches!(stripped, Ty::VOID | Ty::NEVER) {
                self.record_site(s.inst, expr, SiteResolution::UsingCheck);
                return Ok(Ty::VOID);
            }
        }

        if matches!(obj_ty, Ty::NULL | Ty::VOID | Ty::NEVER) {
            return self.eval_callable(s, call, Ty::NEVER, Some(obj_ty), &[], None);
        }

        if let Some(args) = call.args.plain()
            && let Some(owner) = self.resource_owner(stripped)
        {
            let inputs = self.eval_args(s, args)?;
            self.observe_promise_rejections(s.inst, &inputs);
            if let Some(member) = self
                .index
                .expressions
                .receiver(object)
                .and_then(|group| group.member(self.decls.world, owner))
            {
                self.record_site(s.inst, expr, SiteResolution::ResourceCall(member));
                return Ok(self.resource_result(member));
            }
            return Err(self.annotate_expr_error(
                s,
                Diagnostic::unsupported(format!(
                    "method {name} is not supported on WIT resource yet"
                )),
                byte_offset,
            ));
        }
        self.check_timer_member(stripped, byte_offset)?;

        // An absent function throws a TypeError at the call, as reading `call` from it does.
        if matches!(name, "call" | "apply") && self.types.is_function_set(obj_ty) {
            self.subscriptions.read(s.inst, Fact::MutatesCallOrApply);
            // Only dynamic code can define an own `call` or `apply`, since `Function.prototype`
            // is frozen.
            if self.facts.mutates_call_or_apply {
                let functions: Vec<_> = self.types.func_members(&obj_ty).collect();
                if (functions.into_iter()).fold(false, |dynamic, f| {
                    self.is_dynamic(f.template, s.inst) | dynamic
                }) {
                    return self.eval_dynamic_method(s, call, object, obj_ty, name);
                }
            }
            return self.eval_forwarded_call(s, call, object, obj_ty, name == "apply");
        }

        if let Some(args) = call.args.plain()
            && matches!(name, "then" | "catch" | "finally")
            && matches!(
                self.types.kind(stripped),
                TyKind::Promise(..)
                    | TyKind::Cell {
                        kind: CellKind::Promise,
                        ..
                    }
            )
        {
            return self.eval_promise_reaction(s, expr, stripped, name, args, byte_offset);
        }

        if let Some(template) = self.member_function(stripped, BuiltinKey::Name(name))? {
            if self.native_error(stripped) {
                return self.eval_dynamic_method(s, call, object, stripped, name);
            }
            // Variadic array methods bind spread slots in the receiver's element context.
            let rest_element = if call.args.plain().is_none()
                && self
                    .index
                    .view(template)
                    .params
                    .iter()
                    .any(|param| param.is_rest)
            {
                let array = self.resolve_cell_read(s.inst, stripped);
                self.types.listed(array)
            } else {
                None
            };
            let Some((arg_tys, spread)) = self.reachable_call_inputs(s, call, rest_element)? else {
                return Ok(Ty::NEVER);
            };
            if name == "set"
                && self.types.instance_test(self.ctx, stripped, "Map") == Some(true)
                && arg_tys.get(1).is_some_and(|&ty| self.types.has_func(ty))
            {
                return Err(self.annotate_expr_error(
                    s,
                    Diagnostic::unsupported(
                        "storing a function value with Map.set is not supported",
                    ),
                    byte_offset,
                ));
            }
            if call.args.plain().is_none() {
                let callee = self.types.func(template.uncaptured());
                return self.eval_callable(s, call, callee, Some(stripped), &arg_tys, spread);
            }
            return self.member_call(s.inst, call.site, template, Some(stripped), arg_tys);
        }
        let stripped = self.read_dict(s.inst, stripped);
        let (arg_tys, spread) = self.call_inputs(s, call.args)?;
        if let Some(args) = call.args.plain()
            && matches!(name, "push" | "unshift")
            && self.push_values(s.inst, stripped, args, &arg_tys)
        {
            return Ok(Ty::NUMBER);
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

        if let Some(ty) = self.member_type(s.inst, callee, stripped, name, class)?
            && (ty == Ty::DYNAMIC
                || self.types.has_func(ty)
                || matches!(self.types.kind(ty), TyKind::Signature { .. }))
        {
            return self.eval_callable(s, call, ty, Some(stripped), &arg_tys, spread);
        }

        if stripped == Ty::OPEN && name == "push" {
            // A later dictionary write can still resolve the receiver. Only diagnose the
            // unresolved mutation if this is the site's final resolution.
            self.record_site(
                s.inst,
                expr,
                SiteResolution::Unsupported("push requires a dense array receiver"),
            );
            return Ok(Ty::BOTTOM);
        }

        if matches!(stripped, Ty::DYNAMIC | Ty::OPEN)
            || self.boxed_members(stripped)
            || self.types.closed_record(stripped).is_some()
            || matches!(self.types.kind(stripped), TyKind::Union(_))
        {
            return self.eval_callable(s, call, Ty::DYNAMIC, Some(stripped), &arg_tys, None);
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
        ) || matches!(self.types.kind(stripped), TyKind::Generic { base, .. }
            if crate::source::CollectionKind::from_type_name(base.get(self.ctx)).is_some());
        let skip_host_cb = is_collection || (self.types.is_open(stripped) && is_known_js_cb_method);
        if hir_compat::has_source_offset(byte_offset) && !skip_host_cb {
            self.check_host_arguments(s, name, &arg_tys, byte_offset)?;
        }
        Ok(Ty::OPEN)
    }
}
