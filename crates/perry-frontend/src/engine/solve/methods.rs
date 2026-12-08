//! Method call resolution on classes, resources, function properties, and built-ins.
use super::*;
use crate::methods::{Method, MethodResult};

#[derive(Clone, Copy)]
pub(super) enum Builtin {
    Method(Method),
    Inferred(MethodResult),
}

impl Builtin {
    fn takes_json(self, position: usize) -> bool {
        use crate::methods::Base64;
        match self {
            Self::Method(Method::BytesToBase64) => position == Base64::Encode.options().0,
            Self::Method(Method::BytesSetFromBase64) => position == Base64::Decode.options().0,
            Self::Method(method) => method
                .intrinsic()
                .is_some_and(|op| op.takes_json(position + 1)),
            Self::Inferred(_) => false,
        }
    }

    /// Whether the call converts the argument at `position` with ToString or passes it to
    /// dynamic code.
    fn boxes(self, position: usize) -> bool {
        matches!(self, Self::Method(method) if method.boxes_argument(position))
    }

    pub(super) fn result(self) -> MethodResult {
        match self {
            Self::Method(m) => m.result_rule(),
            Self::Inferred(rule) => rule,
        }
    }
}

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn builtin_call_result(
        &mut self,
        inst: InstanceId,
        builtin: Builtin,
        receiver: Ty,
        args: &'h [Expr],
        types: &[Ty],
    ) -> Ty {
        for (i, (arg, &ty)) in args.iter().zip(types).enumerate() {
            if builtin.takes_json(i) {
                self.record_coercion(inst, arg, ty, Ty::DYNAMIC);
            } else if builtin.boxes(i) {
                self.make_dynamic(ty);
            }
        }
        let mut rule = builtin.result();
        if let (
            Builtin::Method(method @ (Method::StringSplit | Method::StringMatch)),
            [separator],
            [ty],
        ) = (builtin, args, types)
            && let TyKind::Regex(shape) = self.search_pattern(inst, separator, *ty)
            && matches!(method, Method::StringSplit)
        {
            rule = MethodResult::Signature(shape.split().result_kinds());
        }
        self.method_result(
            inst,
            rule,
            MethodResultArgs::call(receiver, args, types, self.hir.sparse_arrays),
        )
    }

    pub(super) fn resolve_builtin(
        &mut self,
        s: &EvalState<'h>,
        expr: &'h Expr,
        receiver: Ty,
        name: &str,
        allow_property: bool,
    ) -> Option<Builtin> {
        let Some(family) = builtins::receiver_of(self.ctx, self.decls, self.types, receiver) else {
            return match self.types.kind(receiver) {
                TyKind::ClassInst(_) | TyKind::Dynamic => None,
                TyKind::Tuple(_) => Method::lookup(
                    crate::methods::Receiver::Value(crate::methods::Kind::Array),
                    name,
                )
                .filter(|m| !m.is_property() || allow_property)
                .map(Method::result_rule),
                _ => Method::unique_result_rule(name),
            }
            .map(Builtin::Inferred);
        };
        let method = Method::lookup(family, name).filter(|m| !m.is_property() || allow_property)?;
        self.record_site(s.inst, expr, SiteResolution::Builtin(method));
        Some(Builtin::Method(method))
    }

    /// The type the method `method` reads its receiver `receiver` of type `ty` as: an array
    /// method reads a tuple as the array of its elements, which lowering copies the tuple into,
    /// so a method that changes its receiver would change only the copy.
    pub(super) fn tuple_receiver(
        &mut self,
        inst: InstanceId,
        receiver: Option<&Expr>,
        ty: Ty,
        method: Method,
    ) -> Result<Ty> {
        let present = self.types.strip_nullish(ty).0;
        let (TyKind::Tuple(_), Some(receiver)) = (self.types.kind(present), receiver) else {
            return Ok(ty);
        };
        let changes = match method {
            Method::ArrayPush => Some("push"),
            Method::ArrayPop => Some("pop"),
            Method::ArrayShift => Some("shift"),
            Method::ArraySplice => Some("splice"),
            Method::ArraySort => Some("sort"),
            Method::ArrayReverse => Some("reverse"),
            _ => None,
        };
        if let Some(name) = changes {
            return Err(Diagnostic::unsupported(format!(
                "Array.prototype.{name}, which changes its receiver, is not supported on a tuple yet"
            )));
        }
        Ok(self.tuple_elements(inst, receiver, ty))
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
        let conversion = OperandUse::Value(ValueCoercion::Elements(array));
        self.record_operand_use(inst, expr, conversion);
        array
    }

    /// The element of `ty`, an array or a union of arrays that are no storage.
    fn array_element(&mut self, ty: Ty) -> Option<Ty> {
        let alternatives = self.types.alternatives(&ty).to_vec();
        alternatives
            .into_iter()
            .try_fold(Ty::BOTTOM, |joined, alternative| {
                match self.types.kind(alternative) {
                    TyKind::Array(element) => Some(self.types.join(joined, element)),
                    _ => None,
                }
            })
    }

    /// The new array that `concat` makes from `receiver`, an `array` of `element` that is no
    /// storage, and arguments of `types`: its element joins theirs, an array argument's elements,
    /// where `element` does not hold them. Where that differs, lowering copies the receiver into
    /// it.
    fn concat_result(
        &mut self,
        inst: InstanceId,
        receiver: &Expr,
        array: Ty,
        element: Ty,
        types: &[Ty],
    ) -> Ty {
        let mut joined = element;
        for &ty in types {
            let resolved = self.resolve_cell_read(inst, ty);
            if resolved == Ty::BOTTOM {
                continue;
            }
            let (present, absences) = self.types.strip_nullish(resolved);
            let item = match self.types.listed(present) {
                Some(item) => self.types.with_absences(item, absences),
                None => resolved,
            };
            let item = self.types.normalize_for_storage(self.ctx, self.decls, item);
            if self.types.accepts(element, item) || self.is_shaped_as(item, element) {
                continue;
            }
            joined = self.types.join(joined, item);
        }
        let result = self.types.array(joined);
        if result == array {
            return array;
        }
        let conversion = OperandUse::Value(ValueCoercion::Elements(result));
        self.record_operand_use(inst, receiver, conversion);
        result
    }

    pub(super) fn method_result(
        &mut self,
        inst: InstanceId,
        rule: MethodResult,
        mut call: MethodResultArgs<'_>,
    ) -> Ty {
        if rule == MethodResult::Receiver && self.arrays.contains(self.types, call.receiver) {
            return call.receiver;
        }
        use perry_mir::SignatureType::{Bool, Number, String};
        if !matches!(rule, MethodResult::Signature([] | [Number | Bool | String])) {
            call.receiver = self.resolve_cell_read(inst, call.receiver);
        }
        if call.receiver == Ty::BOTTOM {
            return Ty::BOTTOM;
        }
        builtins::apply_method_result(self.ctx, self.types, rule, call)
    }

    pub(super) fn search_pattern(&mut self, instance: InstanceId, expr: &Expr, ty: Ty) -> TyKind {
        let (present, _) = self.types.strip_nullish(ty);
        let kind = self.types.kind(present);
        if let TyKind::Regex(shape) = kind {
            self.record_operand_use(instance, expr, OperandUse::RegexSearch(shape));
        }
        kind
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
            let ty = self.push_input(s, &mut inputs, expr, spread)?;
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
            return self.eval_dynamic_function_method(s, call, function, callee, method);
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

    fn eval_dynamic_function_method(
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
        let obj_ty = match Method::lookup(
            crate::methods::Receiver::Value(crate::methods::Kind::Array),
            name,
        ) {
            Some(method) if !method.is_property() => self
                .tuple_receiver(s.inst, Some(object), obj_ty, method)
                .map_err(|error| self.annotate_expr_error(s, error, byte_offset))?,
            _ => obj_ty,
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
        if obj_ty == Ty::BOTTOM {
            if matches!(name, "call" | "apply") {
                return self.eval_forwarded_call(s, call, object, obj_ty, name == "apply");
            }
            self.call_argument_types(s, call.args)?;
            return Ok(Ty::BOTTOM);
        }
        let (stripped, _) = self.types.strip_nullish(obj_ty);

        if self.hir.declarations.using_sites.contains(&byte_offset)
            && matches!(name, "__perry_using_check__" | "__perry_dispose__")
        {
            let resource = match self.types.kind(stripped) {
                TyKind::Named(id) => self.decls.resource(self.ctx, id),
                _ => None,
            };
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
            && let TyKind::Named(id) = self.types.kind(stripped)
            && let Some(owner) = self.decls.resource(self.ctx, id)
        {
            self.eval_args(s, args)?;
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
                    return self.eval_dynamic_function_method(s, call, object, obj_ty, name);
                }
            }
            return self.eval_forwarded_call(s, call, object, obj_ty, name == "apply");
        }

        if let Some(args) = call.args.plain()
            && matches!(name, "then" | "catch" | "finally")
            && matches!(
                self.types.kind(stripped),
                TyKind::Promise(_)
                    | TyKind::Cell {
                        kind: CellKind::Promise,
                        ..
                    }
            )
        {
            return self.eval_promise_reaction(s, expr, stripped, name, args, byte_offset);
        }

        if call.args.plain().is_none() && name == "push" && self.type_may_be_array(stripped) {
            for (value, spread) in call.args {
                let ty = self.eval_expr(s, value)?;
                self.push_argument(s.inst, stripped, value, ty, spread)?;
            }
            return Ok(Ty::NUMBER);
        }
        if let Some(args) = call.args.plain()
            && self.member_function(stripped, name, &[])?.is_some()
        {
            let arg_tys = self.eval_args(s, args)?;
            if let Some(template) = self.member_function(stripped, name, &arg_tys)? {
                return self.member_call(s.inst, call, template, stripped, &arg_tys);
            }
        }
        let builtin = call
            .args
            .plain()
            .and_then(|_| self.resolve_builtin(s, expr, stripped, name, false));
        // A dictionary's own function, which the call reads as a member expression does.
        let stripped = if builtin.is_none() {
            self.read_dict(s.inst, stripped)
        } else {
            stripped
        };
        if let Some(Builtin::Method(Method::ArrayJoin | Method::ArrayToString)) = builtin {
            self.demand_guest_runtime(s.inst, Runtime::Join)?;
        }
        if let Some(Builtin::Method(method)) = builtin
            && let Some((first, rest)) = call.args.plain().and_then(|args| args.split_first())
            && let Some(result) =
                self.eval_callback_method(s, expr, obj_ty, method, first, rest.first())?
        {
            return Ok(result);
        }
        let (arg_tys, spread) = self.call_inputs(s, call.args)?;
        if let Some(args) = call.args.plain() {
            if name == "concat"
                && self.type_may_be_array(stripped)
                && self.arrays.contains(self.types, stripped)
            {
                for (value, &ty) in args.iter().zip(&arg_tys) {
                    self.push_argument(s.inst, stripped, value, ty, self.type_may_be_array(ty))?;
                }
                return Ok(stripped);
            }
            if name == "concat"
                && let Some(element) = self.array_element(stripped)
            {
                return Ok(self.concat_result(s.inst, object, stripped, element, &arg_tys));
            }
            if matches!(builtin, Some(Builtin::Method(Method::MapSet)))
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
            if matches!(builtin, Some(Builtin::Method(Method::ArraySplice)))
                && let (Some(items), Some(types)) = (args.get(2..), arg_tys.get(2..))
            {
                self.push_values(s.inst, stripped, items, types);
            }
            if matches!(name, "push" | "unshift")
                && self.push_values(s.inst, stripped, args, &arg_tys)
            {
                return Ok(Ty::NUMBER);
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

        if let Some(ty) = self.member_type(s.inst, callee, stripped, name, class)?
            && ((ty == Ty::DYNAMIC && !matches!(builtin, Some(Builtin::Method(_))))
                || self.types.has_func(ty))
        {
            return self.eval_callable(s, call, ty, Some(stripped), &arg_tys, spread);
        }

        if (builtin.is_none()
            || self.boxed_members(stripped) && matches!(builtin, Some(Builtin::Inferred(_))))
            && (matches!(stripped, Ty::DYNAMIC | Ty::OPEN)
                || self.types.closed_record(stripped).is_some()
                || matches!(self.types.kind(stripped), TyKind::Union(_)))
        {
            return self.eval_callable(s, call, Ty::DYNAMIC, Some(stripped), &arg_tys, None);
        }

        let Some(args) = call.args.plain() else {
            return Ok(match name {
                "concat" | "filter" | "sort" | "toSorted" => stripped,
                "max" | "min" => Ty::NUMBER,
                _ => Ty::OPEN,
            });
        };
        if let Some(builtin) = builtin {
            if let Builtin::Method(method) = builtin
                && Self::method_coerces_arguments(method)
            {
                let resolved = self.resolve_cell_read(s.inst, stripped);
                if arg_tys.iter().any(|&t| self.may_invoke_to_primitive(t))
                    || stripped == Ty::DYNAMIC
                    || (matches!(method, Method::ArraySort | Method::ArrayToSorted)
                        && args.is_empty()
                        && (self.iterated_element_of(s.inst, resolved)?)
                            .is_some_and(|e| self.may_invoke_to_primitive(e)))
                {
                    self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
                }
            }
            return Ok(self.builtin_call_result(s.inst, builtin, obj_ty, args, &arg_tys));
        }
        let is_known_js_cb_method = Method::accepts_callback(name)
            || matches!(name, "then" | "catch" | "finally" | "groupBy");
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
