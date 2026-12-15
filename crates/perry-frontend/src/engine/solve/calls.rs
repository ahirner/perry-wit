//! Call resolution and argument binding.
use super::*;
use crate::engine::boundary::{BoxedBuiltin, Builtin, TemplateView};
use crate::engine::types::WitView;

#[derive(Clone, Copy)]
pub(super) enum CallOrigin<'h> {
    /// A source call. After an array spread, at the given input, the inputs stand for any
    /// number of arguments.
    Source(SourceCall<'h>, Option<usize>),
    Callback(u32, &'h [HirType]),
}

impl CallOrigin<'_> {
    pub(super) fn offset(self) -> u32 {
        match self {
            Self::Source(call, _) => call.offset,
            Self::Callback(offset, _) => offset,
        }
    }
}

impl TemplateView<'_> {
    /// Array built-ins infer each argument independently. A bound on its type parameter
    /// relates it to the receiver element, including the list alternative of `T | T[]`.
    fn argument_bound(&self, position: usize) -> Option<&HirType> {
        let (_, param) = self
            .source_params()
            .enumerate()
            .find(|(i, param)| param.is_rest || *i == position)?;
        let ty = match &param.ty {
            HirType::Array(item) if param.is_rest => item.as_ref(),
            ty => ty,
        };
        let (HirType::TypeVar(name) | HirType::Named(name)) = ty else {
            return None;
        };
        self.type_params
            .iter()
            .find(|var| var.name == *name)?
            .constraint
            .as_deref()
    }
}

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn resource_owner(&self, ty: Ty) -> Option<u32> {
        match self.types.kind(ty) {
            TyKind::Named(id) => self.decls.resource(self.ctx, id),
            TyKind::WitCarrier(handle) => {
                perry_mir::typed::<perry_mir::ResourceType>(self.ctx, handle)
                    .map(|r| r.deref(self.ctx).key())
            }
            _ => None,
        }
    }

    pub(super) fn eval_args(&mut self, s: &mut EvalState<'h>, args: &'h [Expr]) -> Result<Vec<Ty>> {
        args.iter().map(|a| self.eval_expr(s, a)).collect()
    }

    /// The fields of private native collection storage retain their declared types.
    fn collection_intrinsic(
        &mut self,
        inst: InstanceId,
        op: perry_mir::Intrinsic,
        args: &'h [Expr],
        types: &[Ty],
    ) -> Option<Ty> {
        use perry_mir::Intrinsic::{
            CollectionSlot, NewCollectionEntry, RetireCollectionEntry, SetCollectionSlot,
        };
        use perry_mir::iteration::Yield;
        if !matches!(
            op,
            CollectionSlot | SetCollectionSlot | NewCollectionEntry | RetireCollectionEntry
        ) {
            return None;
        }
        let receiver = self.types.strip_nullish(types[0]).0;
        let slot = hir_compat::collection_slot(op, args);
        match self.types.kind(receiver) {
            TyKind::Bottom => Some(Ty::BOTTOM),
            TyKind::Tuple(_) if op == RetireCollectionEntry => Some(Ty::VOID),
            TyKind::Tuple(fields) => {
                let field = *self.types.ty_slice(fields).get(slot?)?;
                if op == SetCollectionSlot {
                    self.record_coercion(inst, &args[2], types[2], field);
                    Some(Ty::VOID)
                } else {
                    Some(field)
                }
            }
            TyKind::Generic {
                base,
                args: parameters,
            } => {
                let kind = crate::source::CollectionKind::from_type_name(base.get(self.ctx))?;
                let entry = kind.entry(self.types.ty_slice(parameters))?;
                if op == SetCollectionSlot {
                    return Some(Ty::VOID);
                }
                if op == CollectionSlot && slot? != 0 {
                    return Some(Ty::NUMBER);
                }
                let row = match entry {
                    Yield::Item(key) => self.types.tuple(&[key, Ty::BOOLEAN, Ty::NUMBER]),
                    Yield::Pair(key, value) => {
                        self.types.tuple(&[key, value, Ty::BOOLEAN, Ty::NUMBER])
                    }
                };
                if op == NewCollectionEntry {
                    let [key, _] = entry.key_value();
                    self.record_coercion(inst, &args[1], types[1], key);
                    if let Yield::Pair(_, value) = entry {
                        self.record_coercion(inst, &args[2], types[2], value);
                    }
                    Some(row)
                } else if op == CollectionSlot {
                    Some(self.types.array(row))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn eval_type_args(&mut self, inst_id: InstanceId, type_args: &[HirType]) -> Vec<Ty> {
        if type_args.is_empty() {
            return Vec::new();
        }
        let bindings = &self.type_bindings[inst_id];
        type_args
            .iter()
            .map(|ta| {
                let t = self.types.intern_hir(self.ctx, ta, true);
                self.index.substitute(self.types, t, bindings)
            })
            .collect()
    }

    pub(super) fn eval_object_fields<'b>(
        &mut self,
        s: &mut EvalState<'h>,
        pairs: impl Iterator<Item = (&'b str, &'h Expr)>,
        expected: Option<Ty>,
    ) -> Result<Ty> {
        let fields = expected.and_then(|ty| {
            shapes::generics::Resolver::new(self.ctx, self.decls, self.types).record(ty, 0)
        });
        let mut props: Vec<crate::engine::types::ObjectProp> = Vec::new();
        for (position, (name, expr)) in pairs.enumerate() {
            let context = fields
                .and_then(|props| {
                    self.types
                        .matching_field(props, position, |id| self.types.name_str(id) == name)
                })
                .map(|field| field.ty)
                .filter(|&ty| self.types.fixes_layout(ty));
            let ty = self.eval_expected(s, expr, context)?;
            let ty = context
                .and_then(|target| self.contextual_array(expr, ty, target))
                .unwrap_or(ty);
            self.invalidate_local_array(ty);
            let ty = self.escaping_type(s.inst, ty);
            // An object the runtime module makes, such as an iterator result, holds values the
            // program already reaches.
            if !self.runs_natively(s.inst) {
                self.place(ty)?;
            }
            self.site_mut(s.inst, expr)?.erased = self
                .types
                .is_zero_sized_func(ty, &self.index.capture_free_templates);
            let ty = self.types.normalize_for_storage(self.ctx, self.decls, ty);
            // A repeated key keeps its first position and takes the last value.
            let property = self.types.property(name, ty, false);
            match props.iter_mut().find(|p| p.name == property.name) {
                Some(previous) => *previous = property,
                None => props.push(property),
            }
        }
        if props.iter().any(|p| p.ty == Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        Ok(self.closed_object(props))
    }

    pub(super) fn import_result(
        &mut self,
        member: crate::wit::MemberId,
        kind: crate::wit::ImportKind,
    ) -> Ty {
        use crate::wit::ImportResult;
        let result = member.signature(self.decls.world).outcome(kind);
        let mut reference = |value: Option<crate::wit::WitValue<'_>>| {
            value.map_or(Ty::VOID, |v| {
                self.types.wit_type(self.ctx, v, WitView::Reference)
            })
        };
        match result {
            ImportResult::Value(value) | ImportResult::Resource(_, value) => reference(value),
            ImportResult::Throws(result) => reference(result.ok),
            ImportResult::Async(value) => {
                let ty = reference(value);
                if matches!(self.types.kind(ty), TyKind::Promise(..)) {
                    ty
                } else {
                    self.types.promise(ty)
                }
            }
        }
    }

    pub(super) fn resource_call(
        &mut self,
        s: &mut EvalState<'h>,
        call: SourceCall<'h>,
        owner: u32,
        key: hir_compat::MemberKey<'h>,
    ) -> Result<Ty> {
        use hir_compat::MemberKey::*;
        let member = match key {
            Named(name, _) => self.decls.world.method(owner, name),
            Computed(index, _) if self.index.expressions.is_dispose_key(index) => {
                self.decls.world.destructor(owner)
            }
            Computed(..) => None,
        };
        let (Some(member), Some(args)) = (member, call.args.plain()) else {
            let error = match key {
                Named(name, _) => Diagnostic::unsupported(format!(
                    "method {name} is not supported on WIT resource yet"
                )),
                Computed(..) => Diagnostic::unsupported(
                    "computed method or element calls on WIT resources require a declared member",
                ),
            };
            return Err(self.annotate_expr_error(s, error, key.offset()));
        };
        let inputs = self.eval_args(s, args)?;
        self.observe_promise_rejections(s.inst, &inputs);
        Ok(self.import_method(s.inst, call.site, member))
    }

    pub(super) fn import_method(
        &mut self,
        inst: InstanceId,
        expr: &'h Expr,
        member: crate::wit::MemberId,
    ) -> Ty {
        let kind = crate::wit::ImportKind::Method;
        self.record_site(inst, expr, SiteResolution::Import(member, kind));
        self.import_result(member, kind)
    }

    pub(super) fn eval_call(&mut self, s: &mut EvalState<'h>, call: SourceCall<'h>) -> Result<Ty> {
        let SourceCall {
            site: expr,
            callee,
            offset: byte_offset,
            ..
        } = call;
        let callee = match callee {
            crate::source::Callee::Value(callee) => callee,
            crate::source::Callee::Apply { function, receiver } => {
                let mut callee = self.eval_expr(s, function)?;
                if callee == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                let this = if call.args.plain().is_some() && self.types.is_function_set(callee) {
                    receiver.map_or(Ok(Ty::VOID), |value| self.eval_expr(s, value))?
                } else {
                    self.record_coercion(s.inst, function, callee, Ty::DYNAMIC);
                    callee = Ty::DYNAMIC;
                    receiver.map_or(Ok(Ty::VOID), |value| {
                        self.eval_coerced(s, value, Ty::DYNAMIC)
                    })?
                };
                let (inputs, spread) = self.call_inputs(s, call.args)?;
                return self.eval_callable(s, call, callee, Some(this), &inputs, spread);
            }
            crate::source::Callee::New {
                constructor,
                new_target,
            } => {
                let ty = self.eval_expr(s, constructor)?;
                if let Some(args) = call.args.plain() {
                    let inputs = self.eval_args(s, args)?;
                    if let Expr::Call { callee, args, .. } = constructor
                        && let Some(hir_compat::RuntimeCall::Unresolved(name, _)) =
                            hir_compat::runtime_call(callee, args)
                        && !self.hir.locations.is_javascript(byte_offset)
                    {
                        self.check_host_arguments(s, name, &inputs, byte_offset)?;
                    }
                    if ty == Ty::BOTTOM || inputs.contains(&Ty::BOTTOM) {
                        return Ok(Ty::BOTTOM);
                    }
                    if new_target.is_none()
                        && let TyKind::ClassConstructor(class) = self.types.kind(ty)
                    {
                        let id = self.construct_class(
                            class,
                            &inputs,
                            Vec::new(),
                            byte_offset,
                            Some(s.inst),
                        )?;
                        self.bind_constructor(
                            id,
                            &inputs,
                            classes::Construction::Direct(s.inst, args),
                        );
                        self.record_site(s.inst, expr, SiteResolution::ClassNew(id));
                        return Ok(self.instance_type(s.inst, id));
                    }
                    self.coerce_arguments(s.inst, args, &inputs, Ty::DYNAMIC);
                } else if let Arguments::Packed(list) = call.args {
                    self.eval_expr(s, list)?;
                } else {
                    let Some((inputs, _)) = self.reachable_call_inputs(s, call, None)? else {
                        return Ok(Ty::NEVER);
                    };
                    for ty in inputs {
                        self.make_dynamic(ty);
                    }
                }
                self.record_coercion(s.inst, constructor, ty, Ty::DYNAMIC);
                if let Some(target) = new_target {
                    self.eval_coerced(s, target, Ty::DYNAMIC)?;
                }
                self.boxed_dispatcher();
                self.record_site(s.inst, expr, SiteResolution::Call(CallTarget::Construct));
                return Ok(Ty::DYNAMIC);
            }
            crate::source::Callee::Numeric => {
                let Some((inputs, spread)) = self.reachable_call_inputs(s, call, None)? else {
                    return Ok(Ty::NEVER);
                };
                for ty in inputs {
                    if spread.is_some() {
                        self.make_dynamic(ty);
                    }
                    self.convert_to_primitive(s.inst, ty)?;
                }
                return Ok(Ty::NUMBER);
            }
            crate::source::Callee::Builtin(function)
            | crate::source::Callee::Constructor(function) => {
                let Some((arg_tys, _)) = self.reachable_call_inputs(s, call, None)? else {
                    return Ok(Ty::NEVER);
                };
                let template = self.index.runtime_template(function)?;
                let result = self.member_call(s.inst, call.site, template, None, arg_tys)?;
                return Ok(
                    if matches!(callee, crate::source::Callee::Constructor(_))
                        && builtins::typed_array(self.ctx, self.decls, self.types.kind(result))
                            .is_some()
                    {
                        self.view_storage(expr, result)
                    } else {
                        result
                    },
                );
            }
            crate::source::Callee::Static { method, .. } => {
                let arg_tys = self.call_argument_types(s, call.args)?;
                if arg_tys.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                if let Some(cid) = self.referenced_class(expr) {
                    let member = self.index.static_member(cid, method);
                    let dynamic = match member {
                        Some((MemberKind::Method, tid)) => self.index.view(tid).uses_this,
                        Some(_) => true,
                        None => {
                            self.extends_builtin(cid)
                                || self
                                    .index
                                    .builtin_at(self.constructor_homes(cid), method)
                                    .is_some()
                        }
                    };
                    if self.is_constructor_escaped(cid, s.inst) || dynamic {
                        self.facts.escape_constructor(self.index, cid);
                        self.construct_class(cid, &[], Vec::new(), byte_offset, Some(s.inst))?;
                        let homes = self.constructor_homes(cid);
                        self.read_builtins_at(s.inst, homes, method);
                        if let Some(args) = call.args.plain() {
                            self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
                        } else {
                            for &ty in &arg_tys {
                                self.make_dynamic(ty);
                            }
                        }
                        let target = self.boxed_dispatcher().call(true);
                        self.record_site(s.inst, expr, SiteResolution::Call(target));
                        return Ok(Ty::DYNAMIC);
                    }
                    if let Some((_, tid)) = member {
                        return self.class_call(s.inst, call, tid, None, &arg_tys);
                    }
                }
                return Ok(Ty::OPEN);
            }
        };
        use crate::shapes::Imported;
        if self.index.builtin(callee).is_some() {
            let value = self.eval_expr(s, callee)?;
            let (inputs, spread) = self.call_inputs(s, call.args)?;
            return self.eval_callable(s, call, value, None, &inputs, spread);
        }
        let binding = self
            .index
            .expressions
            .symbol(self.decls, callee)
            .and_then(|s| s.import);
        let builtin = match (callee, binding) {
            (_, Some(Imported::Timer(name))) => Some(name),
            (Expr::ExternFuncRef { name, .. }, None) => Some(name.as_str()),
            _ => match hir_compat::member(callee) {
                Some((object, hir_compat::MemberKey::Named(name, _)))
                    if hir_compat::global_receiver(object) =>
                {
                    Some(name)
                }
                Some((
                    Expr::NativeModuleRef(module),
                    hir_compat::MemberKey::Named("nextTick", _),
                )) if module == "process" => Some("process.nextTick"),
                _ => None,
            },
        };
        if let (Some(builtin), Some(args)) = (builtin, call.args.plain()) {
            match builtin {
                "queueMicrotask" | "process.nextTick" => {
                    return Err(self.annotate_expr_error(
                        s,
                        Diagnostic::unsupported(format!(
                            "{builtin} is not supported: this runtime has no microtask queue"
                        )),
                        byte_offset,
                    ));
                }
                "setTimeout" | "setInterval" | "setImmediate" => {
                    return self.eval_timer_start(s, expr, builtin, args, byte_offset);
                }
                "clearTimeout" | "clearInterval" | "clearImmediate" => {
                    return self.eval_timer_clear(s, expr, args);
                }
                _ => {}
            }
        }
        if let (
            Expr::ExternFuncRef {
                name, return_type, ..
            },
            Some(args),
        ) = (callee, call.args.plain())
        {
            if name == "structuredClone" {
                return match args.first() {
                    Some(value) => self.eval_expr(s, value),
                    None => Ok(Ty::OPEN),
                };
            }
            if let Some((local, value)) = hir_compat::checked_local(callee, args) {
                let result = value.map_or(Ok(Ty::VOID), |value| self.eval_expr(s, value))?;
                self.eval_local_get(s, local, None)?;
                return Ok(result);
            }
            let arg_tys = self.eval_args(s, args)?;
            if let Some(runtime_call) = hir_compat::runtime_call(callee, args) {
                use hir_compat::RuntimeCall::*;
                match runtime_call {
                    ToNumeric(_) => return self.coerce_numeric(s.inst, arg_tys[0]),
                    AppendArraySlot(array, value) => {
                        self.append_slot(s.inst, array, value);
                        return Ok(Ty::VOID);
                    }
                    NativeTypedArray { .. }
                    | Intrinsic(perry_mir::Intrinsic::JsonIsTypedArray, _) => {
                        let [receiver] = arg_tys.as_slice() else {
                            return Err(Diagnostic::internal(
                                "typed-array test takes one receiver",
                            ));
                        };
                        let ty = self.resolve_cell_read(s.inst, *receiver);
                        if ty == Ty::BOTTOM {
                            return Ok(Ty::BOTTOM);
                        }
                        let native =
                            builtins::typed_array(self.ctx, self.decls, self.types.kind(ty));
                        if let Intrinsic(op, _) = runtime_call
                            && native.is_none()
                        {
                            if let Some(known) = self.types.builtin_test(self.ctx, ty, |name| {
                                perry_mir::ValueKind::builtin(name)
                                    .and_then(perry_mir::ValueKind::typed_array)
                                    .is_some()
                            }) {
                                self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                                return Ok(self.types.boolean_literal(known));
                            }
                            self.record_site(s.inst, expr, SiteResolution::ResolvedIntrinsic(op));
                            return self.eval_bridged_intrinsic(s, op, args, &arg_tys);
                        }
                        let known = native.is_some()
                            && !(matches!(runtime_call, NativeTypedArray { iterator: true })
                                && self.iterator_overridden(s.inst, ty));
                        self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                        return Ok(self.types.boolean_literal(known));
                    }
                    MatchingArrays => {
                        let Some(matches) = self.matching_array_layouts(s.inst, &arg_tys) else {
                            return Ok(Ty::BOTTOM);
                        };
                        self.record_site(s.inst, expr, SiteResolution::FoldBool(matches));
                        return Ok(self.types.boolean_literal(matches));
                    }
                    CopyArraySlots(_, _) => {
                        return Ok(self.resolve_cell_read(s.inst, arg_tys[0]));
                    }
                    CaptureFree => {
                        let known = matches!(
                            self.types.kind(arg_tys[0]),
                            TyKind::Regex(shape) if matches!(shape.captures, Some((0, _)))
                        );
                        self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                        return Ok(self.types.boolean_literal(known));
                    }
                    RepresentedAs => {
                        let &[ty] = arg_tys.as_slice() else {
                            return Err(Diagnostic::internal("representedAs takes one value"));
                        };
                        let actual = self.resolve_cell_read(s.inst, ty);
                        if actual == Ty::BOTTOM {
                            return Ok(Ty::BOTTOM);
                        }
                        let types = self.eval_type_args(s.inst, call.type_args);
                        let &[expected] = types.as_slice() else {
                            return Err(Diagnostic::internal(
                                "representedAs requires a type argument",
                            ));
                        };
                        let known = self.types.representation(actual)
                            == self.types.representation(expected);
                        self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                        return Ok(self.types.boolean_literal(known));
                    }
                    MapStorage(_) => {
                        let storage = self.resolve_cell_read(s.inst, arg_tys[0]);
                        let row =
                            builtins::iterated_element(self.ctx, self.decls, self.types, storage)
                                .unwrap_or(Ty::BOTTOM);
                        // A classifier that never returns needs a concrete representation for the empty Map.
                        let row = if row == Ty::NEVER {
                            let values = self.types.array(Ty::DYNAMIC);
                            let row =
                                self.types
                                    .tuple(&[Ty::DYNAMIC, values, Ty::BOOLEAN, Ty::NUMBER]);
                            let array = self.types.array(row);
                            self.constrain_array_element(arg_tys[0], array);
                            row
                        } else {
                            row
                        };
                        let TyKind::Tuple(fields) = self.types.kind(row) else {
                            return Ok(Ty::BOTTOM);
                        };
                        let &[key, value, _, _] = self.types.ty_slice(fields) else {
                            return Err(Diagnostic::internal("invalid Map storage row"));
                        };
                        let name = shapes::TypeName::new(self.ctx, "Map".into());
                        return Ok(self.types.generic(name, &[key, value]));
                    }
                    Iterator(_, view) => {
                        let source = self.resolve_cell_read(s.inst, arg_tys[0]);
                        let home = view.home();
                        if let Some(view) =
                            builtins::iterator_view(self.ctx, self.types, source, view)
                        {
                            return Ok(view);
                        }
                        self.facts
                            .observe_dynamic_source(DynamicSource::IteratorProtocol);
                        self.read_home(s.inst, home);
                        self.record_coercion(s.inst, &args[0], source, Ty::DYNAMIC);
                        return Ok(Ty::DYNAMIC);
                    }
                    Is(class) => {
                        // Whether the instance's types prove the value an instance of the class.
                        let known = arg_tys.first().is_some_and(|&ty| {
                            self.types.instance_test(self.ctx, ty, class) == Some(true)
                        });
                        self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                        return Ok(self.types.boolean_literal(known));
                    }
                    Intrinsic(op, _) => {
                        if let Some(result) = self.collection_intrinsic(s.inst, op, args, &arg_tys)
                        {
                            return Ok(result);
                        }
                        if op == perry_mir::Intrinsic::JsonHasBrand
                            && let [_, Expr::String(class)] = args
                            && let Some(known) =
                                self.types.instance_test(self.ctx, arg_tys[0], class)
                        {
                            self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                            return Ok(self.types.boolean_literal(known));
                        }
                        if let Some(select) = perry_mir::TypedArrayOps::overload(op) {
                            if arg_tys.contains(&Ty::BOTTOM) {
                                return Ok(Ty::BOTTOM);
                            }
                            // The boxed operands in these signatures are the typed-array views.
                            let mut views = arg_tys
                                .iter()
                                .enumerate()
                                .filter(|(i, _)| op.takes_json(*i))
                                .map(|(_, &ty)| {
                                    let ty = self.resolve_cell_read(s.inst, ty);
                                    self.types.kind(ty)
                                });
                            let common = views
                                .next()
                                .filter(|first| views.all(|kind| kind == *first));
                            if common == Some(TyKind::Bottom) {
                                return Ok(Ty::BOTTOM);
                            }
                            let resolved = common
                                .and_then(|kind| builtins::typed_array(self.ctx, self.decls, kind))
                                .and_then(perry_mir::ValueKind::typed_array)
                                .map_or(op, select);
                            self.record_site(
                                s.inst,
                                expr,
                                SiteResolution::ResolvedIntrinsic(resolved),
                            );
                            return self.eval_bridged_intrinsic(s, resolved, args, &arg_tys);
                        }
                        let result = self.eval_bridged_intrinsic(s, op, args, &arg_tys)?;
                        if matches!(
                            op,
                            perry_mir::Intrinsic::JsonKeys
                                | perry_mir::Intrinsic::JsonNames
                                | perry_mir::Intrinsic::JsonSymbols
                        ) {
                            return self.fresh_array(s.inst, expr, result);
                        }
                        return Ok(result);
                    }
                    Literal(op, _) => {
                        use hir_compat::LiteralOp::*;
                        self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
                        if let (Key, [ty]) = (op, arg_tys.as_slice()) {
                            self.convert_to_primitive(s.inst, *ty)?;
                            // ToPropertyKey preserves a symbol, including a well-known class key.
                            return Ok(if *ty == Ty::SYMBOL {
                                Ty::SYMBOL
                            } else {
                                Ty::DYNAMIC
                            });
                        }
                        if matches!(op, Data | Accessor | Prototype) {
                            for &ty in arg_tys.iter().skip(1) {
                                self.place(ty)?;
                            }
                        }
                        if matches!(op, Data | Accessor | Spread | Prototype)
                            && let Some(Expr::LocalGet(id)) = args.first()
                            && let Some(local) = self.index.local_idx(*id)
                        {
                            self.write_local_value(s, local, Ty::DYNAMIC)?;
                        }
                        if op == Spread {
                            self.plan_copy(s.inst, false)?;
                        }
                        if op == Accessor {
                            self.boxed_dispatcher();
                            self.raise_type(Ty::BOXED_REASON);
                        }
                        return Ok(Ty::VOID);
                    }
                    Throw(..) => {
                        let error = self.types.named(self.ctx, "Error");
                        self.raise_type(error);
                        return Ok(Ty::NEVER);
                    }
                    Unresolved(name, function)
                        if self.hir.locations.javascript_binding(
                            byte_offset,
                            s.current_span,
                            &self.index.view(self.instances[s.inst].template).name,
                        ) =>
                    {
                        self.global_binding(s.inst, name);
                        let target = self.runtime_instance(function, Some(s.inst))?;
                        if function == Runtime::AssignGlobal {
                            self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
                        }
                        self.record_site(
                            s.inst,
                            expr,
                            SiteResolution::Call(FunctionTarget::Direct(target).call(false)),
                        );
                        return Ok(Ty::DYNAMIC);
                    }
                    Unresolved(..) | CollectionEpoch | CollectionCursor { .. } | ExitCode(_) => {}
                }
            }
            match binding {
                Some(Imported::ReadFile) => {
                    let text = hir_compat::read_file_text(
                        args.get(1),
                        args.get(1).and_then(|e| self.index.expressions.literal(e)),
                    )
                    .map_err(|e| self.annotate_expr_error(s, e, byte_offset))?;
                    self.record_site(s.inst, expr, SiteResolution::ReadFile { text });
                    let inner = if text {
                        Ty::STRING
                    } else {
                        self.types.named(self.ctx, "Uint8Array")
                    };
                    return Ok(self.types.promise(inner));
                }
                Some(Imported::TimeoutPromise) => {
                    let value = arg_tys.get(1).copied().unwrap_or(Ty::VOID);
                    return Ok(if value == Ty::BOTTOM {
                        value
                    } else {
                        self.types.promise(value)
                    });
                }
                Some(Imported::Path(op, _)) => {
                    return Ok(builtins::signature_result(
                        self.ctx,
                        self.types,
                        op.result_kinds(),
                    ));
                }
                Some(Imported::WriteFile) => return Ok(self.types.promise(Ty::VOID)),
                _ => {}
            }
            if binding.is_none() && hir_compat::is_source_extern(name, byte_offset) {
                self.check_host_arguments(s, name, &arg_tys, byte_offset)?;
            }
            return Ok(self.types.intern_hir(self.ctx, return_type, true));
        }
        let (callee_ty, receiver) = match hir_compat::member(callee) {
            Some((object, hir_compat::MemberKey::Named(property, _))) => {
                return self.eval_method_call(s, call, callee, object, property);
            }
            Some((object, key @ hir_compat::MemberKey::Computed(index, offset))) => {
                let receiver = self.eval_object(s, object, key)?;
                let (stripped, _) = self.types.strip_nullish(receiver);
                if let Some(owner) = self.resource_owner(stripped) {
                    return self.resource_call(s, call, owner, key);
                }
                if matches!(index, Expr::WellKnownSymbol("iterator"))
                    && let Some(template) =
                        self.member_function(receiver, BuiltinKey::Symbol("iterator"))?
                {
                    let inputs = self.call_argument_types(s, call.args)?;
                    return self.member_call(s.inst, call.site, template, Some(receiver), inputs);
                }
                if self.index.expressions.is_dispose_key(index)
                    && let Some(class) = self.resolve_class_inst(s.inst, receiver, offset)?
                    && let Some(template) = self.disposal_template(class)
                {
                    let inputs = self.call_argument_types(s, call.args)?;
                    return self.class_call(s.inst, call, template, Some(class), &inputs);
                }
                (
                    self.eval_index(s, callee, receiver, index, offset)?,
                    Some(receiver),
                )
            }
            // A call by name stays direct even when the function is also a dynamic value.
            None if let Expr::FuncRef(fid) = callee
                && let Some(template) = self.index.template_of_func(*fid) =>
            {
                let identity = template.uncaptured();
                (self.types.func(identity), None)
            }
            _ => (self.eval_expr(s, callee)?, None),
        };
        let Some((arg_tys, spread)) = self.reachable_call_inputs(s, call, None)? else {
            return Ok(Ty::NEVER);
        };
        self.eval_callable(s, call, callee_ty, receiver, &arg_tys, spread)
    }

    /// A literal argument list calls a known function with its receiver and argument types.
    /// A dynamic list uses CreateListFromArrayLike before dispatch.
    pub(super) fn boxed_dispatcher(&mut self) -> FunctionTarget {
        self.facts.observe_dynamic_source(DynamicSource::BoxedCall);
        FunctionTarget::Boxed
    }

    pub(super) fn is_dynamic(&mut self, template: TemplateId, reader: InstanceId) -> bool {
        self.subscriptions.read(reader, Fact::Dynamic(template));
        self.facts.dynamic.contains(template.index())
    }

    pub(super) fn is_constructor_escaped(&mut self, class: ClassId, reader: InstanceId) -> bool {
        let mut escaped = false;
        for ancestor in self.index.ancestry(class) {
            self.subscriptions
                .read(reader, Fact::EscapedConstructor(ancestor));
            escaped |= self
                .facts
                .escaped_constructors
                .contains(ancestor.0 as usize);
        }
        escaped
    }

    pub(super) fn add_boxed_arm(&mut self, arm: DispatchArm) -> BoxedId {
        let prototype = self.index.view(arm.identity.template).function_prototype();
        self.facts.flags.homes.insert(Homes::instance(prototype));
        self.facts.flags.homes.insert(Homes::instance("Function"));
        self.boxed.push(arm)
    }

    fn dispatch_arm(
        &mut self,
        identity: FuncIdentity,
        caller: InstanceId,
        script: Option<&str>,
        link: ArmLink,
    ) -> Result<BoxedId> {
        let (template, invocation) = match script {
            Some(name) => (self.index.runtime_template(name)?, Invocation::Builtin),
            None => (identity.template, Invocation::Boxed),
        };
        let function = self.index.view(template);
        let receiver = function.takes_receiver();
        let args = vec![Ty::DYNAMIC; function.input_arity()];
        let target = self.request_instance(InstanceReq {
            invocation,
            ..InstanceReq::new(template, &args, Some(caller))
                .owner(identity.capture_owner)
                .receiver(receiver.then_some(Receiver::Object(Ty::DYNAMIC)))
        })?;
        Ok(self.add_boxed_arm(DispatchArm {
            link,
            identity,
            target,
            receiver,
        }))
    }

    /// The boxed dispatcher arm calling `identity` with dynamic arguments. Each identity has
    /// its own arm: closures of one template capture differently typed environments.
    pub(super) fn boxed_arm(
        &mut self,
        identity: FuncIdentity,
        caller: InstanceId,
    ) -> Result<BoxedId> {
        let head = self.template_uses[identity.template].arm;
        let mut link = head;
        while let Some(index) = link {
            let arm = self.boxed[index];
            if arm.identity == identity {
                return Ok(index);
            }
            let ArmLink::Capture(next) = arm.link else {
                break;
            };
            link = Some(next);
        }
        let kind = self.index.view(identity.template).kind;
        let script = match kind {
            TemplateKind::Builtin(Builtin {
                action: BoxedBuiltin::Script(name),
                ..
            }) => Some(*name),
            _ => None,
        };
        let index = self.dispatch_arm(
            identity,
            caller,
            script,
            head.map_or(ArmLink::End, ArmLink::Capture),
        )?;
        self.template_uses[identity.template].arm = Some(index);
        // A constructor's prototype is its parent constructor, which holds inherited statics,
        // and a call without `new` may run another function than `new` does.
        if matches!(
            kind,
            TemplateKind::Builtin(_) | TemplateKind::ClassMember(..)
        ) {
            self.facts.mark(Fact::Dynamic(identity.template));
        }
        if let TemplateKind::Builtin(builtin) = kind {
            if let Some(name) = builtin.parent() {
                let parent = (self.index.global_builtin(name)).ok_or_else(|| {
                    perry_wit_diagnostics::internal!("no built-in row for `{name}`")
                })?;
                self.boxed_arm(parent.uncaptured(), caller)?;
            }
            if let Some(call) = builtin.call {
                let body = self.dispatch_arm(identity, caller, Some(call), ArmLink::End)?;
                self.boxed[index].link = ArmLink::Call(body);
            }
        }
        // A boxed guest function can reach dynamic values as a getter or a method. A built-in
        // one, or a getter or setter `runtime.ts` makes for a built-in prototype, which only a
        // descriptor shows, does so once the program stores dynamic values where conversions
        // look (see [Self::place]).
        let guest =
            !matches!(kind, TemplateKind::Builtin(_)) && !self.index.in_runtime(identity.template);
        if guest || self.places_dynamic {
            self.facts
                .observe_dynamic_source(DynamicSource::CallableProperty);
        }
        Ok(index)
    }

    pub(super) fn eval_callable(
        &mut self,
        s: &mut EvalState<'h>,
        call: SourceCall<'h>,
        callee: Ty,
        receiver: Option<Ty>,
        inputs: &[Ty],
        spread: Option<usize>,
    ) -> Result<Ty> {
        let origin = CallOrigin::Source(call, spread);
        let (result, _) = self.resolve_invocation(s, callee, receiver, inputs, origin)?;
        Ok(result)
    }

    pub(super) fn resolve_invocation(
        &mut self,
        s: &mut EvalState<'h>,
        callee: Ty,
        receiver: Option<Ty>,
        inputs: &[Ty],
        invocation: CallOrigin<'h>,
    ) -> Result<(Ty, Option<CallTarget>)> {
        if callee == Ty::BOTTOM || inputs.contains(&Ty::BOTTOM) {
            return Ok((Ty::BOTTOM, None));
        }
        let (target, result) = if matches!(callee, Ty::NEVER | Ty::NULL | Ty::VOID) {
            (CallTarget::ThrowTypeError, Ty::NEVER)
        } else if let Some(identities) = self.types.func_dispatch_members(callee, true) {
            let (helper, receiver, result) =
                self.callback_dispatcher(s, callee, &identities, inputs, receiver, invocation)?;
            (FunctionTarget::Dispatcher(helper).call(receiver), result)
        } else if let TyKind::Func(identity) = self.types.kind(callee) {
            self.capture_at_call(
                identity,
                Some(s.inst),
                self.index.view(identity.template).is_async,
            );
            if !self.index.in_runtime(identity.template) {
                for &input in inputs {
                    self.invalidate_local_array(input);
                }
            }
            let (arm, result) = self.select_call_arm(s, identity, receiver, inputs, invocation)?;
            let function = if self.is_escaping_env(identity.template, s.inst) {
                FunctionTarget::Closure(arm.target)
            } else {
                FunctionTarget::Direct(arm.target)
            };
            (function.call(arm.receiver), result)
        } else if self.types.may_call(callee) {
            if let CallOrigin::Source(call, _) = invocation
                && let Some(args) = call.args.plain()
            {
                self.coerce_arguments(s.inst, args, inputs, Ty::DYNAMIC);
            } else {
                for &ty in inputs {
                    self.make_dynamic(ty);
                }
            }
            (
                self.boxed_dispatcher().call(receiver.is_some()),
                Ty::DYNAMIC,
            )
        } else {
            (CallTarget::ThrowTypeError, Ty::NEVER)
        };
        if let CallOrigin::Source(call, _) = invocation {
            self.record_site(s.inst, call.site, SiteResolution::Call(target));
        }
        Ok((result, Some(target)))
    }

    pub(super) fn call_argument_types(
        &mut self,
        s: &mut EvalState<'h>,
        args: Arguments<'h>,
    ) -> Result<Vec<Ty>> {
        Ok(self.call_inputs(s, args)?.0)
    }

    /// One input per argument, a tuple spread giving its elements and an array spread its
    /// element type, with the input of the first array spread.
    pub(super) fn call_inputs(
        &mut self,
        s: &mut EvalState<'h>,
        args: Arguments<'h>,
    ) -> Result<(Vec<Ty>, Option<usize>)> {
        let mut inputs = (Vec::new(), None);
        for (expr, spread) in Arguments::expand(args) {
            self.push_input(s, &mut inputs, expr, spread, None)?;
        }
        Ok(inputs)
    }

    pub(super) fn reachable_call_inputs(
        &mut self,
        s: &mut EvalState<'h>,
        call: SourceCall<'h>,
        context: Option<(TemplateId, Ty)>,
    ) -> Result<Option<(Vec<Ty>, Option<usize>)>> {
        let mut inputs = (Vec::new(), None);
        for (index, (expr, spread)) in Arguments::expand(call.args).enumerate() {
            if self.push_input(s, &mut inputs, expr, spread, context)? == Ty::NEVER {
                self.record_site(s.inst, call.site, SiteResolution::DivergingArgument(index));
                return Ok(None);
            }
        }
        Ok(Some(inputs))
    }

    /// Evaluate an argument into `inputs` and return its type.
    pub(super) fn push_input(
        &mut self,
        s: &mut EvalState<'h>,
        inputs: &mut (Vec<Ty>, Option<usize>),
        expr: &'h Expr,
        spread: bool,
        context: Option<(TemplateId, Ty)>,
    ) -> Result<Ty> {
        let target = context.and_then(|(template, receiver)| {
            let bound = self.index.view(template).argument_bound(inputs.0.len())?;
            let item = self.types.listed(receiver)?;
            let element = self.array_context(s.inst, receiver, item);
            match (expr, bound) {
                (Expr::Array(..), HirType::Union(arms))
                    if arms.iter().any(|arm| matches!(arm, HirType::Array(_))) =>
                {
                    Some(self.types.array(element))
                }
                (_, HirType::Named(_) | HirType::TypeVar(_) | HirType::Union(_)) => Some(element),
                _ => None,
            }
        });
        let ty = match self.literal_type(expr) {
            Some(literal) => {
                self.complete_value(s, expr, literal);
                literal
            }
            None if !spread && let Some(target) = target => {
                self.contextual_literal(s, expr, target)?
            }
            None => self.eval_expr(s, expr)?,
        };
        let (expanded, first_spread) = inputs;
        if spread && ty != Ty::BOTTOM {
            let (present, _) = self.types.strip_nullish(ty);
            let present = self.resolve_cell_read(s.inst, present);
            match self.types.kind(present) {
                TyKind::Tuple(span) => expanded.extend_from_slice(self.types.ty_slice(span)),
                _ => {
                    first_spread.get_or_insert(expanded.len());
                    let element = self
                        .iterated_element_of(s.inst, present, expr)?
                        .unwrap_or(Ty::OPEN);
                    let element = if target.is_none_or(|ty| self.types.may_be_undefined(ty)) {
                        self.element_read(s.inst, present, element)
                    } else {
                        element
                    };
                    expanded.push(element);
                }
            }
        } else {
            expanded.push(ty);
        }
        Ok(ty)
    }

    /// A spread can supply any of its elements to each remaining parameter. For an array
    /// parameter, retain the element layouts of the alternatives that are themselves arrays.
    pub(super) fn spread_parameters(
        &mut self,
        reader: InstanceId,
        inputs: &[Ty],
        spread: usize,
        view: &TemplateView<'_>,
    ) -> Vec<Ty> {
        let mut expanded = self.spread_inputs(inputs, spread, view.fixed_params());
        for (actual, param) in expanded.iter_mut().zip(view.params).skip(spread) {
            let Some(local) = self.index.local_idx(param.id) else {
                continue;
            };
            let TyKind::Array(declared) = self.types.kind(self.index.locals.rows[local].declared)
            else {
                continue;
            };
            let mut element = Ty::BOTTOM;
            for ty in self.types.alternatives(actual).to_vec() {
                let item = match self.types.array_storage_loc(ty) {
                    Some(loc) => self.read_loc(loc, reader),
                    None => match self.types.kind(ty) {
                        TyKind::Dynamic => Ty::DYNAMIC,
                        TyKind::Array(item) => item,
                        _ => continue,
                    },
                };
                if let Some(layout) = self.shared_array_element(declared, item) {
                    element = self.types.join(element, layout);
                }
            }
            if element != Ty::BOTTOM {
                *actual = self.types.array(element);
            }
        }
        expanded
    }

    /// The inputs of `width` positional parameters bound from a call whose inputs from `spread`
    /// on stand for any number of arguments: each takes one of them or `undefined`.
    pub(super) fn spread_inputs(&mut self, inputs: &[Ty], spread: usize, width: usize) -> Vec<Ty> {
        let (known, variadic) = inputs.split_at(spread.min(inputs.len()));
        let element = variadic
            .iter()
            .fold(Ty::BOTTOM, |joined, &ty| self.types.join(joined, ty));
        let optional = self.types.union(&[element, Ty::VOID]);
        let mut expanded = known.to_vec();
        expanded.resize(width.max(known.len()), optional);
        expanded
    }

    pub(super) fn check_host_arguments(
        &self,
        s: &EvalState<'h>,
        name: &str,
        inputs: &[Ty],
        offset: u32,
    ) -> Result<()> {
        if inputs.iter().any(|&ty| self.types.has_func(ty)) {
            return Err(self.annotate_expr_error(s, Diagnostic::unsupported(format!(
                "passing a callback to runtime '{name}' requires the runtime to call a guest function"
            )), offset));
        }
        Ok(())
    }

    pub(super) fn check_callback_params(
        &mut self,
        caller: InstanceId,
        target: InstanceId,
        arg_tys: &[Ty],
        byte_offset: u32,
    ) -> Result<()> {
        let target_view = self.index.view(self.instances[target].template);
        let fn_display = hir_compat::display_name(&target_view.name);
        let index = self.index;
        let resolve = target_view.kind.resolve_site().and_then(|_| {
            self.types
                .tuple_slice(self.instances[target].args)
                .first()
                .copied()
        });
        let params = target_view
            .source_params()
            .map(|param| {
                let local = index.param_local(param)?;
                Ok((param.name.as_str(), index.locals.rows[local].declared))
            })
            .chain(resolve.map(|ty| Ok(("value", ty))));
        for (param, &actual) in params.zip(arg_tys) {
            let (name, declared) = param?;
            let expected = self
                .index
                .substitute(self.types, declared, &self.type_bindings[target]);
            let TyKind::Signature {
                params,
                result: exp_ret,
                is_async,
                is_generator,
            } = self.types.kind(expected)
            else {
                continue;
            };
            // Each function the argument may be checks against the parameter.
            let idents: Vec<FuncIdentity> = match self.types.is_function_set(actual) {
                true => self.types.func_members(&actual).collect(),
                false => Vec::new(),
            };
            // A function object, as a function that dynamic storage holds is, calls dynamically.
            if idents.is_empty() {
                if !self.types.is_open(actual) && actual != Ty::DYNAMIC {
                    return Err(self.hir.locations.annotate_call(
                        diag!(
                            codes::TYPE_MISMATCH,
                            "parameter '{}' of {fn_display} requires a statically known function",
                            name
                        ),
                        byte_offset,
                    ));
                }
                continue;
            }
            let expected_inputs: Vec<_> = self
                .types
                .object_slice(params)
                .iter()
                .map(|p| p.ty)
                .collect();
            for ident in idents {
                let cb_view = self.index.view(ident.template);
                let mismatch = || {
                    self.hir.locations.annotate_call(
                        diag!(
                            codes::TYPE_MISMATCH,
                            "callback does not match parameter '{}' of {fn_display}",
                            name
                        ),
                        byte_offset,
                    )
                };
                let required = cb_view
                    .source_params()
                    .filter(|p| p.default.is_none() && !p.is_rest)
                    .count();
                if (!cb_view.is_async && is_async)
                    || cb_view.is_generator != is_generator
                    || required > expected_inputs.len()
                {
                    return Err(mismatch());
                }
                let mut inputs = expected_inputs.iter().copied();
                for cb_p in cb_view.source_params() {
                    let declared = self.types.intern_hir(self.ctx, &cb_p.ty, true);
                    if cb_p.is_rest {
                        for value in inputs.by_ref() {
                            let array = self.types.array(value);
                            if !self.types.is_open(declared) && !self.types.accepts(declared, array)
                            {
                                return Err(mismatch());
                            }
                        }
                    } else if let Some(value) = inputs.next()
                        && !self.types.is_open(declared)
                        && !self.types.accepts(declared, value)
                    {
                        return Err(mismatch());
                    }
                }
                let bound_cb = self.request_instance(
                    InstanceReq::new(
                        ident.template,
                        cb_view.accepted_inputs(&expected_inputs),
                        Some(caller),
                    )
                    .owner(ident.capture_owner)
                    .at(byte_offset),
                )?;
                if exp_ret != Ty::VOID {
                    if self.instances[bound_cb].declared_result.is_none()
                        && let std::collections::hash_map::Entry::Vacant(slot) =
                            self.callback_results.entry(bound_cb)
                    {
                        slot.insert(Ty::BOTTOM);
                        self.enqueue(bound_cb);
                    }
                    self.result_contracts.insert(ResultContract {
                        inst: bound_cb,
                        expected: exp_ret,
                        param_name: name,
                        byte_offset,
                    });
                }
            }
        }
        Ok(())
    }
}
