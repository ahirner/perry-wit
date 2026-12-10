//! Call, method and constructor resolution.
use super::*;
use crate::engine::boundary::{BoxedBuiltin, Builtin};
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

impl<'h, 'a> Solver<'h, 'a> {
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
        use crate::collections::Yield;
        use perry_mir::Intrinsic::{
            CollectionSlot, NewCollectionEntry, RetireCollectionEntry, SetCollectionSlot,
        };
        if !matches!(
            op,
            CollectionSlot | SetCollectionSlot | NewCollectionEntry | RetireCollectionEntry
        ) {
            return None;
        }
        let receiver = self.types.strip_nullish(types[0]).0;
        let slot = hir_compat::collection_slot(op, args);
        match self.types.kind(receiver) {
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
    ) -> Result<Ty> {
        let mut props: Vec<crate::engine::types::ObjectProp> = Vec::new();
        for (name, expr) in pairs {
            let ty = self.eval_expr(s, expr)?;
            self.invalidate_conservative_cell(ty);
            let ty = self.escaping_type(s.inst, ty);
            // An object the runtime module makes, such as an iterator result, holds values the
            // program already reaches.
            if !self.reads_enumerable_keys(s.inst) {
                self.place(ty)?;
            }
            self.site_mut(s.inst, expr)?.erased = self
                .types
                .is_zero_sized_func(ty, &self.index.capture_free_templates);
            let ty = self.types.normalize_for_storage(self.ctx, self.decls, ty);
            let storage = if matches!(ty, Ty::VOID | Ty::NULL) {
                Ty::DYNAMIC
            } else {
                ty
            };
            // A repeated key keeps its first position and takes the last value.
            let property = self.types.property(name, storage, false);
            match props.iter_mut().find(|p| p.name == property.name) {
                Some(previous) => *previous = property,
                None => props.push(property),
            }
        }
        if props.iter().any(|p| p.ty == Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        Ok(self.types.object(&props, None))
    }

    pub(super) fn resource_result(&mut self, member: crate::wit::MemberId) -> Ty {
        member
            .signature(self.decls.world)
            .result
            .and_then(|value| {
                Some(crate::wit::WitValue {
                    ty: value.result().map_or(Some(value.ty), |r| r.ok)?,
                    ..value
                })
            })
            .map_or(Ty::VOID, |value| {
                self.types.wit_type(self.ctx, value, WitView::Reference)
            })
    }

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
            .map(|function| self.runtime_template(function))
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
        let target = self.request_instance(InstanceReq {
            invocation: Invocation::Member,
            ..InstanceReq::new(template, &inputs, Some(inst_id))
                .given(given)
                .receiver(receiver.map(|ty| Receiver::Object(self.types.widened(ty))))
                .at(site.byte_offset().unwrap_or(0))
        })?;
        let call_target = FunctionTarget::Direct(target).call(receiver.is_some());
        self.record_site(inst_id, site, SiteResolution::Call(call_target));
        let return_loc = self.instances[target].return_loc;
        Ok(self.read_loc(return_loc, inst_id))
    }

    pub(super) fn class_call(
        &mut self,
        inst_id: InstanceId,
        call: SourceCall<'h>,
        template: TemplateId,
        receiver: Option<ClassInstId>,
        inputs: &[Ty],
    ) -> Result<Ty> {
        if inputs.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let view = self.index.view(template);
        self.check_callback_params(inst_id, view, inputs, call.offset)?;
        let explicit = self.eval_type_args(inst_id, call.type_args);
        let target = self.request_instance(
            InstanceReq::new(template, view.accepted_inputs(inputs), Some(inst_id))
                .receiver(receiver.map(Receiver::Class))
                .type_args(&explicit)
                .at(call.offset),
        )?;
        let call_target = FunctionTarget::Direct(target).call(receiver.is_some());
        self.record_site(inst_id, call.site, SiteResolution::Call(call_target));
        let return_loc = self.instances[target].return_loc;
        Ok(self.read_loc(return_loc, inst_id))
    }

    pub(super) fn resolve_class_inst(
        &mut self,
        inst_id: InstanceId,
        stripped: Ty,
        byte_offset: u32,
    ) -> Result<Option<ClassInstId>> {
        match self.types.kind(stripped) {
            TyKind::ClassInst(id) => Ok(Some(id)),
            TyKind::Named(id) => self
                .decls
                .symbol(id)
                .and_then(|s| s.class_id())
                .map(|cid| self.request_class_inst(cid, &[], byte_offset, Some(inst_id)))
                .transpose(),
            _ => Ok(None),
        }
    }

    pub(super) fn eval_new(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        class_name: &str,
        args: &'h [Expr],
        type_args: &'h [HirType],
        byte_offset: u32,
    ) -> Result<Ty> {
        if let Some(fields) = self.index.expressions.literal(expr) {
            return self.eval_object_fields(
                s,
                fields.iter().zip(args).map(|(f, a)| (f.name.as_str(), a)),
            );
        }
        let class = self
            .index
            .expressions
            .symbol(self.decls, expr)
            .and_then(|s| s.class_id());
        if class_name == "Promise" && class.is_none() {
            return self.eval_new_promise(s, expr, args, type_args, byte_offset);
        }
        let arg_tys = self.eval_args(s, args)?;
        if let Some(cid) = class {
            if arg_tys.contains(&Ty::BOTTOM) {
                return Ok(Ty::BOTTOM);
            }
            let explicit = self.eval_type_args(s.inst, type_args);
            let class_inst =
                self.construct_class(cid, &arg_tys, explicit, byte_offset, Some(s.inst))?;
            for &ty in &arg_tys {
                self.mark_escaping_env(ty);
            }
            self.record_site(s.inst, expr, SiteResolution::ClassNew(class_inst));
            if self.class_insts[class_inst].prototype.is_some() {
                self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
            }
            return Ok(self.instance_type(s.inst, class_inst));
        }
        if class_name == "Array" {
            let array = self.alloc_expr_cell(s.inst, expr, CellKind::Array)?;
            if let [element] = self.eval_type_args(s.inst, type_args).as_slice() {
                self.push_into_cells(array, &[*element]);
            }
            if !matches!(arg_tys.as_slice(), [ty] if matches!(self.types.widened(*ty), Ty::NUMBER | Ty::INT32))
            {
                self.push_values(s.inst, array, args, &arg_tys);
            }
            return Ok(array);
        }
        if matches!(class_name, "ArrayBuffer" | "DataView")
            && arg_tys.iter().any(|&ty| self.may_invoke_to_primitive(ty))
        {
            self.reflective_call(s.inst, Runtime::ToPrimitive, None)?;
        }
        if class_name == "Response"
            && let Some(&init_ty) = arg_tys.get(1)
        {
            self.demand_response_init_hooks(s.inst, init_ty)?;
        }
        if let Some((op, _)) = builtins::hir_intrinsic(expr, true) {
            for (i, (arg, &ty)) in args.iter().zip(&arg_tys).enumerate() {
                if op.takes_json(i) {
                    self.record_coercion(s.inst, arg, ty, Ty::DYNAMIC);
                }
            }
        } else {
            self.check_host_arguments(s, class_name, &arg_tys, byte_offset)?;
        }
        Ok(if class_name == "SuppressedError" {
            self.types.named(self.ctx, "Error")
        } else {
            self.types.named(self.ctx, class_name)
        })
    }

    pub(super) fn construct_class(
        &mut self,
        cid: ClassId,
        arg_tys: &[Ty],
        explicit: Vec<Ty>,
        byte_offset: u32,
        caller: Option<InstanceId>,
    ) -> Result<ClassInstId> {
        let count = self.index.class(cid).declaration.type_params.len();
        let class_args = if self.index.class(cid).hierarchy {
            vec![
                Ty::DYNAMIC;
                self.index
                    .class(cid)
                    .ctor
                    .map_or(0, |id| self.index.view(id).params.len())
            ]
        } else if !explicit.is_empty() {
            explicit
        } else if count != 0 {
            let mut bindings = vec![Ty::OPEN; count];
            if let Some(ctor_tid) = self.index.class(cid).ctor {
                let ctor_view = self.index.view(ctor_tid);
                self.unify_params(
                    ctor_view.params,
                    arg_tys,
                    GenericOwner::Class(cid),
                    &mut bindings,
                    caller,
                )?;
            }
            bindings
        } else if self.index.class(cid).implicit_params {
            arg_tys.to_vec()
        } else {
            Vec::new()
        };
        let instance = self.request_class_inst(cid, &class_args, byte_offset, caller)?;
        if self.class_insts[instance].prototype.is_none()
            && let Some(reader) = caller
            && let Some(tid) = self.index.class(cid).identity_template()
            && self.is_dynamic(tid, reader)
        {
            self.class_insts[instance].prototype = Some(self.boxed_dispatcher(byte_offset));
            self.class_arm(instance)?;
            if let Some(arm) = self.class_insts[instance].boxed {
                self.boxed[arm].receiver = true;
            }
            let class = self.index.class(cid);
            for &(name, kind, template) in &class.members {
                if kind != MemberKind::Method || matches!(name, "toJSON" | "toString" | "valueOf") {
                    self.boxed_arm(template.uncaptured(), reader)?;
                }
            }
            // The constructor object holds the static fields, which any dynamic write can set.
            for &loc in &class.static_fields {
                self.write_loc(loc, Ty::DYNAMIC);
            }
            if let Some(parent) = class.parent {
                if self.index.ancestry(parent).any(|base| base == cid) {
                    return Err(Diagnostic::unsupported("cyclic class heritage"));
                }
                self.class_insts[instance].parent =
                    Some(self.construct_class(parent, &[], Vec::new(), byte_offset, caller)?);
            }
        }
        Ok(instance)
    }

    pub(super) fn class_arm(&mut self, class: ClassInstId) -> Result<()> {
        let ci = &mut self.class_insts[class];
        if ci.boxed.is_none() {
            let target = ci
                .ctor_inst
                .or(ci.initializer)
                .ok_or_else(|| perry_wit_diagnostics::internal!("missing class factory"))?;
            let arm = self.boxed.push(DispatchArm {
                next: None,
                target,
                identity: self.instances[target].identity(),
                receiver: ci.prototype.is_some(),
            });
            ci.boxed = Some(arm);
        }
        Ok(())
    }

    pub(super) fn instance_type(&mut self, reader: InstanceId, class: ClassInstId) -> Ty {
        if self
            .index
            .class(self.class_insts[class].class)
            .identity_template()
            .is_some_and(|id| self.is_dynamic(id, reader))
        {
            Ty::DYNAMIC
        } else {
            self.types.class_inst(class)
        }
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
            crate::source::Callee::Builtin(function) => {
                let Some((arg_tys, _)) = self.reachable_call_inputs(s, call)? else {
                    return Ok(Ty::NEVER);
                };
                let template = self.runtime_template(function)?;
                return self.member_call(s.inst, call.site, template, None, arg_tys);
            }
            crate::source::Callee::Static { method, .. } => {
                let arg_tys = self.call_argument_types(s, call.args)?;
                if arg_tys.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                if let Some(cid) = self
                    .index
                    .expressions
                    .symbol(self.decls, expr)
                    .and_then(|s| s.class_id())
                {
                    let tid = self.index.static_method(cid, method);
                    // A static that no class of the heritage defines is the inherited member of
                    // a built-in constructor, which the constructor's dynamic value calls.
                    if self.is_constructor_escaped(cid, s.inst)
                        || tid.is_some_and(|tid| self.index.view(tid).uses_this)
                        || (tid.is_none() && self.extends_builtin(cid))
                    {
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
                        let target = self.boxed_dispatcher(byte_offset).call(true);
                        self.record_site(s.inst, expr, SiteResolution::Call(target));
                        return Ok(Ty::DYNAMIC);
                    }
                    if let Some(tid) = tid {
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
            let arg_tys = self.eval_args(s, args)?;
            match hir_compat::runtime_call(callee, args) {
                Some(hir_compat::RuntimeCall::AppendArraySlot(_, value)) => {
                    self.push_argument(s.inst, arg_tys[0], value, arg_tys[1], false)?;
                    return Ok(Ty::VOID);
                }
                Some(hir_compat::RuntimeCall::MatchingArrays) => {
                    let Some(matches) = self.matching_array_layouts(s.inst, &arg_tys) else {
                        return Ok(Ty::BOTTOM);
                    };
                    self.record_site(s.inst, expr, SiteResolution::FoldBool(matches));
                    return Ok(self.types.boolean_literal(matches));
                }
                Some(hir_compat::RuntimeCall::CopyArraySlots(_, _)) => {
                    return Ok(self.resolve_cell_read(s.inst, arg_tys[0]));
                }
                _ => {}
            }
            if let Some(hir_compat::RuntimeCall::CaptureFree) =
                hir_compat::runtime_call(callee, args)
            {
                let known = matches!(self.types.kind(arg_tys[0]), TyKind::Regex(shape) if matches!(shape.captures, Some((0, _))));
                self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                return Ok(self.types.boolean_literal(known));
            }
            if let Some(hir_compat::RuntimeCall::RepresentedAs) =
                hir_compat::runtime_call(callee, args)
            {
                let &[ty] = arg_tys.as_slice() else {
                    return Err(Diagnostic::internal("representedAs takes one value"));
                };
                let actual = self.resolve_cell_read(s.inst, ty);
                let types = self.eval_type_args(s.inst, call.type_args);
                let &[expected] = types.as_slice() else {
                    return Err(Diagnostic::internal(
                        "representedAs requires a type argument",
                    ));
                };
                let known = actual == expected;
                self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                return Ok(self.types.boolean_literal(known));
            }
            if let Some(hir_compat::RuntimeCall::MapStorage(_)) =
                hir_compat::runtime_call(callee, args)
            {
                let storage = self.resolve_cell_read(s.inst, arg_tys[0]);
                let row =
                    builtins::iterated_element(self.ctx, self.types, storage).unwrap_or(Ty::BOTTOM);
                // A classifier that never returns needs a concrete representation for the empty Map.
                let row = if row == Ty::NEVER {
                    let values = self.types.array(Ty::DYNAMIC);
                    let row = self
                        .types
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
            if let Some(hir_compat::RuntimeCall::Iterator(_, method, array)) =
                hir_compat::runtime_call(callee, args)
            {
                let source = self.resolve_cell_read(s.inst, arg_tys[0]);
                if let Some(view) = builtins::iterator_view(self.ctx, self.types, source, method) {
                    return Ok(view);
                }
                let home = if array {
                    Home::ArrayIteratorPrototype
                } else {
                    Home::CollectionIteratorPrototype
                };
                self.record_home_read(s.inst, BuiltinRead::Exact, home);
                self.record_home_read(s.inst, BuiltinRead::Exact, Home::IteratorPrototype);
                self.record_coercion(s.inst, &args[0], source, Ty::DYNAMIC);
                return Ok(Ty::DYNAMIC);
            }
            if let Some(hir_compat::RuntimeCall::Is(class)) = hir_compat::runtime_call(callee, args)
            {
                // Whether the instance's types prove the value an instance of the class.
                let known = arg_tys
                    .first()
                    .is_some_and(|&ty| self.types.instance_test(self.ctx, ty, class) == Some(true));
                self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                return Ok(self.types.boolean_literal(known));
            }
            if let Some(hir_compat::RuntimeCall::Intrinsic(op, _)) =
                hir_compat::runtime_call(callee, args)
            {
                if let Some(result) = self.collection_intrinsic(s.inst, op, args, &arg_tys) {
                    return Ok(result);
                }
                if op == perry_mir::Intrinsic::JsonHasBrand
                    && let [_, Expr::String(class)] = args
                    && let Some(known) = self.types.instance_test(self.ctx, arg_tys[0], class)
                {
                    self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                    return Ok(self.types.boolean_literal(known));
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
            if let Some(hir_compat::RuntimeCall::Delegate(_, op)) =
                hir_compat::runtime_call(callee, args)
            {
                self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
                return Ok(if matches!(op, hir_compat::Delegate::Kind(_)) {
                    self.types.number_literal(2.0)
                } else {
                    Ty::DYNAMIC
                });
            }
            if let Some(op) = hir_compat::LiteralOp::of(name) {
                use hir_compat::LiteralOp::*;
                self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
                if op == Key
                    && arg_tys
                        .first()
                        .is_some_and(|&ty| self.may_invoke_to_primitive(ty))
                {
                    self.reflective_call(s.inst, Runtime::ToPrimitive, None)?;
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
                if op == Accessor {
                    let target = self.boxed_dispatcher(byte_offset);
                    self.record_site(s.inst, expr, SiteResolution::DynamicMember(Some(target)));
                }
                return Ok(if op == Key { Ty::DYNAMIC } else { Ty::VOID });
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
                Some(Imported::Path(op, _) | Imported::Service(op)) => {
                    return Ok(builtins::signature_result(
                        self.ctx,
                        self.types,
                        op.result_kinds(),
                    ));
                }
                Some(Imported::WriteFile) => return Ok(self.types.promise(Ty::VOID)),
                Some(Imported::Foreign(id)) => {
                    let sig = id.signature(self.decls.world);
                    let ret = sig.result.map_or(Ty::VOID, |ty| {
                        self.types.wit_type(self.ctx, ty, WitView::Reference)
                    });
                    return Ok(
                        if sig.is_async && !matches!(self.types.kind(ret), TyKind::Promise(_)) {
                            self.types.promise(ret)
                        } else {
                            ret
                        },
                    );
                }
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
                if let Some(args) = call.args.plain()
                    && let TyKind::Named(name) = self.types.kind(receiver)
                    && let Some(owner) = self.decls.resource(self.ctx, name)
                    && let Some(member) = self
                        .index
                        .expressions
                        .receiver(object)
                        .and_then(|group| group.member(self.decls.world, owner))
                {
                    self.eval_args(s, args)?;
                    self.record_site(s.inst, expr, SiteResolution::ResourceCall(member));
                    return Ok(Ty::VOID);
                }
                if let TyKind::Named(id) = self.types.kind(receiver)
                    && self.decls.resource(self.ctx, id).is_some()
                {
                    return Err(self.annotate_expr_error(s, Diagnostic::unsupported("computed method or element calls on WIT resources require a declared member"), offset));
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
        let Some((arg_tys, spread)) = self.reachable_call_inputs(s, call)? else {
            return Ok(Ty::NEVER);
        };
        self.eval_callable(s, call, callee_ty, receiver, &arg_tys, spread)
    }

    /// A literal argument list calls a known function with its receiver and argument types.
    /// A dynamic list uses CreateListFromArrayLike before dispatch.
    pub(super) fn eval_reflect_apply(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        [func, this, args]: [&'h Expr; 3],
    ) -> Result<Ty> {
        let callee = self.eval_expr(s, func)?;
        if callee == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        if let Expr::Array(items, _) = args
            && self.types.is_function_set(callee)
        {
            let receiver = self.eval_expr(s, this)?;
            let inputs = self.eval_args(s, items)?;
            let call = SourceCall {
                site: expr,
                callee: crate::source::Callee::Value(func),
                args: Arguments::Plain(items),
                type_args: &[],
                offset: expr.byte_offset().unwrap_or_default(),
            };
            return self.eval_callable(s, call, callee, Some(receiver), &inputs, None);
        }
        self.record_coercion(s.inst, func, callee, Ty::DYNAMIC);
        if self.eval_coerced(s, this, Ty::DYNAMIC)? == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        let operands = match args {
            Expr::Array(items, _) => items.as_slice(),
            list => {
                self.demand_runtime(s.inst, Runtime::ArgumentList)?;
                std::slice::from_ref(list)
            }
        };
        for operand in operands {
            if self.eval_coerced(s, operand, Ty::DYNAMIC)? == Ty::BOTTOM {
                return Ok(Ty::BOTTOM);
            }
        }
        let target = self.boxed_dispatcher(expr.byte_offset().unwrap_or_default());
        self.record_site(s.inst, expr, SiteResolution::DynamicMember(Some(target)));
        Ok(Ty::DYNAMIC)
    }

    pub(super) fn boxed_dispatcher(&mut self, offset: u32) -> FunctionTarget {
        if !self.facts.has_boxed_call {
            self.facts.has_boxed_call = true;
            self.facts.mark(Fact::HasBoxedCall);
        }
        let args = self.types.array(Ty::DYNAMIC);
        FunctionTarget::Boxed(self.intern_helper(HelperSpec::BoxedDispatcher(args), offset))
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

    /// The boxed dispatcher arm calling `identity` with dynamic arguments. Each identity has
    /// its own arm: closures of one template capture differently typed environments.
    pub(super) fn boxed_arm(
        &mut self,
        identity: FuncIdentity,
        caller: InstanceId,
    ) -> Result<BoxedId> {
        let mut link = self.boxed_templates[identity.template];
        while let Some(index) = link {
            if self.boxed[index].identity == identity {
                return Ok(index);
            }
            link = self.boxed[index].next;
        }
        let kind = self.index.view(identity.template).kind;
        // A built-in member that `runtime.ts` implements calls its function there.
        let (template, invocation) = match kind {
            TemplateKind::Builtin(Builtin {
                action: BoxedBuiltin::Script(name),
                ..
            })
            | TemplateKind::BuiltinCall(Builtin {
                call: Some(name), ..
            }) => (self.runtime_template(name)?, Invocation::Builtin),
            _ => (identity.template, Invocation::Boxed),
        };
        let function = self.index.view(template);
        let receiver = function.uses_this && !function.captures_this;
        let args = vec![Ty::DYNAMIC; function.params.len()];
        let target = self.request_instance(InstanceReq {
            invocation,
            ..InstanceReq::new(template, &args, Some(caller))
                .owner(identity.capture_owner)
                .receiver(receiver.then_some(Receiver::Object(Ty::DYNAMIC)))
        })?;
        let index = self.boxed.push(DispatchArm {
            next: self.boxed_templates[identity.template],
            identity,
            target,
            receiver,
        });
        self.boxed_templates[identity.template] = Some(index);
        // A function object reaches `Function.prototype`.
        self.facts
            .homes
            .insert(Homes::of(&[Home::FunctionPrototype]));
        // A constructor's prototype is its parent constructor, which holds inherited statics,
        // and a call without `new` may run another function than `new` does.
        if let TemplateKind::Builtin(builtin) = kind {
            if let Some(name) = builtin.parent() {
                let parent = (self.index.global_builtin(name)).ok_or_else(|| {
                    perry_wit_diagnostics::internal!("no built-in row for `{name}`")
                })?;
                self.boxed_arm(parent.uncaptured(), caller)?;
            }
            if let Some(call) = self.index.call_template(builtin) {
                self.boxed_arm(call.uncaptured(), caller)?;
            }
        }
        // A boxed guest function can reach dynamic values as a getter or a method. A built-in
        // one, or a getter or setter `runtime.ts` makes for a built-in prototype, which only a
        // descriptor shows, does so once the program stores dynamic values where conversions
        // look (see [Self::place]).
        let guest = !matches!(
            kind,
            TemplateKind::Builtin(_) | TemplateKind::BuiltinCall(_)
        ) && !self.index.in_runtime(identity.template);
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
            let (helper, receiver, result) = self.callback_dispatcher(
                s,
                callee,
                &identities,
                inputs,
                callbacks::DispatchSite::Call(receiver, invocation),
            )?;
            (FunctionTarget::Dispatcher(helper).call(receiver), result)
        } else if let TyKind::Func(identity) = self.types.kind(callee) {
            if !self.index.in_runtime(identity.template) {
                for &input in inputs {
                    self.invalidate_conservative_cell(input);
                }
            }
            let (arm, result, _) =
                self.select_call_arm(s, identity, receiver, inputs, invocation)?;
            let function = if self.is_escaping_env(identity.template, s.inst) {
                FunctionTarget::Closure(arm.target)
            } else {
                FunctionTarget::Direct(arm.target)
            };
            (function.call(arm.receiver), result)
        } else if matches!(callee, Ty::OPEN | Ty::DYNAMIC)
            || matches!(self.types.kind(callee), TyKind::Signature { .. })
            || self.types.has_func(callee)
        {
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
                self.boxed_dispatcher(invocation.offset())
                    .call(receiver.is_some()),
                Ty::DYNAMIC,
            )
        } else {
            (CallTarget::ThrowTypeError, Ty::NEVER)
        };
        if let CallOrigin::Source(call, _) = invocation {
            if let crate::source::Callee::Value(member) = call.callee
                && hir_compat::member(member).is_some()
                && (target == CallTarget::ThrowTypeError
                    || matches!(target.callee(), Some(FunctionTarget::Boxed(_))))
            {
                self.site_mut(s.inst, member)?
                    .resolution
                    .get_or_insert(SiteResolution::DynamicMember(None));
            }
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
        for (expr, spread) in args {
            self.push_input(s, &mut inputs, expr, spread)?;
        }
        Ok(inputs)
    }

    pub(super) fn reachable_call_inputs(
        &mut self,
        s: &mut EvalState<'h>,
        call: SourceCall<'h>,
    ) -> Result<Option<(Vec<Ty>, Option<usize>)>> {
        let mut inputs = (Vec::new(), None);
        for (index, (expr, spread)) in call.args.enumerate() {
            if self.push_input(s, &mut inputs, expr, spread)? == Ty::NEVER {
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
    ) -> Result<Ty> {
        if spread && let Expr::Array(items, _) = expr {
            let start = inputs.0.len();
            for item in items {
                if self.push_input(s, inputs, item, false)? == Ty::NEVER {
                    return Ok(Ty::NEVER);
                }
            }
            return Ok(self.types.tuple(&inputs.0[start..]));
        }
        let ty = match self.literal_type(expr) {
            Some(literal) => literal,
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
                        .iterated_element_of(s.inst, present)?
                        .unwrap_or(Ty::OPEN);
                    expanded.push(self.element_read(s.inst, present, element));
                }
            }
        } else {
            expanded.push(ty);
        }
        Ok(ty)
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
        target_view: &super::super::boundary::TemplateView<'h>,
        arg_tys: &[Ty],
        byte_offset: u32,
    ) -> Result<()> {
        let fn_display = hir_compat::display_name(&target_view.name);
        for (param, &actual) in target_view.params.iter().zip(arg_tys) {
            let HirType::Function(expected) = &param.ty else {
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
                            param.name
                        ),
                        byte_offset,
                    ));
                }
                continue;
            }
            for ident in idents {
                let cb_view = self.index.view(ident.template);
                let mismatch = || {
                    self.hir.locations.annotate_call(
                        diag!(
                            codes::TYPE_MISMATCH,
                            "callback does not match parameter '{}' of {fn_display}",
                            param.name
                        ),
                        byte_offset,
                    )
                };
                let required = cb_view
                    .params
                    .iter()
                    .filter(|p| p.default.is_none() && !p.is_rest)
                    .count();
                if (!cb_view.is_async && expected.is_async)
                    || cb_view.is_generator != expected.is_generator
                    || required > expected.params.len()
                {
                    return Err(mismatch());
                }
                let mut expected_param_tys = Vec::with_capacity(expected.params.len());
                for (cb_p, (_, exp_p, _)) in cb_view.params.iter().zip(&expected.params) {
                    let (exp_ty, cb_ty) = (
                        self.types.intern_hir(self.ctx, exp_p, true),
                        self.types.intern_hir(self.ctx, &cb_p.ty, true),
                    );
                    if !self.types.is_open(cb_ty) && !self.types.accepts(cb_ty, exp_ty) {
                        return Err(mismatch());
                    }
                    expected_param_tys.push(exp_ty);
                }
                let bound_cb = self.request_instance(
                    InstanceReq::new(ident.template, &expected_param_tys, Some(caller))
                        .owner(ident.capture_owner)
                        .at(byte_offset),
                )?;
                let exp_ret = self.types.intern_hir(self.ctx, &expected.return_type, true);
                if exp_ret != Ty::VOID {
                    self.result_contracts.insert(ResultContract {
                        caller,
                        parameter: param.id,
                        inst: bound_cb,
                        expected: exp_ret,
                        param_name: &param.name,
                        byte_offset,
                    });
                }
            }
        }
        Ok(())
    }
}
