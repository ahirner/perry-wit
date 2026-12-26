//! Index expression sites, locals, and control-flow regions during the HIR walk.
use super::*;
use crate::source::constructors;

/// A stored global object can reach every intrinsic unless all reads of the
/// local are named property accesses. Calling a method exposes it as `this`.
#[derive(Default)]
pub(super) struct GlobalReceivers<'h> {
    bindings: Vec<(LocalId, &'h Expr)>,
    names: Vec<(LocalId, &'h str)>,
    escapes: BitSet,
}

impl<'h> GlobalReceivers<'h> {
    fn bind(&mut self, local: LocalId, value: &'h Expr) {
        if hir_compat::global_name(value) == Some("globalThis") {
            self.bindings.push((local, value));
        }
    }

    fn observe(&mut self, expr: &'h Expr, receiver: Option<&'h str>) {
        match (expr, receiver) {
            (Expr::LocalGet(id), Some(name)) => self.names.push((*id, name)),
            (Expr::LocalSet(id, value), Some(name)) => {
                self.bind(*id, value);
                self.names.push((*id, name));
            }
            (Expr::LocalGet(id) | Expr::Update { id, .. }, _) => {
                self.escapes.insert(*id as usize);
            }
            (Expr::Call { callee, .. } | Expr::CallSpread { callee, .. }, _)
                if let Some((Expr::LocalGet(id) | Expr::LocalSet(id, _), _)) =
                    hir_compat::member(callee) =>
            {
                self.escapes.insert(*id as usize);
            }
            _ => {}
        }
    }

    pub(super) fn keys(self, index: &ModuleIndex<'h>) -> FxHashMap<ExprIdx, Vec<&'h str>> {
        let mut keys = FxHashMap::<_, BTreeSet<_>>::default();
        for &(local, _) in &self.bindings {
            if !self.escapes.contains(local as usize) {
                keys.entry(local).or_default();
            }
        }
        for (local, name) in self.names {
            if let Some(names) = keys.get_mut(&local) {
                names.insert(name);
            }
        }
        self.bindings
            .into_iter()
            .filter_map(|(local, expr)| {
                let names = keys.get(&local)?;
                Some((
                    index.expressions.index(expr)?,
                    names.iter().copied().collect(),
                ))
            })
            .collect()
    }
}

impl<'h> ModuleIndex<'h> {
    pub(super) fn scan_params(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        params: &'h [Param],
        owner: TemplateId,
    ) {
        self.register_type_params(
            scan.ctx,
            GenericOwner::Function(owner),
            self.view(owner).type_params,
        );
        for param in params {
            let mut flags = hir_compat::declaration_flags(scan.declarations, param.id);
            let annotation = scan.types.intern_hir(scan.ctx, scan.decls, &param.ty, true);
            let declared = if flags.contains(LocalFlags::PARAM_ANNOTATED) {
                annotation
            } else {
                scan.types
                    .intern_hir(scan.ctx, scan.decls, &param.ty, false)
            };
            flags.insert(LocalFlags::PARAM);
            let local = self.ensure_local(param.id, owner, declared, flags);
            scan.bindings
                .slot(owner)
                .push((local, Binding::Parameter(param)));
            self.locals.rows[local].annotation = annotation;
            scan.defined_locals.insert(param.id as usize);
        }
    }

    pub(super) fn scan_stmts(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        stmts: &'h [Stmt],
        owner: TemplateId,
    ) {
        let module_root = owner == TemplateId::INIT && std::ptr::eq(stmts, self.view(owner).body);
        for stmt in stmts {
            match stmt {
                Stmt::PreallocateBoxes(ids) | Stmt::PreallocateTdzBoxes(ids) => {
                    for &id in ids {
                        self.locals.reserve(
                            id,
                            owner,
                            matches!(stmt, Stmt::PreallocateTdzBoxes(_)),
                        );
                    }
                }
                Stmt::Let {
                    id,
                    ty,
                    init,
                    name,
                    lexical,
                    mutable,
                    ..
                } => {
                    let existing = self.local_idx(*id);
                    let local = existing.unwrap_or_else(|| {
                        let mut flags = hir_compat::declaration_flags(scan.declarations, *id);
                        let iteration = scan.declarations.local(*id).and_then(|d| d.iteration);
                        if module_root && iteration.is_none() {
                            flags.insert(LocalFlags::MODULE);
                        }
                        let ty_id =
                            scan.types
                                .intern_hir(scan.ctx, scan.decls, ty, flags.is_explicit());
                        let declared = if flags.is_explicit() {
                            scan.types.local_annotation(ty_id)
                        } else {
                            ty_id
                        };
                        let (activation, guarded) = self.locals.declaration(*id, owner);
                        let local = self.ensure_local(*id, activation, declared, flags);
                        if guarded {
                            self.locals.rows[local].sharing = Sharing::Guarded(
                                scan.types.intern_name(hir_compat::display_name(name)),
                            );
                        }
                        if !flags.is_explicit() {
                            let inferred = scan.types.intern_hir(scan.ctx, scan.decls, ty, true);
                            let read = init.as_ref().filter(|_| inferred == Ty::OPEN);
                            self.locals.rows[local].annotation = read
                                .and_then(|init| self.annotated_type(scan, init))
                                .unwrap_or(inferred);
                        }
                        self.locals.rows[local].role = iteration;
                        scan.bindings
                            .slot(activation)
                            .push((local, Binding::Local(name)));
                        local
                    });
                    if existing.is_some() && !lexical {
                        // Only a repeated var initializer writes the existing binding.
                        if init.is_some() {
                            self.record_local_use(scan, *id, owner, Access::Assign);
                        }
                    } else {
                        // A generator reserves the slot in its outer activation. The
                        // lexical declaration in the resume state supplies its value.
                        let binding = &mut self.locals.rows[local];
                        binding.initial = match init {
                            None => InitialValue::Undefined,
                            Some(Expr::Undefined) if *mutable && !lexical => {
                                InitialValue::Undefined
                            }
                            // HIR uses undefined for both `let x;` and `let x = undefined;`.
                            // A synthesized capture array is itself initialized in either case.
                            Some(Expr::Undefined) => scan
                                .declarations
                                .local(*id)
                                .map_or(InitialValue::Supplied, |d| d.initial),
                            Some(_) => InitialValue::Supplied,
                        };
                        if binding.owner != owner {
                            binding.capture = Capture::BeforeDeclaration;
                            self.record_local_use(
                                scan,
                                *id,
                                owner,
                                Access::Read(LocalFlags::default()),
                            );
                        }
                    }
                    if let Some(init) = init {
                        scan.globals.bind(*id, init);
                        self.scan_expr(scan, init, owner);
                    }
                    scan.defined_locals.insert(*id as usize);
                }
                Stmt::Throw(value @ Expr::LocalGet(_)) => {
                    self.scan_operand(scan, value, owner, LocalFlags::TYPED_USE, None);
                }
                Stmt::Return(Some(val), _) => {
                    self.scan_expr(scan, val, owner);
                }
                _ if let Some(branch) = self.locals.normalized_statements(stmt) => {
                    self.scan_stmts(scan, branch, owner)
                }
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    self.expressions.control(condition);
                    self.scan_expr(scan, condition, owner);
                    self.scan_stmts(scan, then_branch, owner);
                    if let Some(else_branch) = else_branch {
                        self.scan_stmts(scan, else_branch, owner);
                    }
                }
                Stmt::While { condition, body } | Stmt::DoWhile { condition, body } => {
                    self.scan_loop(scan, owner, stmt, body, [condition]);
                }
                Stmt::For {
                    init,
                    condition,
                    update,
                    body,
                } => {
                    if let Some(init) = init {
                        self.scan_stmts(scan, std::slice::from_ref(init), owner);
                    }
                    self.scan_loop(scan, owner, stmt, body, condition.iter().chain(update));
                }
                Stmt::Try {
                    body,
                    catch,
                    finally,
                    ..
                } => {
                    let start = self.expressions.end();
                    self.scan_stmts(scan, body, owner);
                    let end = self.expressions.end();
                    if let Some(catch) = catch {
                        if let Some((id, _)) = &catch.param {
                            let err_ty = scan.types.native(Home::ErrorPrototype);
                            self.ensure_local(
                                *id,
                                owner,
                                err_ty,
                                hir_compat::declaration_flags(scan.declarations, *id),
                            );
                        }
                        self.scan_stmts(scan, &catch.body, owner);
                    }
                    if let Some(finally) = finally {
                        self.expressions
                            .write_range(stmt, start, self.expressions.end());
                        self.scan_stmts(scan, finally, owner);
                    } else {
                        self.expressions.write_range(stmt, start, end);
                    }
                }
                Stmt::Switch {
                    discriminant,
                    cases,
                    ..
                } => {
                    if let Expr::LocalGet(id) = discriminant
                        && let Some(local) = self.local_idx(*id)
                    {
                        let local = &mut self.locals.rows[local];
                        if local.owner == owner && local.flags.contains(LocalFlags::PARAM) {
                            local.flags.insert(LocalFlags::SWITCH_PARAMETER);
                        }
                    }
                    self.scan_expr(scan, discriminant, owner);
                    for case in cases {
                        if let Some(test) = &case.test {
                            self.expressions.control(test);
                            self.scan_expr(scan, test, owner);
                        }
                        self.scan_stmts(scan, &case.body, owner);
                    }
                }
                Stmt::Labeled { body, .. } => {
                    self.scan_stmts(scan, std::slice::from_ref(body), owner)
                }
                Stmt::ReleaseBoxes(ids) => {
                    for &id in ids {
                        self.record_local_use(scan, id, owner, Access::Read(LocalFlags::default()));
                    }
                }
                other => {
                    stmt_any_expr(other, &mut |e| {
                        self.scan_expr(scan, e, owner);
                        false
                    });
                }
            }
            self.locals.index_definition(stmt, &mut scan.class_captures);
        }
        self.locals.index_elements(stmts);
    }

    fn scan_loop(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        owner: TemplateId,
        stmt: &'h Stmt,
        body: &'h [Stmt],
        header: impl IntoIterator<Item = &'h Expr>,
    ) {
        let start = self.expressions.end();
        for expr in header {
            self.scan_expr(scan, expr, owner);
        }
        self.scan_stmts(scan, body, owner);
        self.expressions
            .write_range(stmt, start, self.expressions.end());
    }

    pub(super) fn scan_expr(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        expr: &'h Expr,
        owner: TemplateId,
    ) {
        self.scan_operand(scan, expr, owner, LocalFlags::INSPECT_TYPED, None);
    }

    pub(super) fn annotated_type(&self, scan: &mut ScanCtx<'h, '_>, expr: &Expr) -> Option<Ty> {
        if let Expr::LocalGet(id) = expr {
            let local = self.locals.row(*id)?;
            return if local.declared_dynamic() {
                Some(Ty::DYNAMIC)
            } else {
                Some(local.annotation).filter(|&ty| ty != Ty::OPEN)
            };
        }
        if let Expr::Call { callee, .. } = expr {
            if let Expr::FuncRef(id) = callee.as_ref() {
                let view = self.view(self.template_of_func(*id)?);
                return view.explicit_return.then_some(view.result);
            }
            let callee = self.annotated_type(scan, callee)?;
            return match scan.types.kind(callee) {
                crate::engine::types::TyKind::Signature { result, .. } => Some(result),
                _ => None,
            };
        }
        let (object, key) = hir_compat::member(expr)?;
        let object = self.annotated_type(scan, object)?;
        let (ctx, decls) = (scan.ctx, scan.decls);
        let member = match key {
            hir_compat::MemberKey::Named(name, _) => {
                crate::engine::builtins::property_type(ctx, decls, scan.types, object, name)
            }
            hir_compat::MemberKey::Computed(index, _) => {
                let position = hir_compat::tuple_position(index);
                crate::engine::builtins::index_type(ctx, decls, scan.types, object, position)
            }
        }?;
        Some(if member == Ty::OPEN {
            Ty::DYNAMIC
        } else {
            member
        })
    }

    fn scan_operand(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        expr: &'h Expr,
        owner: TemplateId,
        use_kind: LocalFlags,
        receiver: Option<&'h str>,
    ) {
        scan.globals.observe(expr, receiver);
        let view = &mut self.views[owner];
        view.freezes_objects |= matches!(
            expr,
            Expr::ObjectFreeze(_) | Expr::ObjectSeal(_) | Expr::ObjectPreventExtensions(_)
        );
        // A generator function's body makes its generator objects; it is no constructor.
        if let Expr::LinkGeneratorPrototype {
            fixed_state: true, ..
        } = expr
        {
            view.generator
                .get_or_insert(crate::engine::builtins::GeneratorKind::Sync);
            view.constructible = false;
        }
        let super_member = hir_compat::super_member(expr);
        view.uses_class_environment |= matches!(
            expr,
            Expr::ClassEnvGet { .. }
                | Expr::ClassEnvSet { .. }
                | Expr::ClassCaptureValue { fallback: None, .. }
        ) || super_member.is_some()
            || hir_compat::PrivateName::of(expr).is_some();
        // Any use of the `arguments` value other than its length needs the full object.
        let counted = view.arguments.filter(|&use_| {
            let ArgumentsUse::Count(arguments) = use_ else { return false; };
            matches!(expr, Expr::PropertyGet { object, property, .. }
                if property == "length" && matches!(**object, Expr::LocalGet(id) if id == arguments))
        });
        if let Some(ArgumentsUse::Count(arguments)) = view.arguments
            && matches!(expr,Expr::LocalGet(id) | Expr::LocalSet(id, _) | Expr::Update{id,..} if *id==arguments)
        {
            view.arguments = Some(ArgumentsUse::Object(arguments));
        }
        if let Expr::LocalGet(id)
        | Expr::LocalSet(id, _)
        | Expr::Update { id, .. }
        | Expr::ArrayPush { array_id: id, .. }
        | Expr::ArrayPushSpread { array_id: id, .. }
        | Expr::ArrayUnshift { array_id: id, .. }
        | Expr::ArraySplice { array_id: id, .. }
        | Expr::ArrayCopyWithin { array_id: id, .. }
        | Expr::ArrayPop(id)
        | Expr::ArrayShift(id)
        | Expr::SetAdd { set_id: id, .. } = expr
        {
            let access = match expr {
                Expr::LocalSet(..) | Expr::Update { .. } => Access::Assign,
                _ => Access::Read(use_kind),
            };
            self.record_local_use(scan, *id, owner, access);
        }
        let site = self.expressions.register(expr);
        if let Some((object, _)) = hir_compat::member(expr) {
            scan.receivers.push((site, object));
        }
        let name = match expr {
            Expr::ExternFuncRef { name, .. }
            | Expr::StaticFieldSet {
                class_name: name, ..
            }
            | Expr::StaticFieldGet {
                class_name: name, ..
            }
            | Expr::RegisterClassCaptures {
                class_name: name, ..
            }
            | Expr::New {
                class_name: name, ..
            } => Some(name.as_str()),
            expr if let Some((name, _)) = hir_compat::class_op(expr) => Some(name),
            _ if super_member.is_some_and(|member| member.home.is_none()) => scan.static_home,
            _ => crate::source::SourceCall::of(expr).and_then(|call| match call.callee {
                crate::source::Callee::Static { class, .. } => Some(class),
                _ => None,
            }),
        };
        if let Some(name) = name {
            let id = crate::shapes::TypeName::new(scan.ctx, name.into());
            self.expressions.symbols.set(site, id);
        }
        match expr {
            Expr::New { class_name, .. }
                if let Some(&fields) = scan.literals.get(class_name.as_str()) =>
            {
                self.expressions.literals.set(site, fields)
            }
            Expr::PropertyGet {
                object,
                property,
                byte_offset,
                ..
            } if let Expr::ExternFuncRef { name, .. } = object.as_ref()
                && scan.locations.is_javascript(*byte_offset)
                && let Some(resource) = scan.decls.resource(
                    scan.ctx,
                    crate::shapes::TypeName::new(scan.ctx, name.into()),
                )
                && scan.decls.world.absent_static(resource, property) =>
            {
                self.expressions
                    .declare(site, SiteResolution::Literal(&Expr::Undefined));
            }
            Expr::JsonParseTyped { ty, .. } => self
                .expressions
                .annotations
                .set(site, scan.types.type_argument(scan.ctx, scan.decls, ty)),
            _ if let Some(constructor) = constructors::collection(expr)
                && !constructor.types.is_empty() =>
            {
                let args: Vec<_> = constructor
                    .types
                    .iter()
                    .map(|ty| scan.types.type_argument(scan.ctx, scan.decls, ty))
                    .collect();
                let base = crate::shapes::TypeName::new(scan.ctx, constructor.name.into());
                self.expressions
                    .annotations
                    .set(site, scan.types.generic(base, &args));
            }
            Expr::NativeMethodCall { .. } => self.locals.index_iterator_value(expr),
            _ => {}
        }
        if let Some(method) = crate::source::StaticMethod::select(expr, scan.types) {
            self.expressions
                .declare(site, SiteResolution::Static(method));
        }
        if let Expr::RegExp { pattern, flags } = expr {
            let literal = perry_mir::RegexLiteral::intern(scan.ctx, pattern.clone(), flags.clone());
            self.expressions
                .declare(site, SiteResolution::Regex(Some(literal)));
        } else if constructors::regexp(expr).is_some() {
            self.expressions.declare(site, SiteResolution::Regex(None));
        }
        match expr {
            Expr::Call { byte_offset, .. }
            | Expr::CallSpread { byte_offset, .. }
            | Expr::StaticMethodCall { byte_offset, .. } => {
                if let Some((id, name, _)) = hir_compat::checked_local(expr) {
                    if let Some(local) = self.local_idx(id) {
                        self.locals.rows[local].sharing =
                            Sharing::Guarded(scan.types.intern_name(name));
                    } else {
                        self.locals.reserve(id, TemplateId::INIT, true);
                    }
                }
                if scan.locations.has_imports() {
                    self.call_offsets.set(site, *byte_offset);
                }
            }
            _ => {}
        }
        if let Expr::New {
            class_name,
            byte_offset,
            type_args,
            ..
        } = expr
            && class_name == "Promise"
            && self.settlers.get(site).is_none()
        {
            if let Some(ty) = type_args.first() {
                self.expressions
                    .annotations
                    .set(site, scan.types.type_argument(scan.ctx, scan.decls, ty));
            }
            let offset = *byte_offset;
            use perry_mir::SettleKind;
            let pair = [
                (SettleKind::Fulfill, "resolve"),
                (SettleKind::Reject, "reject"),
            ]
            .map(|(kind, name)| {
                self.add_template(TemplateView::synthetic(
                    TemplateKind::Settler { kind, site, offset },
                    name,
                ))
            });
            self.settlers.set(site, pair);
        }
        match expr {
            Expr::This | Expr::SuperMethodCall { .. } => self.views[owner].uses_this = true,
            Expr::ScopedTemp { id, .. } => {
                self.ensure_local(
                    *id,
                    owner,
                    Ty::OPEN,
                    hir_compat::declaration_flags(scan.declarations, *id),
                );
            }
            Expr::LinkGeneratorPrototype {
                obj,
                fixed_state: true,
                ..
            } if let Expr::Closure {
                func_id, captures, ..
            } = obj.as_ref()
                && let &[state, done, sent, executing, step, ..] = captures.as_slice()
                && let Some(local) = self.local_idx(step) =>
            {
                self.locals.rows[local].role = Some(hir_compat::Binding::Step);
                self.scan_expr(scan, obj, owner);
                if let Some(tid) = self.template_of_func(*func_id) {
                    let controls = [state, done, sent, executing];
                    self.views[tid].generator_controls = Some(controls);
                    for id in controls {
                        self.record_local_use(scan, id, tid, Access::Assign);
                    }
                }
                return;
            }
            Expr::Closure {
                func_id,
                params,
                body,
                is_async,
                is_generator,
                is_arrow,
                captures_this,
                byte_offset,
                ..
            } if let Some(signature) = hir_compat::Signature::closure(expr) => {
                self.max_func_id = self.max_func_id.max(*func_id);
                let name = scan.declarations.closure_name(*func_id);
                let tid = self.add_template(TemplateView {
                    name: name.into(),
                    js_name: hir_compat::strip_module_prefix(name).into(),
                    func_id: *func_id,
                    params,
                    result: scan
                        .types
                        .intern_hir(scan.ctx, scan.decls, signature.result, true),
                    body,
                    type_params: signature.type_params,
                    generator: signature.generator,
                    is_async: *is_async,
                    is_generator: *is_generator,
                    constructible: !*is_arrow
                        && !*is_async
                        && !*is_generator
                        && !scan.declarations.is_method_at(*byte_offset),
                    captures_this: *captures_this,
                    explicit_return: !matches!(
                        signature.result,
                        perry_hir::types::Type::Any | perry_hir::types::Type::Unknown
                    ),
                    ..TemplateView::synthetic(TemplateKind::Closure(site), "")
                });
                self.layouts[tid].closure_owner = Some(owner);
                self.set_func_template(*func_id, tid);
                self.scan_params(scan, params, tid);
                self.scan_stmts(scan, body, tid);
                self.views[owner].uses_class_environment |= self.views[tid].uses_class_environment;
                let lexical_this = *captures_this || (*is_arrow && self.views[tid].uses_this);
                self.views[tid].captures_this = lexical_this;
                if lexical_this {
                    self.views[owner].uses_this = true;
                }
                return;
            }
            _ => {}
        }
        if let Expr::Call { callee, args, .. } = expr
            && let Expr::FuncRef(id) = callee.as_ref()
            && let Some(target) = self.template_of_func(*id)
        {
            let params = self.view(target).params;
            self.scan_expr(scan, callee, owner);
            for (position, arg) in args.iter().enumerate() {
                let dynamic = matches!(arg, Expr::LocalGet(_))
                    && params.get(position).is_some_and(|param| {
                        !param.is_rest
                            && matches!(
                                param.ty,
                                perry_hir::types::Type::Any | perry_hir::types::Type::Unknown
                            )
                            && hir_compat::declaration_flags(scan.declarations, param.id)
                                .contains(LocalFlags::PARAM_ANNOTATED)
                    });
                self.scan_operand(
                    scan,
                    arg,
                    owner,
                    if dynamic {
                        LocalFlags::DYNAMIC_USE
                    } else if params.get(position).is_none_or(|param| {
                        param.is_rest
                            || hir_compat::declaration_flags(scan.declarations, param.id)
                                .contains(LocalFlags::PARAM_ANNOTATED)
                    }) {
                        LocalFlags::INSPECT_TYPED
                    } else {
                        LocalFlags::TYPED_USE
                    },
                    None,
                );
            }
        } else if let Expr::IndexGet { object, index, .. } = expr
            && self.expressions.is_dispose_key(index)
        {
            self.scan_expr(scan, object, owner);
        } else if let Some(reference) = hir_compat::Reference::of(expr) {
            // The HIR of an ordinary assignment also contains a clone of its receiver.
            self.scan_operand(
                scan,
                reference.object,
                owner,
                LocalFlags::INSPECT_TYPED,
                reference.key.name(),
            );
            for operand in reference.operands().skip(1) {
                self.scan_expr(scan, operand, owner);
            }
        } else if let Expr::StringCoerce(value) | Expr::TemplateStringCoerce(value) = expr
            && matches!(value.as_ref(), Expr::LocalGet(_))
        {
            self.scan_operand(scan, value, owner, LocalFlags::TYPED_USE, None);
        } else {
            let outer = scan.static_home;
            if let Expr::StaticFieldSet { class_name, .. }
            | Expr::ClassExprFresh {
                template: class_name,
                ..
            } = expr
            {
                scan.static_home = Some(class_name);
            }
            walk_expr_children(expr, &mut |child| self.scan_expr(scan, child, owner));
            scan.static_home = outer;
        }
        if counted.is_some() {
            self.views[owner].arguments = counted;
        }
        scan.class_captures.register(expr);
        if let Expr::ClassExprFresh { template, .. } = expr {
            scan.per_evaluation.push(template);
        }
        if let Some((object, class, field, _)) = hir_compat::static_slot(expr) {
            scan.static_uses
                .push((self.expressions.register(object), class, field));
        } else if let Some(reference) = hir_compat::Reference::of(expr)
            && reference.writes()
            && matches!(reference.key, hir_compat::MemberKey::Computed(..))
            && let Expr::LocalGet(id) = reference.object
            && let Some(local) = self.local_idx(*id)
        {
            self.locals.rows[local]
                .flags
                .insert(LocalFlags::ELEMENT_WRITTEN);
        }
        if let Some((id, kind)) = crate::wit::MemberId::direct(scan.ctx, expr, scan.decls) {
            self.expressions
                .declare(site, SiteResolution::Import(id, kind));
        }
    }

    fn record_local_use(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        id: LocalId,
        owner: TemplateId,
        access: Access,
    ) {
        if let Some(local) = self.local_idx(id)
            && self.locals.rows[local].owner == owner
        {
            self.locals.rows[local].record_access(owner, access);
        } else if owner != TemplateId::INIT {
            let forward = !scan.defined_locals.contains(id as usize);
            scan.external_uses.push((owner, id, access, forward));
        }
    }
}
