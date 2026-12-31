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

    pub(super) fn keys(self, expressions: &Expressions<'h>) -> FxHashMap<ExprIdx, Vec<&'h str>> {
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
                Some((expressions.index(expr)?, names.iter().copied().collect()))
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
        for param in params {
            let mut flags = hir_compat::declaration_flags(scan.declarations, param.id);
            flags.insert(LocalFlags::PARAM);
            let local = self.ensure_local(param.id, owner, &param.ty, flags);
            scan.bindings
                .slot(owner)
                .push((local, Binding::Parameter(param)));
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
                        let iteration = scan
                            .declarations
                            .local(*id)
                            .filter(|d| d.iteration_element)
                            .map(|_| super::super::iteration::Binding::Element);
                        if module_root && iteration.is_none() {
                            flags.insert(LocalFlags::MODULE);
                        }
                        let (activation, guarded) = self.locals.declaration(*id, owner);
                        let local = self.ensure_local(*id, activation, ty, flags);
                        if guarded {
                            self.locals[local].sharing = Sharing::Guarded(
                                scan.types.intern_name(hir_compat::display_name(name)),
                            );
                        }
                        self.locals[local].role = iteration;
                        scan.bindings
                            .slot(activation)
                            .push((local, Binding::Local(name)));
                        local
                    });
                    if existing.is_some() && !lexical {
                        // Only a repeated var initializer writes the existing binding.
                        if init.is_some() {
                            self.record_local_use(scan, *id, owner, LocalAccess::Assign);
                        }
                    } else {
                        // A generator reserves the slot in its outer activation. The
                        // lexical declaration in the resume state supplies its value.
                        let binding = &mut self.locals[local];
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
                        if binding.address.owner != owner {
                            binding.capture = Capture::BeforeDeclaration;
                            self.record_local_use(
                                scan,
                                *id,
                                owner,
                                LocalAccess::Read(LocalFlags::default()),
                            );
                        }
                    }
                    if let Some(init) = init {
                        scan.globals.bind(*id, init);
                        self.scan_expr(scan, init, owner);
                        let defined = |id: LocalId| scan.defined_locals.contains(id as usize);
                        let row = &mut self.locals[local];
                        row.initializer.get_or_insert(init);
                        if matches!(row.written, HirType::Any)
                            && !row.flags.is_explicit()
                            && !defined(*id)
                            && hir_compat::declared_source(init).is_some_and(|root| match root {
                                Expr::LocalGet(root) => defined(*root),
                                _ => true,
                            })
                        {
                            row.flags.insert(LocalFlags::TYPE_SOURCE);
                        }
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
                        if let Some((id, name)) = &catch.param {
                            let flags = hir_compat::declaration_flags(scan.declarations, *id);
                            let local = self.ensure_local(*id, owner, &HirType::Unknown, flags);
                            scan.bindings
                                .slot(owner)
                                .push((local, Binding::Local(name)));
                            scan.defined_locals.insert(*id as usize);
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
                        let local = &mut self.locals[local];
                        if local.address.owner == owner && local.flags.contains(LocalFlags::PARAM) {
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
                        self.record_local_use(
                            scan,
                            id,
                            owner,
                            LocalAccess::Read(LocalFlags::default()),
                        );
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
                .get_or_insert(crate::engine::types::GeneratorKind::Sync);
            view.constructible = false;
        }
        let super_member = hir_compat::super_member(expr);
        view.uses_class_environment |= matches!(
            expr,
            Expr::ClassEnvGet { .. }
                | Expr::ClassEnvSet { .. }
                | Expr::ClassCaptureValue { fallback: None, .. }
                | Expr::ClassMethodHome { .. }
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
        if let Expr::LocalGet(id) | Expr::LocalSet(id, _) | Expr::Update { id, .. } = expr {
            let access = match expr {
                Expr::LocalSet(_, value) if crate::engine::iteration::scales(*id, value) => {
                    LocalAccess::Scale
                }
                Expr::LocalSet(..) | Expr::Update { .. } => LocalAccess::Assign,
                _ => LocalAccess::Read(use_kind),
            };
            self.record_local_use(scan, *id, owner, access);
        }
        let site = self.expressions.register(expr);
        if let Some((object, _)) = hir_compat::member(expr) {
            let object = self.expressions.register(object);
            self.receivers.insert(object.index());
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
            | Expr::RefreshClassExprCaptures { template: name, .. }
            | Expr::ClassEnvGet {
                class_name: name, ..
            }
            | Expr::ClassCaptureValue {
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
            self.expressions.bind_name(site, id);
        }
        match expr {
            Expr::New { class_name, .. }
                if let Some(&fields) = scan.literals.get(class_name.as_str()) =>
            {
                self.expressions.object_literal(site, fields);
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
            Expr::NativeMethodCall { .. } => self.locals.index_iterator_value(expr),
            _ => {}
        }
        if let Some(method) = crate::engine::statics::StaticMethod::select(expr, scan.types) {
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
                        self.locals[local].sharing = Sharing::Guarded(scan.types.intern_name(name));
                    } else {
                        self.locals.reserve(id, TemplateId::INIT, true);
                    }
                }
                if scan.locations.has_imports() {
                    self.call_offsets.insert(site, *byte_offset);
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
            && !self.settlers.contains_key(&site)
        {
            self.expressions.declare_promise(site, type_args.first());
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
            self.settlers.insert(site, pair);
        }
        match expr {
            Expr::This | Expr::SuperMethodCall { .. } => self.views[owner].uses_this = true,
            Expr::ScopedTemp { id, value, .. } => {
                let local = self.ensure_local(
                    *id,
                    owner,
                    &HirType::Any,
                    hir_compat::declaration_flags(scan.declarations, *id),
                );
                self.locals[local].initializer = Some(value);
                scan.defined_locals.insert(*id as usize);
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
                self.locals[local].role = Some(crate::engine::iteration::Binding::Step);
                self.scan_expr(scan, obj, owner);
                if let Some(tid) = self.template_of_func(*func_id) {
                    let controls = [state, done, sent, executing];
                    self.views[tid].generator_controls = Some(controls);
                    for id in controls {
                        self.record_local_use(scan, id, tid, LocalAccess::Assign);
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
                    result: signature.result,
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
            self.locals[local].flags.insert(LocalFlags::ELEMENT_WRITTEN);
        }
        if let Some((id, kind)) = scan.decls.direct(scan.ctx, expr) {
            self.expressions
                .declare(site, SiteResolution::Import(id, kind));
        }
    }

    fn record_local_use(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        id: LocalId,
        owner: TemplateId,
        access: LocalAccess,
    ) {
        if let Some(local) = self.local_idx(id)
            && self.locals[local].address.owner == owner
        {
            self.locals[local].record_access(owner, access);
        } else if owner != TemplateId::INIT {
            let forward = !scan.defined_locals.contains(id as usize);
            scan.external_uses.push((owner, id, access, forward));
        }
    }
}
