//! Index expression sites, locals, and control-flow regions during the HIR walk.
use super::*;
use crate::source::constructors;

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
            let annotation = scan.types.intern_hir(scan.ctx, &param.ty, true);
            let declared = if flags.contains(LocalFlags::PARAM_ANNOTATED) {
                annotation
            } else {
                scan.types.intern_hir(scan.ctx, &param.ty, false)
            };
            flags.insert(LocalFlags::PARAM);
            let local = self.ensure_local(param.id, owner, declared, flags);
            self.locals.rows[local].annotation = annotation;
        }
        for param in params {
            scan.defined_locals.insert(param.id as usize);
            if let Some(default) = &param.default {
                self.scan_expr(scan, default, owner);
                if let Expr::Closure { func_id, .. } = default
                    && let Some(tid) = self.template_of_func(*func_id)
                    && self.views[tid].js_name.is_empty()
                {
                    self.views[tid].js_name = param.name.as_str().into();
                }
            }
        }
    }

    fn record_region(&mut self, template: TemplateId, start: ExprIdx) -> RegionId {
        let sites = start..self.expressions.end();
        self.source_regions.push(SourceRegion { template, sites })
    }

    pub(super) fn scan_stmts(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        stmts: &'h [Stmt],
        owner: TemplateId,
    ) {
        let start = self.expressions.end();
        let module_root = owner == TemplateId::INIT && std::ptr::eq(stmts, self.view(owner).body);
        for stmt in stmts {
            match stmt {
                Stmt::PreallocateBoxes(ids) | Stmt::PreallocateTdzBoxes(ids) => {
                    for &id in ids {
                        self.locals.reserve(id, owner);
                    }
                }
                Stmt::Let {
                    id,
                    ty,
                    init,
                    mutable,
                    name,
                    ..
                } => {
                    let mut flags = hir_compat::declaration_flags(scan.declarations, *id);
                    if init.is_none() {
                        flags.insert(LocalFlags::DEFERRED);
                    }
                    if module_root {
                        flags.insert(LocalFlags::MODULE);
                    }
                    let declared = scan.types.intern_hir(scan.ctx, ty, flags.is_explicit());
                    let declared = if flags.is_explicit() {
                        scan.types.local_annotation(declared)
                    } else {
                        declared
                    };
                    let activation = self.locals.declaration_owner(*id, owner);
                    if activation != owner {
                        flags.insert(LocalFlags::FORWARD_CAPTURED);
                        flags.insert(LocalFlags::DEFERRED);
                    }
                    let local = self.ensure_local(*id, activation, declared, flags);
                    let own = self.locals.rows[local].owner == owner;
                    if !own && init.is_some() {
                        self.record_local_use(*id, owner, true);
                    }
                    self.locals.bind(local, name, init.as_ref());
                    self.locals.rows[local].annotation = if flags.is_explicit() {
                        declared
                    } else {
                        scan.types.intern_hir(scan.ctx, ty, true)
                    };
                    if self.locals.rows[local].owner == activation
                        && !flags.contains(LocalFlags::FOR_OF)
                    {
                        scan.bindings
                            .push((activation, SourceLocal { local, name }));
                    }
                    if let Some(init) = init {
                        if matches!(init, Expr::Null | Expr::Undefined) {
                            self.locals.rows[local]
                                .flags
                                .insert(LocalFlags::NULLISH_INIT);
                        }
                        if !mutable {
                            scan.strings.bind(local, init);
                        }
                        self.scan_expr(scan, init, owner);
                    }
                    scan.defined_locals.insert(*id as usize);
                }
                Stmt::Throw(value @ Expr::LocalGet(_)) => {
                    self.scan_operand(scan, value, owner, LocalFlags::TYPED_USE);
                }
                Stmt::Return(Some(val), _) => {
                    if matches!(val, Expr::Array(items, _) if items.is_empty()) {
                        self.returns_empty_list.insert(owner.index());
                    }
                    self.scan_expr(scan, val, owner);
                }
                _ if let Some(branch) = self.locals.dense_statements(stmt) => {
                    self.scan_stmts(scan, branch, owner)
                }
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    self.expressions.control(condition);
                    self.scan_test(scan, condition, owner);
                    self.scan_stmts(scan, then_branch, owner);
                    if let Some(else_branch) = else_branch {
                        self.scan_stmts(scan, else_branch, owner);
                    }
                }
                Stmt::While { condition, body } | Stmt::DoWhile { condition, body } => {
                    self.scan_test(scan, condition, owner);
                    self.scan_stmts(scan, body, owner);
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
                    for test in condition.iter().chain(update) {
                        self.scan_test(scan, test, owner);
                    }
                    self.scan_stmts(scan, body, owner);
                }
                Stmt::Try {
                    body,
                    catch,
                    finally,
                    ..
                } => {
                    self.scan_stmts(scan, body, owner);
                    if let Some(catch) = catch {
                        if let Some((id, _)) = &catch.param {
                            let err_ty = scan.types.named(scan.ctx, "Error");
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
                        self.scan_stmts(scan, finally, owner);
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
                    self.external_uses.extend(ids.iter().map(|&id| (owner, id)));
                }
                other => {
                    stmt_any_expr(other, &mut |e| {
                        self.scan_expr(scan, e, owner);
                        false
                    });
                }
            }
        }
        if !stmts.is_empty() {
            self.locals.index_elements(stmts, |index, position| {
                let site = self.expressions.register(index);
                self.expressions.tuple_positions.set(site, position);
            });
            let region = self.record_region(owner, start);
            self.regions
                .bodies
                .push(((stmts.as_ptr(), stmts.len()), region));
        }
    }

    fn scan_test(&mut self, scan: &mut ScanCtx<'h, '_>, expr: &'h Expr, owner: TemplateId) {
        let start = self.expressions.end();
        self.scan_expr(scan, expr, owner);
        let region = self.record_region(owner, start);
        let site = self.expressions.register(expr);
        self.regions.tests.set(site, region);
    }

    pub(super) fn scan_expr(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        expr: &'h Expr,
        owner: TemplateId,
    ) {
        self.scan_operand(scan, expr, owner, LocalFlags::INSPECT_TYPED);
    }

    fn scan_operand(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        expr: &'h Expr,
        owner: TemplateId,
        use_kind: LocalFlags,
    ) {
        let view = &mut self.views[owner];
        view.freezes_objects |= matches!(
            expr,
            Expr::ObjectFreeze(_) | Expr::ObjectSeal(_) | Expr::ObjectPreventExtensions(_)
        );
        // A generator function's body makes its generator objects; it is no constructor.
        if let Expr::LinkGeneratorPrototype {
            is_async,
            fixed_state,
            ..
        } = expr
            && (*is_async || *fixed_state)
        {
            use crate::engine::builtins::GeneratorKind::*;
            view.generator = Some(if *is_async { Async } else { Sync });
            view.constructible = false;
        }
        view.uses_class_environment |= matches!(
            expr,
            Expr::ClassEnvGet { .. }
                | Expr::ClassEnvSet { .. }
                | Expr::ClassCaptureValue { fallback: None, .. }
        ) || hir_compat::super_method(expr).is_some();
        // Any use of the `arguments` value other than its length needs the full object.
        let counted = view.argc.filter(|&arguments| {
            matches!(expr, Expr::PropertyGet { object, property, .. }
                if property == "length" && matches!(**object, Expr::LocalGet(id) if id == arguments))
        });
        if let Some(arguments) = view.argc
            && match expr {
                Expr::LocalGet(id) | Expr::LocalSet(id, _) | Expr::Update { id, .. } => {
                    *id == arguments
                }
                Expr::Closure {
                    captures,
                    mutable_captures,
                    ..
                } => captures.contains(&arguments) || mutable_captures.contains(&arguments),
                _ => false,
            }
        {
            view.argc = None;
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
            match self.local_idx(*id) {
                Some(local) if self.locals.rows[local].owner == owner => {
                    self.locals.rows[local].flags.insert(use_kind);
                }
                _ if owner != TemplateId::INIT => self.external_uses.push((owner, *id)),
                _ => {}
            }
        }
        let site = self.expressions.register(expr);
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
                .set(site, scan.types.intern_hir(scan.ctx, ty, true)),
            _ if let Some(constructor) = constructors::collection(expr)
                && !constructor.types.is_empty() =>
            {
                let args: Vec<_> = constructor
                    .types
                    .iter()
                    .map(|ty| scan.types.intern_hir(scan.ctx, ty, true))
                    .collect();
                let base = crate::shapes::TypeName::new(scan.ctx, constructor.kind.name().into());
                self.expressions.declare(
                    site,
                    SiteResolution::CollectionNew(scan.types.generic(base, &args)),
                );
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
        } else if let Some(args) = constructors::regexp(expr) {
            scan.regex_constructors.push((site, args));
        }
        match expr {
            Expr::Call { .. }
            | Expr::CallSpread { .. }
            | Expr::StaticMethodCall { .. }
            | Expr::FuncRef(_)
            | Expr::Closure { .. }
            | Expr::LocalSet(..)
            | Expr::Update { .. } => {
                self.events.push(((owner, site), expr));
            }
            Expr::New {
                class_name,
                byte_offset,
                ..
            } if class_name == "Promise" => {
                scan.promise_sites.push((
                    owner,
                    PromiseSite {
                        index: site,
                        offset: *byte_offset,
                        kind: PromiseSiteKind::New,
                    },
                ));
            }
            Expr::Await(_, byte_offset) => {
                scan.promise_sites.push((
                    owner,
                    PromiseSite {
                        index: site,
                        offset: *byte_offset,
                        kind: PromiseSiteKind::Await,
                    },
                ));
            }
            _ => {}
        }
        match expr {
            Expr::Logical { left, right, .. } => {
                self.scan_test(scan, left, owner);
                self.scan_expr(scan, right, owner);
                return;
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                self.scan_test(scan, condition, owner);
                self.scan_expr(scan, then_expr, owner);
                self.scan_expr(scan, else_expr, owner);
                return;
            }
            Expr::This | Expr::SuperMethodCall { .. } => self.views[owner].uses_this = true,
            Expr::LocalGet(id) => self.record_local_use(*id, owner, false),
            Expr::LocalSet(id, _) => {
                self.record_local_use(*id, owner, true);
            }
            Expr::Update { id, .. } => {
                self.record_local_use(*id, owner, true);
            }
            Expr::ScopedTemp { id, .. } => {
                self.ensure_local(
                    *id,
                    owner,
                    Ty::OPEN,
                    hir_compat::declaration_flags(scan.declarations, *id),
                );
            }
            Expr::Closure {
                func_id,
                params,
                body,
                captures,
                mutable_captures,
                is_async,
                is_generator,
                is_arrow,
                captures_this,
                byte_offset,
                ..
            } if let Some(signature) = hir_compat::Signature::closure(expr) => {
                self.max_func_id = self.max_func_id.max(*func_id);
                let body = crate::source::authored_body(params, body);
                let name = scan.declarations.closure_name(*func_id);
                let tid = self.add_template(TemplateView {
                    name: name.into(),
                    js_name: hir_compat::strip_module_prefix(name).into(),
                    func_id: *func_id,
                    params,
                    result: scan.types.intern_hir(scan.ctx, signature.result, true),
                    body,
                    captures,
                    type_params: signature.type_params,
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
                for (captures, mutable) in [(captures, false), (mutable_captures, true)] {
                    for &cap in captures {
                        let forward = !scan.defined_locals.contains(cap as usize);
                        scan.pending_captures.push((cap, mutable, forward));
                    }
                }
                self.scan_params(scan, params, tid);
                self.scan_stmts(scan, body, tid);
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
                );
            }
        } else if let Expr::IndexGet { object, index, .. } = expr
            && self.expressions.is_dispose_key(index)
        {
            self.scan_expr(scan, object, owner);
        } else if let Expr::StringCoerce(value) | Expr::TemplateStringCoerce(value) = expr
            && matches!(value.as_ref(), Expr::LocalGet(_))
        {
            self.scan_operand(scan, value, owner, LocalFlags::TYPED_USE);
        } else {
            walk_expr_children(expr, &mut |child| self.scan_expr(scan, child, owner));
        }
        if counted.is_some() {
            self.views[owner].argc = counted;
        }
        if let Expr::LinkGeneratorPrototype {
            is_async: true,
            obj,
            ..
        } = expr
            && let Expr::Closure { func_id, body, .. } = obj.as_ref()
            && let Some(step) = self.template_of_func(*func_id)
        {
            // Delegated return and throw can await inside the resume body itself.
            self.views[step].is_async = true;
            // Perry emits a bare global reject in the resume guard and its enclosing catch.
            // Only those two synthetic returns denote the intrinsic Promise.reject.
            for stmt in body {
                let branch = match stmt {
                    Stmt::If { then_branch, .. } => then_branch,
                    Stmt::Try {
                        catch: Some(catch), ..
                    } => &catch.body,
                    _ => continue,
                };
                if let Some(Stmt::Return(
                    Some(
                        call @ Expr::Call {
                            callee,
                            byte_end: 0,
                            ..
                        },
                    ),
                    _,
                )) = branch.last()
                    && matches!(
                        hir_compat::member(callee),
                        Some((
                            Expr::GlobalGet(0),
                            hir_compat::MemberKey::Named("reject", _)
                        ))
                    )
                    && let Some(site) = self.expressions.index(call)
                {
                    self.expressions.declare(
                        site,
                        SiteResolution::Static(crate::source::StaticMethod::Reject),
                    );
                }
            }
        }
        if let Expr::LinkGeneratorPrototype {
            obj,
            fixed_state: true,
            ..
        } = expr
            && let Expr::Closure {
                func_id, captures, ..
            } = obj.as_ref()
            && let Some(tid) = self.template_of_func(*func_id)
            && let Some(controls) = captures.get(..5).and_then(|c| c.try_into().ok())
        {
            self.views[tid].generator_controls = Some(controls);
            scan.pending_captures
                .extend(controls.map(|id| (id, true, false)));
        }
        if let Some((Expr::LocalGet(id), hir_compat::MemberKey::Computed(..), _)) =
            hir_compat::member_assignment(expr)
            && let Some(local) = self.local_idx(*id)
        {
            self.locals.rows[local]
                .flags
                .insert(LocalFlags::ELEMENT_WRITTEN);
        }
        if let Expr::ClassExprFresh { template, .. } = expr {
            scan.per_evaluation.push(template);
        }
        match expr {
            Expr::StaticFieldGet {
                class_name,
                field_name,
            }
            | Expr::StaticFieldSet {
                class_name,
                field_name,
                ..
            } => {
                scan.static_uses.push((site, class_name, field_name));
            }
            _ => {
                let member = match expr {
                    Expr::PropertyUpdate {
                        object, property, ..
                    } => Some((object.as_ref(), property.as_str())),
                    _ => hir_compat::member(expr)
                        .or_else(|| hir_compat::member_assignment(expr).map(|(o, k, _)| (o, k)))
                        .and_then(|(o, k)| Some((o, k.name()?))),
                };
                if let Some((object @ Expr::ClassRef(class), field)) = member {
                    scan.static_uses
                        .push((self.expressions.register(object), class, field));
                }
            }
        }
        if let Some(binding) = crate::wit::BoundMember::at(scan.ctx, expr, scan.decls, |key| {
            self.expressions.is_dispose_key(key)
        }) {
            match binding {
                crate::wit::BoundMember::Static(id) => self
                    .expressions
                    .declare(site, SiteResolution::ResourceCall(id)),
                crate::wit::BoundMember::Receiver(object, group) => {
                    let id = self.expressions.register(object);
                    self.expressions.receivers.set(id, group);
                }
            }
        }
    }

    fn record_local_use(&mut self, id: LocalId, user_template: TemplateId, is_write: bool) {
        if let Some(lidx) = self.local_idx(id) {
            let user_is_closure =
                is_write && matches!(self.view(user_template).kind, TemplateKind::Closure(_));
            let local = &mut self.locals.rows[lidx];
            if is_write {
                local.flags.insert(LocalFlags::REASSIGNED);
            }
            if local.owner != user_template {
                local.flags.insert(LocalFlags::CAPTURED);
                if user_is_closure {
                    local.flags.insert(LocalFlags::WRITTEN_FROM_CLOSURE);
                }
            }
        }
    }
}
