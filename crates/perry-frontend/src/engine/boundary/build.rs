//! Assemble the lexical index and close over capture, frame and promise sites.
use super::*;

impl<'h> ModuleIndex<'h> {
    pub(crate) fn build(
        ctx: &Context,
        bodies: &'h crate::source::Bodies,
        declarations: &'h crate::source::ModuleDeclarations,
        locations: &crate::hir_compat::Locations<'_>,
        decls: &crate::shapes::Declarations<'h>,
        types: &mut TypeTable,
    ) -> Self {
        let local_ids = declarations.locals.len().max(1);
        let mut idx = Self {
            functions: Vec::with_capacity(bodies.functions.len() + 1),
            ..Self::default()
        };
        idx.expressions.dispose_aliases = &bodies.dispose_aliases;
        idx.locals.ids.resize(local_ids, None);
        let init_tid = idx.add_template(TemplateView {
            body: &bodies.init,
            is_async: declarations.has_top_level_await,
            ..TemplateView::synthetic(TemplateKind::ModuleInit, "<init>")
        });
        debug_assert_eq!(init_tid, TemplateId::INIT);
        for builtin in BUILTINS
            .iter()
            .filter(|row| !matches!(row.key, BuiltinKey::Field(_)))
        {
            idx.add_template(TemplateView {
                result: Ty::DYNAMIC,
                constructible: builtin.constructible,
                ..TemplateView::synthetic(TemplateKind::Builtin(builtin), builtin.key.name())
            });
        }
        idx.builtin_templates_end = idx.views.len();
        for builtin in BUILTINS.iter().filter(|builtin| builtin.call.is_some()) {
            let kind = TemplateKind::BuiltinCall(builtin);
            idx.add_template(TemplateView {
                result: Ty::DYNAMIC,
                ..TemplateView::synthetic(kind, builtin.key.name())
            });
        }
        let mut scan = ScanCtx {
            locations,
            decls,
            strings: Default::default(),
            static_uses: Vec::new(),
            per_evaluation: Vec::new(),
            literals: bodies
                .classes
                .iter()
                .filter(|c| hir_compat::is_object_literal(&c.name))
                .map(|c| (c.name.as_str(), c.fields.as_slice()))
                .collect(),
            regex_constructors: Vec::new(),
            ctx,
            declarations,
            types,
            promise_sites: Vec::new(),
            bindings: Vec::new(),
            defined_locals: BitSet::default(),
            pending_captures: Vec::new(),
        };
        idx.scan_stmts(&mut scan, &bodies.init, init_tid);

        for f in &bodies.functions {
            let tid = idx.register_member(
                &mut scan,
                TemplateKind::Function,
                f,
                locations.has_explicit_return(&f.name),
            );
            if let Some(name) = crate::modules::runtime_member(&f.name) {
                idx.runtime_functions.entry(name).or_insert(tid);
            }
            let stripped = hir_compat::strip_module_prefix(&f.name);
            let js_name = if !locations.has_authored_function(&f.name)
                && let Some(rest) = stripped.strip_prefix("__obj_method_")
                && let Some((key, suffix)) = rest.rsplit_once('_')
                && suffix.parse::<u32>().ok() == Some(f.id)
            {
                if key
                    .strip_prefix("computed_")
                    .is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
                {
                    ""
                } else {
                    key
                }
            } else {
                stripped
            };
            idx.views[tid].js_name = js_name.into();
        }

        for class in &bodies.classes {
            let Some(cid) = ClassId::of(class) else {
                continue;
            };
            idx.classes.insert(
                cid,
                ClassInfo {
                    declaration: class,
                    ty: scan.types.named(scan.ctx, &class.name),
                    field_init: None,
                    ctor: None,
                    implicit_params: class
                        .constructor
                        .iter()
                        .chain(&class.methods)
                        .flat_map(|f| &f.params)
                        .any(|p| {
                            hir_compat::declaration_flags(scan.declarations, p.id)
                                .implicit_parameter(p)
                        }),
                    direct_constructor: hir_compat::direct_constructor(class),
                    parent: None,
                    hierarchy: crate::source::has_parent(class),
                    fields: class
                        .fields
                        .iter()
                        .map(|f| (f, scan.types.intern_hir(ctx, &f.ty, true)))
                        .collect(),
                    members: Vec::new(),
                    statics: Vec::new(),
                    static_fields: Vec::new(),
                    per_evaluation: false,
                },
            );
            idx.register_type_params(scan.ctx, GenericOwner::Class(cid), &class.type_params);
            let class_js_name: &'h str = match scan.declarations.class_name(cid.0) {
                Some(name) => hir_compat::display_name(name),
                None if class.name.starts_with("__anon_class_") => "",
                None => hir_compat::display_name(&class.name),
            };
            let mut initializers = class
                .fields
                .iter()
                .filter_map(|field| field.init.as_ref())
                .peekable();
            if class.constructor.is_none() || initializers.peek().is_some() {
                let owner = idx.add_template(TemplateView {
                    js_name: class_js_name.into(),
                    ..TemplateView::synthetic(TemplateKind::FieldInitializers(cid), &class.name)
                });
                idx.classes[&cid].field_init = Some(owner);
                for init in initializers {
                    idx.scan_expr(&mut scan, init, owner);
                }
            }
            idx.classes[&cid].ctor = class.constructor.as_ref().map(|c| {
                let tid =
                    idx.register_member(&mut scan, TemplateKind::ClassConstructor(cid), c, false);
                idx.views[tid].js_name = class_js_name.into();
                tid
            });
            let mut register = |kind, function, prefix: &str, key: &'h str| {
                let name = format!("{}::{prefix}{key}", class.name);
                let tid = idx.register_member(
                    &mut scan,
                    kind,
                    function,
                    locations.has_explicit_return(&name),
                );
                idx.views[tid].name = name.into();
                idx.views[tid].js_name = match kind {
                    TemplateKind::ClassMember(_, MemberKind::Getter) => format!("get {key}").into(),
                    TemplateKind::ClassMember(_, MemberKind::Setter) => format!("set {key}").into(),
                    _ => key.into(),
                };
                match kind {
                    TemplateKind::ClassMember(_, member) => {
                        idx.classes[&cid].members.push((key, member, tid));
                    }
                    TemplateKind::ClassStaticMethod(_) => {
                        idx.classes[&cid].statics.push((key, tid))
                    }
                    _ => {}
                }
            };
            use MemberKind::{Getter, Method, Setter};
            use TemplateKind::{ClassMember, ClassStaticMethod};
            for (methods, kind) in [
                (&class.methods, ClassMember(cid, Method)),
                (&class.static_methods, ClassStaticMethod(cid)),
            ] {
                for method in methods {
                    register(kind, method, "", &method.name);
                }
            }
            for (methods, kind, prefix) in [
                (&class.getters, ClassMember(cid, Getter), "get_"),
                (&class.setters, ClassMember(cid, Setter), "set_"),
            ] {
                for (name, method) in methods {
                    register(kind, method, prefix, name);
                }
            }
            for member in &class.computed_members {
                idx.register_member(
                    &mut scan,
                    TemplateKind::ClassMember(cid, member.kind),
                    &member.function,
                    false,
                );
            }
        }

        let class_named = |name: &str| {
            decls
                .symbol(crate::shapes::TypeName::new(ctx, name.into()))?
                .class_id()
        };
        let mut aliases = idx.locals.rows.filled(None);
        let class_value = |expr: &Expr, aliases: &IdxVec<LocalIdx, Option<ClassId>>| match expr {
            Expr::ClassRef(name) => class_named(name),
            Expr::LocalGet(id) => idx.locals.index(*id).and_then(|local| aliases[local]),
            _ => None,
        };
        for stmt in &bodies.init {
            if let Stmt::Let {
                id,
                init: Some(value),
                ..
            } = stmt
                && let Some(local) = idx.local_idx(*id)
                && !idx.locals.rows[local].flags.intersects(LocalFlags::WRITTEN)
            {
                aliases[local] = class_value(value, &aliases);
            }
        }
        for decl in &bodies.classes {
            if let Some(id) = ClassId::of(decl) {
                let parent = decl
                    .extends
                    .map(ClassId)
                    .or_else(|| {
                        decl.extends_expr
                            .as_deref()
                            .and_then(|expr| class_value(expr, &aliases))
                    })
                    .or_else(|| decl.extends_name.as_deref().and_then(class_named));
                if let Some(parent) = parent.filter(|p| idx.classes.contains_key(p)) {
                    idx.classes[&id].parent = Some(parent);
                    idx.classes[&parent].hierarchy = true;
                }
            }
        }
        let mut static_fields = HashMap::new();
        let mut class_fields = Vec::new();
        for (&cid, class) in &idx.classes {
            for field in &class.declaration.static_fields {
                let declared = scan.types.intern_hir(scan.ctx, &field.ty, true);
                // Values decide the type of a field whose annotation admits a function.
                let loc = idx.location_types.push(
                    if declared == Ty::OPEN || scan.types.annotates_function(declared) {
                        Ty::BOTTOM
                    } else {
                        declared
                    },
                );
                let id = idx.locals.ids.len() as LocalId;
                let local = idx.locals.insert(LocalInfo {
                    iteration: None,
                    element: None,
                    span: None,
                    id,
                    owner: TemplateId::INIT,
                    declared,
                    annotation: declared,
                    storage: LocalStorage::Module(loc),
                    flags: LocalFlags::STATIC_FIELD,
                });
                class_fields.push((cid, loc));
                static_fields
                    .entry((class.declaration.name.as_str(), field.name.as_str()))
                    .or_insert(local);
            }
        }
        for (cid, loc) in class_fields {
            idx.classes[&cid].static_fields.push(loc);
        }
        for name in scan.per_evaluation {
            if let Some(class) = class_named(name).and_then(|id| idx.classes.get_mut(&id)) {
                class.per_evaluation = true;
            }
        }
        for (site, class, field) in scan.static_uses {
            if let Some(&local) = static_fields.get(&(class, field)) {
                idx.expressions.static_fields.set(site, local);
            }
        }
        for (site, args) in scan.regex_constructors {
            idx.expressions.declare(
                site,
                SiteResolution::Regex(scan.strings.regexp(ctx, &idx.locals, args)),
            );
        }
        scan.bindings.sort_by_key(|(owner, _)| *owner);
        for group in scan.bindings.chunk_by(|a, b| a.0 == b.0) {
            if let Some((owner, _)) = group.first() {
                idx.layouts[*owner].bindings =
                    idx.bindings.extend(group.iter().map(|(_, local)| *local));
            }
        }
        for &(_, expr) in &idx.events {
            if let Some(local) =
                perry_hir::tdz_check::checked_binding(expr).and_then(|id| idx.local_idx(id))
            {
                idx.locals.rows[local]
                    .flags
                    .insert(LocalFlags::CHECKED_GLOBAL);
            }
        }
        idx.regions.bodies.sort_unstable_by_key(|row| row.0);
        idx.events.sort_unstable_by_key(|&(key, _)| key);
        idx.events.dedup_by_key(|row| row.0);
        idx.external_uses.sort_unstable();
        idx.external_uses.dedup();
        scan.promise_sites.sort_unstable();
        scan.promise_sites.dedup();
        let mut promises = Pool::default();
        for group in scan.promise_sites.chunk_by(|a, b| a.0 == b.0) {
            let span = promises.extend(group.iter().map(|&(_, site)| {
                let mut settle = |kind, name| idx.add_template(TemplateView::synthetic(kind, name));
                (
                    site.index,
                    site.kind,
                    settle(TemplateKind::PromiseResolve(site), "resolve"),
                    settle(TemplateKind::PromiseReject(site), "reject"),
                )
            }));
            if let Some(&(owner, _)) = group.first() {
                idx.layouts[owner].promises = span;
            }
        }

        idx.promises = promises;
        for (cap_id, written, forward) in scan.pending_captures {
            if let Some(lidx) = idx.local_idx(cap_id) {
                let flags = &mut idx.locals.rows[lidx].flags;
                flags.insert(LocalFlags::CAPTURED);
                if written {
                    flags.insert(LocalFlags::WRITTEN_FROM_CLOSURE);
                }
                if forward && !flags.intersects(LocalFlags::MODULE_OR_PARAM) {
                    flags.insert(LocalFlags::FORWARD_CAPTURED);
                }
            }
        }
        let mut references = idx.views.filled(BTreeMap::new());
        for &(template, id) in &idx.external_uses {
            references[template].insert(id, false);
        }
        for tid in idx.views.ids().rev() {
            let view = &idx.views[tid];
            let mut free = std::mem::take(&mut references[tid]);
            free.extend(
                view.captures
                    .iter()
                    .map(|&id| (id, idx.is_non_global_local(id))),
            );
            free.retain(|&id, _| {
                idx.local_idx(id)
                    .is_some_and(|local| idx.locals.rows[local].owner != tid)
            });
            let mut captures = free
                .iter()
                .filter_map(|(&id, &captured)| captured.then_some(id))
                .peekable();
            if captures.peek().is_some() {
                idx.layouts[tid].captures = idx.capture_pool.extend(captures);
            } else if !view.captures_this
                && !view.generator_environment()
                && !matches!(
                    view.kind,
                    TemplateKind::PromiseResolve(_) | TemplateKind::PromiseReject(_)
                )
            {
                idx.capture_free_templates.insert(tid.index());
            }
            if let Some(parent) = idx.closure_owner(tid) {
                idx.layouts[tid].references = idx.capture_pool.extend(free.keys().copied());
                for (id, captured) in free {
                    *references[parent].entry(id).or_default() |= captured;
                }
            }
        }
        for local in idx.locals.rows.as_mut_slice() {
            local.span = declarations.local(local.id).map(|d| d.span);
        }
        idx
    }
}

impl ModuleIndex<'_> {
    pub(crate) fn emitted_uses(
        &self,
        bodies: &crate::source::InstanceBodies<'_>,
        mut origins: Origins,
        plans: &mut super::super::InstancePlans<'_>,
        locations: &mut hir_compat::Locations,
    ) -> perry_wit_diagnostics::Result<()> {
        use crate::engine::BodyOwner;
        for (tid, view) in self.views.iter_enumerated() {
            if origins[tid].is_empty()
                && let Some(parent) = self.closure_owner(tid)
                && let Some(&(_, kind, name)) = origins[parent].first()
                && plans.decisions.solved(BodyOwner::Function(view.func_id))
            {
                origins[tid].push((BodyOwner::Function(view.func_id), kind, name));
            }
        }
        if locations.has_imports() {
            let functions = &bodies.functions;
            for &((tid, _), expr) in &self.events {
                let Some(call) = crate::source::SourceCall::of(expr) else {
                    continue;
                };
                // A closure the solver never reached, such as a callback of an unresolved
                // call, is not emitted and makes no calls.
                let solved = origins[tid]
                    .iter()
                    .filter(|(owner, ..)| plans.decisions.solved(*owner));
                for &(owner, kind, caller) in solved {
                    if let Some(callee) = plans
                        .call_target(owner, call)?
                        .and_then(|id| functions.get(&id))
                    {
                        locations.record_cross_file_call(
                            (&callee.name, &self.view(callee.template).name),
                            call.offset,
                            caller
                                .and_then(|id| functions.get(&id))
                                .map(|f| f.name.as_ref()),
                            kind,
                        );
                    }
                }
            }
        }
        for &(template, id) in &self.external_uses {
            if origins[template]
                .iter()
                .any(|(_, kind, _)| *kind != CallerKind::Initializer)
            {
                let local = plans.local_id(id)?;
                if plans.locals.rows[local].flags.contains(LocalFlags::MODULE) {
                    plans.locals.rows[local]
                        .flags
                        .insert(LocalFlags::GLOBAL_SLOT);
                }
            }
        }
        Ok(())
    }
}
