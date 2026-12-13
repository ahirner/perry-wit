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
        idx.locals.reserve_ids(local_ids);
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
            static_home: None,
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
            bindings: IdxVec::default(),
            defined_locals: BitSet::default(),
            pending_captures: Vec::new(),
            external_uses: Vec::new(),
            checked_globals: Vec::new(),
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
            let js_name = if declarations.is_method_at(f.byte_offset) {
                declarations.closure_name(f.id)
            } else {
                hir_compat::strip_module_prefix(&f.name)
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
                    direct_constructor: hir_compat::direct_constructor(class),
                    parent: None,
                    hierarchy: crate::source::has_parent(class),
                    fields: class
                        .fields
                        .iter()
                        .map(|f| (f, scan.types.intern_hir(ctx, &f.ty, true)))
                        .collect(),
                    members: Vec::new(),
                    static_fields: Default::default(),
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
            use ClassHome::{Constructor, Prototype};
            use MemberKind::{Getter, Method, Setter};
            let mut register = |function, name: &'h str, kind, home| {
                let (prefix, js_name) = match kind {
                    Method => ("", name.into()),
                    Getter => ("get_", format!("get {name}").into()),
                    Setter => ("set_", format!("set {name}").into()),
                };
                let qualified = format!("{}::{prefix}{name}", class.name);
                scan.static_home = hir_compat::is_static_block(name).then_some(&class.name);
                let tid = idx.register_member(
                    &mut scan,
                    TemplateKind::ClassMember(cid, kind),
                    function,
                    locations.has_explicit_return(&qualified),
                );
                scan.static_home = None;
                idx.views[tid].name = qualified.into();
                idx.views[tid].js_name = js_name;
                idx.classes[&cid]
                    .members
                    .push((NamedMember { name, kind, home }, tid));
            };
            for (methods, home) in [
                (&class.methods, Prototype),
                (&class.static_methods, Constructor),
            ] {
                for method in methods {
                    register(method, &method.name, Method, home);
                }
            }
            for (methods, kind) in [(&class.getters, Getter), (&class.setters, Setter)] {
                for (name, method) in methods {
                    let home = if class.static_accessor_fn_ids.contains(&method.id) {
                        Constructor
                    } else {
                        Prototype
                    };
                    register(method, name, kind, home);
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
        for class in idx.classes.values_mut() {
            let fields = class
                .declaration
                .static_fields
                .iter()
                .filter(|f| f.key_expr.is_none());
            class.static_fields = idx
                .location_types
                .append_locations(std::iter::repeat_n(Ty::BOTTOM, fields.clone().count()));
            for (field, loc) in fields.zip(class.static_fields.locations()) {
                let declared = scan.types.intern_hir(scan.ctx, &field.ty, true);
                let id = idx.locals.next_id();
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
                scan.bindings
                    .slot(TemplateId::INIT)
                    .push((local, Binding::Local(&field.name)));
                static_fields
                    .entry((class.declaration.name.as_str(), field.name.as_str()))
                    .or_insert((local, field));
            }
        }
        for name in scan.per_evaluation {
            if let Some(class) = class_named(name).and_then(|id| idx.classes.get_mut(&id)) {
                class.per_evaluation = true;
            }
        }
        for class in idx.classes.values() {
            let declaration = class.declaration;
            if let Some(owner) = class.identity_template() {
                idx.views[owner].uses_class_environment |= crate::source::has_parent(declaration)
                    || class.per_evaluation
                        && (declaration.has_private_instance_elements()
                            || declaration.fields.iter().any(|f| f.key_expr.is_some()));
            }
        }
        for (site, class, field) in scan.static_uses {
            if let Some(&binding) = static_fields.get(&(class, field)) {
                idx.expressions.static_fields.set(site, binding);
            }
        }
        for (site, args) in scan.regex_constructors {
            idx.expressions.declare(
                site,
                SiteResolution::Regex(scan.strings.regexp(ctx, &idx.locals, args)),
            );
        }
        for (owner, bindings) in scan.bindings.iter_enumerated() {
            idx.layouts[owner].bindings = idx.bindings.extend(bindings.iter().copied());
        }
        for id in scan.checked_globals {
            if let Some(local) = idx.local_idx(id) {
                idx.locals.rows[local]
                    .flags
                    .insert(LocalFlags::CHECKED_GLOBAL);
            }
        }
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
        let mut references = idx.views.filled(BTreeSet::new());
        for (template, id) in scan.external_uses {
            if let Some(local) = idx.local_idx(id) {
                references[template].insert(local);
            }
        }
        for tid in idx.views.ids().rev() {
            let view = &idx.views[tid];
            let mut free = std::mem::take(&mut references[tid]);
            free.extend(view.captures.iter().filter_map(|&id| idx.local_idx(id)));
            free.retain(|&local| idx.locals.rows[local].owner != tid);
            let is_module =
                |local: &LocalIdx| idx.locals.rows[*local].flags.contains(LocalFlags::MODULE);
            let captures = idx
                .capture_pool
                .extend(free.iter().copied().filter(|local| !is_module(local)));
            idx.layouts[tid].captures = captures;
            if idx.capture_pool[captures].is_empty()
                && !view.captures_this
                && view.generator_environment().is_none()
                && idx.captured_class(tid).is_none()
                && !matches!(
                    view.kind,
                    TemplateKind::PromiseResolve(_) | TemplateKind::PromiseReject(_)
                )
            {
                idx.capture_free_templates.insert(tid.index());
            }
            idx.layouts[tid].module_references = idx
                .capture_pool
                .extend(free.iter().copied().filter(is_module));
            if let Some(parent) = idx.closure_owner(tid) {
                references[parent].extend(free);
            }
        }
        for local in idx.locals.rows.as_mut_slice() {
            local.span = declarations.local(local.id).map(|d| d.span);
        }
        idx
    }
}
