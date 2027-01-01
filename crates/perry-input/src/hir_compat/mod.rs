//! The boundary for source facts and compiler-generated forms that Perry HIR erases.
use crate::binding::GeneratorKind;
use crate::modules;
use perry_hir::{
    ir::{Expr, Stmt},
    types::LocalId,
};
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{Diagnostic, bail_internal, codes};
use rustc_hash::FxHashSet;
use std::collections::HashMap;
use swc_common::util::take::Take;
use swc_common::{DUMMY_SP, GLOBALS, Globals, Mark, SyntaxContext};
use swc_ecma_transforms_base::resolver;
use swc_ecma_utils::{ExprFactory, number::ToJsString};
use swc_ecma_visit::{Visit, VisitMut, VisitMutWith, VisitWith};

use crate::source::classes::{self, keep_expression};
mod dispose;
mod heads;
mod iterations;
pub use crate::expressions::{
    Access, GlobalLookup, LiteralOp, MemberKey, Reference, RuntimeCall, THIS_BEFORE_SUPER,
    call_arguments, checked_local, class_receiver, clone_source, collection_slot, declared_source,
    global_name, global_receiver, instance_class, literal_count, literal_index, member,
    parses_json, runtime_call, stringify_options,
};
pub use crate::expressions::{
    is_array_insertion, is_source_extern, is_uint8_array, web_init_fields,
};
pub use crate::names::{display_name, function_label, has_source_offset, strip_module_prefix};
pub use crate::source::locations::{Locations, const_tuple};
pub use classes::{
    ClassOp, FieldKey, FreshStatics, PrivateName, StaticInit, SuperAccess, assigned_value,
    class_op, direct_constructor, hidden_field, is_static_block, static_slot, super_arguments,
    super_member,
};
pub use dispose::{dispose_method, is_dispose_symbol};
mod methods;
mod streams;
mod timers;
mod witnesses;
pub use crate::binding::is_object_literal;
pub use crate::wit::ResourceClasses;
pub use streams::is_writable_to_web;
pub use witnesses::{ExportDeclaration, SourceWitness, Target, Witness, Witnesses, adapter_name};

fn call(name: &str, args: Vec<ast::ExprOrSpread>) -> ast::Expr {
    ast::Ident::new_no_ctxt(crate::source::module_binding_name(0, name).into(), DUMMY_SP)
        .as_call(DUMMY_SP, args)
}

fn before_initialization(id: &ast::Ident) -> ast::Expr {
    call(
        perry_hir::tdz_check::TDZ_THROW,
        vec![ast::Lit::Str(id.sym.clone().into()).as_arg()],
    )
}

pub use crate::expressions::tdz_message;
struct Prepare<'a> {
    locations: &'a Locations<'a>,
    analysis: &'a mut crate::source::Analysis,
    local_types: Vec<ast::ModuleItem>,
    type_names: LocalTypeNames,
    type_scope: Vec<ast::Ident>,
    uninitialized: FxHashSet<ast::Id>,
    unresolved: SyntaxContext,
    error: Option<Diagnostic>,
    generators: bool,
    spreads: bool,
    generator: Option<GeneratorKind>,
    suspensions: usize,
}

impl Prepare<'_> {
    fn activation<T: VisitMutWith<Self>>(
        &mut self,
        node: &mut T,
        generator: Option<GeneratorKind>,
    ) {
        let outer = std::mem::take(&mut self.uninitialized);
        let previous = std::mem::replace(&mut self.generator, generator);
        node.visit_mut_children_with(self);
        self.generator = previous;
        self.uninitialized = outer;
    }

    fn enter_types(&mut self, params: Option<&ast::TsTypeParamDecl>) -> usize {
        let start = self.type_scope.len();
        if let Some(params) = params {
            self.type_scope
                .extend(params.params.iter().map(|p| p.name.clone()));
        }
        start
    }

    /// Perry makes a generator function declaration without captures a module function, which
    /// has one identity and one `prototype`; each evaluation of the declaration has its own.
    /// Such a declaration becomes a `let` of a generator function expression at the start of
    /// its block, where the declaration initializes its binding.
    fn declare_generators(&mut self, stmts: &mut Vec<ast::Stmt>) {
        if !stmts.iter().any(|stmt| {
            matches!(stmt, ast::Stmt::Decl(ast::Decl::Fn(declaration)) if declaration.function.is_generator)
        }) {
            return;
        }
        let mut rest = Vec::with_capacity(stmts.len());
        for stmt in std::mem::take(stmts) {
            match stmt {
                ast::Stmt::Decl(ast::Decl::Fn(ast::FnDecl {
                    ident, function, ..
                })) if function.is_generator => {
                    let span = function.span;
                    self.analysis.record_inferred(ident.span);
                    let init = ast::Expr::Fn(ast::FnExpr {
                        ident: None,
                        function,
                    });
                    stmts.push(ast::Stmt::Decl(ast::Decl::Var(Box::new(ast::VarDecl {
                        span,
                        kind: ast::VarDeclKind::Let,
                        decls: vec![ast::VarDeclarator {
                            span,
                            name: ast::BindingIdent::from(ident).into(),
                            init: Some(Box::new(init)),
                            definite: false,
                        }],
                        ..Default::default()
                    }))));
                }
                stmt => rest.push(stmt),
            }
        }
        stmts.extend(rest);
    }
}

impl VisitMut for Prepare<'_> {
    fn visit_mut_ts_type(&mut self, ty: &mut ast::TsType) {
        ty.visit_mut_children_with(self);
        let ast::TsType::TsUnionOrIntersectionType(
            ast::TsUnionOrIntersectionType::TsIntersectionType(intersection),
        ) = ty
        else {
            return;
        };
        // A type reference can stand for a branded primitive or for a record.
        // Preserve the operands until aliases and type arguments are known.
        if !intersection.types.iter().all(|member| {
            let mut ty = member.as_ref();
            while let ast::TsType::TsParenthesizedType(group) = ty {
                ty = &group.type_ann;
            }
            matches!(ty, ast::TsType::TsTypeRef(_) | ast::TsType::TsTypeLit(_))
        }) {
            return;
        }
        *ty = type_reference(
            INTERSECTION,
            intersection.span,
            std::mem::take(&mut intersection.types),
        );
    }

    fn visit_mut_ts_tuple_type(&mut self, tuple: &mut ast::TsTupleType) {
        tuple.visit_mut_children_with(self);
        // Perry strips element modifiers. An undefined union does not make a slot optional.
        tuple.elem_types = std::mem::take(&mut tuple.elem_types)
            .into_iter()
            .map(|mut elem| {
                let (marker, inner) = match *elem.ty {
                    ast::TsType::TsOptionalType(t) => (OPTIONAL, t.type_ann),
                    ast::TsType::TsRestType(t) => (REST, t.type_ann),
                    _ => match &elem.label {
                        Some(ast::Pat::Rest(_)) => (REST, elem.ty),
                        Some(ast::Pat::Ident(id)) if id.optional => (OPTIONAL, elem.ty),
                        _ => return elem,
                    },
                };
                elem.ty = Box::new(type_reference(marker, elem.span, [inner]));
                elem
            })
            .collect();
    }

    fn visit_mut_ts_type_element(&mut self, member: &mut ast::TsTypeElement) {
        member.visit_mut_children_with(self);
        if let ast::TsTypeElement::TsMethodSignature(method) = member {
            let span = method.span;
            let result = method.type_ann.take().unwrap_or_else(|| {
                Box::new(ast::TsTypeAnn {
                    span,
                    type_ann: Box::new(
                        ast::TsKeywordType {
                            span,
                            kind: ast::TsKeywordTypeKind::TsAnyKeyword,
                        }
                        .into(),
                    ),
                })
            });
            let signature = ast::TsFnType {
                span,
                params: std::mem::take(&mut method.params),
                type_params: method.type_params.take(),
                type_ann: result,
            };
            *member = ast::TsPropertySignature {
                span,
                readonly: false,
                key: method.key.take(),
                computed: method.computed,
                optional: method.optional,
                type_ann: Some(Box::new(ast::TsTypeAnn {
                    span,
                    type_ann: Box::new(signature.into()),
                })),
            }
            .into();
        }
        // Perry collects only identifier keys in inline record types.
        if let ast::TsTypeElement::TsPropertySignature(prop) = member {
            let (name, span) = match prop.key.as_ref() {
                ast::Expr::Lit(ast::Lit::Str(s)) if let Some(name) = s.value.as_atom() => {
                    (name.clone(), s.span)
                }
                ast::Expr::Lit(ast::Lit::Num(n)) => (n.value.to_js_string().into(), n.span),
                _ => return,
            };
            *prop.key = ast::Ident::new_no_ctxt(name, span).into();
            prop.computed = false;
        }
    }

    fn visit_mut_ts_interface_decl(&mut self, interface: &mut ast::TsInterfaceDecl) {
        interface.visit_mut_children_with(self);
        // HIR keeps index signatures on type literals. Each contributes an inherited shape.
        for member in interface
            .body
            .body
            .extract_if(.., |m| matches!(m, ast::TsTypeElement::TsIndexSignature(_)))
        {
            let span = swc_common::Spanned::span(&member);
            let literal = ast::TsTypeLit {
                span,
                members: vec![member],
            };
            preserve_annotation(&mut interface.type_params, span, Box::new(literal.into()));
        }
    }

    fn visit_mut_class(&mut self, class: &mut ast::Class) {
        let scope = self.enter_types(class.type_params.as_deref());
        class.visit_mut_children_with(self);
        self.type_scope.truncate(scope);
    }

    fn visit_mut_function(&mut self, function: &mut ast::Function) {
        self.generators |= function.is_generator;
        let generator = match (function.is_generator, function.is_async) {
            (false, _) => None,
            (true, false) => Some(GeneratorKind::Sync),
            (true, true) => Some(GeneratorKind::Async),
        };
        let scope = self.enter_types(function.type_params.as_deref());
        self.activation(function, generator);
        self.type_scope.truncate(scope);
        // Keep the protocol on the signature for Perry's fixed-state transform.
        // Only source type parameters participate in local type captures.
        if generator == Some(GeneratorKind::Async) {
            function.is_async = false;
            let marker = ast::Ident::new_no_ctxt(ASYNC_GENERATOR.into(), function.span);
            type_parameters(&mut function.type_params, function.span)
                .push(type_parameter(marker, None));
        }
    }

    fn visit_mut_constructor(&mut self, constructor: &mut ast::Constructor) {
        self.activation(constructor, None);
    }

    fn visit_mut_var_declarator(&mut self, decl: &mut ast::VarDeclarator) {
        decl.init.visit_mut_with(self);
        crate::source::pattern_bindings(&decl.name, &mut |id, _| {
            self.uninitialized.remove(&id.to_id());
        });
        decl.name.visit_mut_with(self);
        if matches!(decl.name, ast::Pat::Array(_))
            && let Some(source) = &mut decl.init
        {
            *source = streams::iteration_source(source.take());
        }
    }

    fn visit_mut_yield_expr(&mut self, expr: &mut ast::YieldExpr) {
        self.suspensions += 1;
        expr.visit_mut_children_with(self);
    }

    fn visit_mut_await_expr(&mut self, expr: &mut ast::AwaitExpr) {
        self.suspensions += 1;
        expr.visit_mut_children_with(self);
    }

    fn visit_mut_prop(&mut self, prop: &mut ast::Prop) {
        if let ast::Prop::Shorthand(id) = prop
            && self.uninitialized.contains(&id.to_id())
        {
            *prop = ast::Prop::KeyValue(ast::KeyValueProp {
                key: id.clone().into(),
                value: Box::new(before_initialization(id)),
            });
        } else {
            prop.visit_mut_children_with(self);
        }
    }

    fn visit_mut_object_lit(&mut self, object: &mut ast::ObjectLit) {
        self.spreads |= object
            .props
            .iter()
            .any(|entry| matches!(entry, ast::PropOrSpread::Spread(_)));
        object.visit_mut_children_with(self);
    }

    fn visit_mut_expr(&mut self, expr: &mut ast::Expr) {
        // HIR looks up a bare name before registering a shadowing declaration.
        // Only accesses in the same activation are known to be in its TDZ.
        let reference = match expr {
            ast::Expr::Ident(id) => Some(&*id),
            ast::Expr::Assign(assignment) => assignment.left.as_ident().map(|name| &name.id),
            ast::Expr::Update(update) => update.arg.as_ident(),
            _ => None,
        };
        if let Some(id) = reference
            && self.uninitialized.contains(&id.to_id())
        {
            let span = id.span;
            let throw = before_initialization(id);
            *expr = if let ast::Expr::Assign(assign) = expr
                && assign.op == ast::AssignOp::Assign
            {
                assign.right.visit_mut_with(self);
                ast::SeqExpr {
                    span,
                    exprs: vec![assign.right.take(), Box::new(throw)],
                }
                .into()
            } else {
                throw
            };
            return;
        }
        let async_generator =
            matches!(expr, ast::Expr::Fn(f) if f.function.is_async && f.function.is_generator);
        if let ast::Expr::Assign(ast::AssignExpr {
            left: ast::AssignTarget::Pat(ast::AssignTargetPat::Array(pattern)),
            right,
            ..
        }) = expr
        {
            let before = self.suspensions;
            pattern.visit_mut_with(self);
            let suspends = self.suspensions != before;
            right.visit_mut_with(self);
            if suspends && self.generator.is_some() {
                match self.assign_elements(std::mem::take(&mut pattern.elems), right.take()) {
                    Ok(assignment) => *expr = assignment,
                    Err(error) => self.error = Some(error),
                }
            } else {
                *right = streams::iteration_source(right.take());
            }
        } else {
            expr.visit_mut_children_with(self);
        }
        methods::preserve_parse_type(expr, self.unresolved);
        // HIR folds typeof Function.prototype to "object" and classifies
        // a rewritten async generator as a synchronous constructor source.
        let preserve = match expr {
            ast::Expr::Unary(op)
                if op.op == ast::UnaryOp::TypeOf
                    && matches!(&*op.arg, ast::Expr::Member(access)
                    if matches!(&*access.obj, ast::Expr::Ident(id) if id.sym == "Function")
                        && matches!(&access.prop, ast::MemberProp::Ident(id) if id.sym == "prototype")) =>
            {
                Some((&mut *op.arg, op.span))
            }
            ast::Expr::Fn(f) if async_generator => {
                let span = f.function.span;
                Some((&mut *expr, span))
            }
            _ => None,
        };
        if let Some((value, span)) = preserve {
            *value = keep_expression(value.take(), span);
        }
        if self.generator == Some(GeneratorKind::Async) {
            streams::suspension(expr);
        }
    }

    fn visit_mut_arrow_expr(&mut self, arrow: &mut ast::ArrowExpr) {
        let scope = self.enter_types(arrow.type_params.as_deref());
        self.activation(arrow, None);
        self.type_scope.truncate(scope);
        if let Some(result) = arrow.return_type.take() {
            preserve_annotation(&mut arrow.type_params, result.span, result.type_ann);
        }
    }

    fn visit_mut_stmts(&mut self, stmts: &mut Vec<ast::Stmt>) {
        for stmt in &*stmts {
            if let ast::Stmt::Decl(ast::Decl::Var(var)) = stmt
                && var.kind != ast::VarDeclKind::Var
            {
                for decl in &var.decls {
                    crate::source::pattern_bindings(&decl.name, &mut |id, _| {
                        self.uninitialized.insert(id.to_id());
                    });
                }
            }
        }
        stmts.visit_mut_children_with(self);
        stmts.retain_mut(|stmt| {
            let (id, params) = match stmt {
                ast::Stmt::Decl(ast::Decl::TsTypeAlias(alias)) => {
                    (&mut alias.id, &mut alias.type_params)
                }
                ast::Stmt::Decl(ast::Decl::TsInterface(interface)) => {
                    (&mut interface.id, &mut interface.type_params)
                }
                _ => return true,
            };
            self.type_names.bind(id, params, &self.type_scope);
            self.local_types.push(ast::ModuleItem::Stmt(stmt.take()));
            false
        });
        self.declare_generators(stmts);
        if !stmts
            .iter()
            .any(|stmt| matches!(stmt, ast::Stmt::Decl(ast::Decl::Using(u)) if u.decls.len() > 1))
        {
            return;
        }
        // Each successful acquisition owns the rest of the declaration, including later initializers.
        for stmt in std::mem::take(stmts) {
            match stmt {
                ast::Stmt::Decl(ast::Decl::Using(mut using)) if using.decls.len() > 1 => {
                    for (index, decl) in std::mem::take(&mut using.decls).into_iter().enumerate() {
                        let span = if index == 0 { using.span } else { decl.span };
                        stmts.push(
                            ast::UsingDecl {
                                span,
                                is_await: using.is_await,
                                decls: vec![decl],
                            }
                            .into(),
                        );
                    }
                }
                stmt => stmts.push(stmt),
            }
        }
    }

    fn visit_mut_stmt(&mut self, statement: &mut ast::Stmt) {
        let mut inner = &mut *statement;
        let mut labels = Vec::new();
        while let ast::Stmt::Labeled(labeled) = inner {
            labels.push((labeled.span, labeled.label.clone()));
            inner = &mut labeled.body;
        }
        // HIR's single For::init slot loses TDZs and mutability, and can
        // reorder split declarations. Give the head its own lexical block.
        if let ast::Stmt::For(loop_) = inner
            && let Some(ast::VarDeclOrExpr::VarDecl(decl)) = &mut loop_.init
            && !decl.span.is_dummy()
            && decl.kind != ast::VarDeclKind::Var
        {
            let span = loop_.span;
            let decl = decl.take();
            loop_.init = None;
            let copies = if decl.kind == ast::VarDeclKind::Let {
                self.copy_per_iteration(loop_, &decl, &labels)
            } else {
                Vec::new()
            };
            let mut stmts = vec![ast::Stmt::Decl(ast::Decl::Var(decl))];
            stmts.extend(copies);
            stmts.push(statement.take());
            *statement = ast::BlockStmt {
                span,
                stmts,
                ..Default::default()
            }
            .into();
        } else if let ast::Stmt::Switch(switch) = inner
            && let functions = crate::source::take_functions(switch)
            && !functions.is_empty()
        {
            *statement = ast::BlockStmt {
                span: switch.span,
                stmts: functions.into_iter().chain([statement.take()]).collect(),
                ..Default::default()
            }
            .into();
        } else if let ast::Stmt::ForOf(iteration) = inner {
            match self.lower_for_of(iteration.take(), labels) {
                Ok(lowered) => *statement = lowered,
                Err(error) => {
                    self.error.get_or_insert(error);
                    return;
                }
            }
        }
        statement.visit_mut_children_with(self);
        if self.generator == Some(GeneratorKind::Async)
            && let ast::Stmt::Return(ret) = statement
        {
            // Await the operand inside its enclosing try block, then resume with
            // the same completion as an external .return() or .throw().
            *statement = ast::ExprStmt {
                span: ret.span,
                expr: Box::new(streams::suspend(ret.span, "return", ret.arg.take())),
            }
            .into();
        }
    }

    /// HIR lets a class share only the variables of a declaration.
    fn visit_mut_catch_clause(&mut self, clause: &mut ast::CatchClause) {
        if let Some(ast::Pat::Ident(name)) = &clause.param
            && contains_class(&clause.body)
        {
            let prefix = self.analysis.names.prefix("catch");
            let caught = ast::Ident::new_no_ctxt(format!("{prefix}reason").into(), DUMMY_SP);
            let value = ast::Expr::from(caught.clone());
            let shared = value.into_var_decl(ast::VarDeclKind::Let, name.clone().into());
            clause.body.stmts.insert(0, shared.into());
            clause.param = Some(caught.into());
        }
        clause.visit_mut_children_with(self);
    }

    fn visit_mut_call_expr(&mut self, call: &mut ast::CallExpr) {
        call.visit_mut_children_with(self);
        methods::preserve_arguments(
            call,
            self.unresolved,
            &self.analysis.classes,
            self.locations,
        );
    }

    fn visit_mut_opt_call(&mut self, call: &mut ast::OptCall) {
        call.visit_mut_children_with(self);
        methods::preserve_optional_arguments(call);
    }

    fn visit_mut_class_member(&mut self, member: &mut ast::ClassMember) {
        // Instance initializers run at construction. Computed keys and
        // static initializers execute as part of the class definition.
        match member {
            ast::ClassMember::ClassProp(prop) if !prop.is_static => {
                prop.key.visit_mut_with(self);
                self.activation(&mut prop.value, None);
                prop.type_ann.visit_mut_with(self);
            }
            ast::ClassMember::PrivateProp(prop) if !prop.is_static => {
                self.activation(&mut prop.value, None);
                prop.type_ann.visit_mut_with(self);
            }
            _ => member.visit_mut_children_with(self),
        }
        classes::preserve_member(member);
    }
}

fn contains_class(block: &ast::BlockStmt) -> bool {
    struct Classes(bool);
    impl Visit for Classes {
        fn visit_class(&mut self, _: &ast::Class) {
            self.0 = true;
        }
    }
    let mut classes = Classes(false);
    block.visit_with(&mut classes);
    classes.0
}

pub(crate) fn lower<'s, 'r>(
    loaded: modules::Loaded<'s>,
    identity: &str,
    world: Option<(&'r wit_parser::Resolve, wit_parser::WorldId)>,
) -> Result<(crate::source::SourceModule<'s>, Vec<SourceWitness<'r>>)> {
    let mut ast = loaded.module;
    let mut locations = loaded.locations;
    let (witnesses, mut analysis, unresolved) = GLOBALS.set(&Globals::new(), || {
        let unresolved = Mark::new();
        let top_level = Mark::new();
        ast.visit_mut_with(&mut resolver(unresolved, top_level, true));
        let unresolved = SyntaxContext::empty().apply_mark(unresolved);
        locations.collect(&ast);
        timers::check_imports(&ast, &locations)?;
        let top_level = SyntaxContext::empty().apply_mark(top_level);
        let analysis = crate::source::analyze(
            &mut ast,
            loaded.function_names,
            &mut locations,
            top_level,
            unresolved,
        )?;
        Ok::<_, Diagnostic>((
            witnesses::resolve(&ast, &loaded.exports, world, &mut locations, unresolved)?,
            analysis,
            unresolved,
        ))
    })?;
    let mut prepare = Prepare {
        locations: &locations,
        analysis: &mut analysis,
        local_types: Vec::new(),
        type_names: LocalTypeNames::default(),
        type_scope: Vec::new(),
        uninitialized: FxHashSet::default(),
        unresolved,
        error: None,
        generators: false,
        spreads: false,
        generator: None,
        suspensions: 0,
    };
    ast.visit_mut_with(&mut prepare);
    if let Some(error) = prepare.error {
        return Err(error);
    }
    let generators = prepare.generators;
    let spreads = prepare.spreads;
    ast.body.extend(prepare.local_types);
    if !prepare.type_names.bindings.is_empty() {
        ast.visit_mut_with(&mut prepare.type_names);
    }
    perry_hir::ir::set_current_module_source(locations.module_text());
    let result = perry_hir::lower_module(&ast, "main", identity);
    perry_hir::ir::clear_current_module_source();
    let mut module = result.map_err(|error| {
        let lower_error = error.downcast_ref::<perry_hir::error::LowerError>();
        let span = lower_error.and_then(|error| error.span);
        let detail = format!("{error:#}");
        let code = if lower_error.is_some() {
            codes::UNSUPPORTED_CONSTRUCT
        } else {
            classify_hir_error(&detail)
        };
        let diagnostic = Diagnostic::new(code, format!("failed to lower {identity}: {detail}"));
        match span {
            Some(span) => locations.annotate(diagnostic, span),
            None => diagnostic,
        }
    })?;
    for interface in &mut module.interfaces {
        interface.type_params.retain_mut(|p| {
            if p.name == SOURCE_ANNOTATION
                && let Some(shape) = p.default.take()
            {
                interface.extends.push(*shape);
                false
            } else {
                true
            }
        });
    }
    if generators {
        perry_transform::transform_generators_without_private_frames(&mut module);
    }
    if spreads {
        spreads::normalize(&mut module);
    }
    let witnesses = witnesses.in_hir(&mut module, &mut locations)?;
    for (&id, text) in &module.closure_source_text {
        if let Some((lo, hi)) = text.source_span {
            let symbol = format!("callback_{id}");
            let label = module
                .closure_display_names
                .get(&id)
                .map_or("anonymous function", String::as_str);
            locations.register_generated(
                symbol,
                swc_common::Span::new(swc_common::BytePos(lo), swc_common::BytePos(hi)),
                label.to_owned(),
            );
        }
    }
    let dispose_aliases = dispose::take_dispose_aliases(&mut module);
    Ok((
        crate::source::SourceModule::bind(
            module,
            dispose_aliases,
            analysis,
            locations,
            witnesses.resources,
        ),
        witnesses.functions,
    ))
}

#[derive(Default)]
struct LocalTypeNames {
    bindings: HashMap<ast::Id, TypeBinding>,
}

struct TypeBinding {
    name: swc_atoms::Atom,
    captures: Vec<ast::Ident>,
}

impl LocalTypeNames {
    fn binding(&mut self, id: &ast::Ident) -> &mut TypeBinding {
        self.bindings
            .entry(id.to_id())
            .or_insert_with(|| TypeBinding {
                name: format!("{}:{}", id.sym, id.ctxt.as_u32()).into(),
                captures: Vec::new(),
            })
    }

    /// HIR only exports module type declarations. Pass the lexical parameters to each
    /// block declaration explicitly so its meaning survives registration in that namespace.
    fn bind(
        &mut self,
        id: &mut ast::Ident,
        params: &mut Option<Box<ast::TsTypeParamDecl>>,
        scope: &[ast::Ident],
    ) {
        let captures: Vec<_> = scope
            .iter()
            .map(|parameter| {
                let mut capture = parameter.clone();
                capture.sym = self.binding(parameter).name.clone();
                capture
            })
            .collect();
        if !captures.is_empty() {
            type_parameters(params, id.span).splice(
                ..0,
                captures
                    .iter()
                    .cloned()
                    .map(|name| type_parameter(name, None)),
            );
        }
        let binding = self.binding(id);
        id.sym = binding.name.clone();
        binding.captures = captures;
    }

    fn reference(
        &self,
        id: &mut ast::Ident,
        args: &mut Option<Box<ast::TsTypeParamInstantiation>>,
    ) {
        let Some(binding) = self.bindings.get(&id.to_id()) else {
            return;
        };
        id.sym = binding.name.clone();
        if !binding.captures.is_empty() {
            let args = args.get_or_insert_with(|| {
                Box::new(ast::TsTypeParamInstantiation {
                    span: id.span,
                    params: Vec::new(),
                })
            });
            args.params.splice(
                ..0,
                binding.captures.iter().map(|name| {
                    Box::new(
                        ast::TsTypeRef {
                            span: name.span,
                            type_name: ast::TsEntityName::Ident(name.clone()),
                            type_params: None,
                        }
                        .into(),
                    )
                }),
            );
        }
    }
}

impl VisitMut for LocalTypeNames {
    fn visit_mut_ts_type_param(&mut self, param: &mut ast::TsTypeParam) {
        if let Some(binding) = self.bindings.get(&param.name.to_id()) {
            param.name.sym = binding.name.clone();
        }
        param.visit_mut_children_with(self);
    }

    fn visit_mut_ts_type_ref(&mut self, reference: &mut ast::TsTypeRef) {
        reference.visit_mut_children_with(self);
        if let ast::TsEntityName::Ident(id) = &mut reference.type_name {
            self.reference(id, &mut reference.type_params);
        }
    }

    fn visit_mut_ts_expr_with_type_args(&mut self, heritage: &mut ast::TsExprWithTypeArgs) {
        heritage.visit_mut_children_with(self);
        if let ast::Expr::Ident(id) = heritage.expr.as_mut() {
            self.reference(id, &mut heritage.type_args);
        }
    }
}

const ASYNC_GENERATOR: &str = "perry:async-generator";
const SOURCE_ANNOTATION: &str = "perry:annotation";

fn type_reference(
    name: &str,
    span: swc_common::Span,
    params: impl IntoIterator<Item = Box<ast::TsType>>,
) -> ast::TsType {
    ast::TsTypeRef {
        span,
        type_name: ast::TsEntityName::Ident(ast::Ident::new_no_ctxt(name.into(), span)),
        type_params: Some(Box::new(ast::TsTypeParamInstantiation {
            span,
            params: params.into_iter().collect(),
        })),
    }
    .into()
}

pub const OPTIONAL: &str = "perry:optional";
pub const REST: &str = "perry:rest";
pub const INTERSECTION: &str = "perry:intersection";

/// Carry annotations erased by Perry on their declaration's surviving type-parameter list.
fn preserve_annotation(
    params: &mut Option<Box<ast::TsTypeParamDecl>>,
    span: swc_common::Span,
    ty: Box<ast::TsType>,
) {
    let name = ast::Ident::new_no_ctxt(SOURCE_ANNOTATION.into(), span);
    type_parameters(params, span).push(type_parameter(name, Some(ty)));
}

fn type_parameters(
    params: &mut Option<Box<ast::TsTypeParamDecl>>,
    span: swc_common::Span,
) -> &mut Vec<ast::TsTypeParam> {
    &mut params
        .get_or_insert_with(|| {
            Box::new(ast::TsTypeParamDecl {
                span,
                params: Vec::new(),
            })
        })
        .params
}

fn type_parameter(name: ast::Ident, default: Option<Box<ast::TsType>>) -> ast::TsTypeParam {
    ast::TsTypeParam {
        span: name.span,
        name,
        is_in: false,
        is_out: false,
        is_const: false,
        constraint: None,
        default,
    }
}

pub struct Signature<'h> {
    pub generator: Option<GeneratorKind>,
    pub type_params: &'h [perry_hir::types::TypeParam],
    pub result: &'h perry_hir::types::Type,
}

impl<'h> Signature<'h> {
    fn new(params: &'h [perry_hir::types::TypeParam], result: &'h perry_hir::types::Type) -> Self {
        let mut signature = Self {
            type_params: params,
            result,
            generator: None,
        };
        if let Some((last, type_params)) = params.split_last() {
            if last.name == ASYNC_GENERATOR {
                signature.type_params = type_params;
                signature.generator = Some(GeneratorKind::Async);
            } else if last.name == SOURCE_ANNOTATION
                && let Some(result) = last.default.as_deref()
            {
                signature.type_params = type_params;
                signature.result = result;
            }
        }
        signature
    }

    pub fn function(function: &'h perry_hir::ir::Function) -> Self {
        Self::new(&function.type_params, &function.return_type)
    }

    pub fn closure(expr: &'h Expr) -> Option<Self> {
        match expr {
            Expr::Closure {
                type_params,
                return_type,
                ..
            } => Some(Self::new(type_params, return_type)),
            _ => None,
        }
    }
}

/// Perry supplies source spans for authored declarations and omits them for its temporaries.
pub fn declaration_flags(
    source: &crate::source::ModuleDeclarations,
    id: LocalId,
) -> crate::binding::LocalFlags {
    source
        .local(id)
        .map_or(crate::binding::LocalFlags::GENERATED, |local| local.flags)
}

fn classify_hir_error(message: &str) -> perry_wit_diagnostics::Code {
    if message.starts_with("SyntaxError:") {
        codes::PARSE_ERROR
    } else if message.starts_with("for-of pattern head not pre-resolved")
        || message.starts_with("lower_body_stmt: unhandled statement variant")
        || message.starts_with("__perry_declared_keys")
    {
        codes::INTERNAL
    } else if (message.contains(" requires ")
        && (message.contains("argument") || message.contains("initializer")))
        || message.starts_with("Assignment to undeclared variable")
        || message.starts_with("Invalid assignment target pattern")
        || message.starts_with("Invalid binding pattern")
        || message.starts_with("Rest pattern outside")
        || message.starts_with("Update expression only supports")
        || message.starts_with("Private name brand check is only supported")
    {
        codes::TYPE_MISMATCH
    } else {
        codes::UNSUPPORTED_CONSTRUCT
    }
}

/// In source order, or by name where HIR keeps no order.
pub fn properties(
    object: &perry_hir::types::ObjectType,
) -> impl Iterator<Item = (&str, &perry_hir::types::PropertyInfo)> {
    let mut names: Vec<&String> = match &object.property_order {
        Some(order) => order.iter().collect(),
        None => object.properties.keys().collect(),
    };
    if object.property_order.is_none() {
        names.sort_unstable();
    }
    (names.into_iter()).filter_map(|name| Some((name.as_str(), object.properties.get(name)?)))
}

pub fn mentions(ty: &perry_hir::types::Type, parameters: &[perry_hir::types::TypeParam]) -> bool {
    use perry_hir::types::Type;
    let any = |items: &[Type]| items.iter().any(|item| mentions(item, parameters));
    match ty {
        Type::TypeVar(name) | Type::Named(name) => parameters.iter().any(|p| p.name == *name),
        Type::Array(item) | Type::Promise(item) => mentions(item, parameters),
        Type::Tuple(items) | Type::Union(items) => any(items),
        Type::Generic { type_args, .. } => any(type_args),
        Type::Object(object) => {
            (object.properties.values()).any(|field| mentions(&field.ty, parameters))
                || (object.index_signature.as_deref()).is_some_and(|ty| mentions(ty, parameters))
        }
        Type::Function(function) => {
            (function.params.iter()).any(|(_, ty, _)| mentions(ty, parameters))
                || mentions(&function.return_type, parameters)
        }
        _ => false,
    }
}

pub fn is_import_initializer(callee: &Expr) -> bool {
    matches!(callee, Expr::ExternFuncRef { name, .. } if name == "js_native_module_named_esm_export_value")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::constructors;
    use perry_hir::types::Type as HirType;

    #[test]
    fn constructor_preservation_respects_lexical_bindings() {
        let source = r#"
class Map<T> { constructor(value:T) {} }
function custom() { return new Map<number>(7); }
function shadow(Set:any) { return new Set<number>(9); }
function builtin() { return new Set<string>(); }
"#;
        let modules = std::collections::BTreeMap::new();
        let loaded = modules::load(source, "shadow.ts", &modules, &HashMap::new()).unwrap();
        let (lowered, _) = lower(loaded, "shadow.ts", None).unwrap();
        let functions = lowered.bodies.functions.iter();
        for function in
            functions.filter(|function| !crate::names::runtime_member(&function.name).is_some())
        {
            let Stmt::Return(Some(expr), _) = &function.body[0] else {
                panic!("expected constructor return");
            };
            if function.name == "builtin" {
                assert!(matches!(
                    constructors::collection(expr),
                    Some(crate::source::Constructor {
                        kind: crate::source::CollectionKind::Set,
                        name: "Set",
                        types: [HirType::String],
                        args: [],
                    })
                ));
            } else {
                assert!(constructors::collection(expr).is_none());
                let args = match expr {
                    Expr::New { args, .. } | Expr::NewDynamic { args, .. } => args,
                    other => panic!("unexpected shadowed constructor: {other:?}"),
                };
                assert!(matches!(
                    args.as_slice(),
                    [Expr::Number(7.0 | 9.0)] | [Expr::Integer(7 | 9)]
                ));
            }
        }
    }
}

/// A key known without executing a computed property expression.
pub fn static_property(part: &perry_hir::ir::ObjectPart) -> Option<&str> {
    use perry_hir::ir::ObjectPart;
    match part {
        ObjectPart::Define(name, _) => Some(name),
        ObjectPart::Computed { key, .. } => match &**key {
            Expr::String(name) => Some(name),
            _ => None,
        },
        ObjectPart::Spread(_) => None,
    }
}

pub fn error_class(code: u32) -> Result<perry_mir::ErrorKind> {
    use perry_mir::ErrorKind::*;
    Ok(match code {
        0 => Any,
        1 => TypeError,
        2 => RangeError,
        3 => ReferenceError,
        4 => SyntaxError,
        _ => bail_internal!("unsupported Error constructor kind {code}"),
    })
}

mod objects;
mod spreads;
pub use objects::{literal_option, object_literal_pairs, read_file_text};

/// Perry's generator pass also instruments ordinary closures. Their lexical
/// class environment already supplies the private key for each access.
pub fn redundant_brand(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::PrivateLexicalBrand(_)
            | Expr::PrivateLexicalBrandPush(_)
            | Expr::PrivateLexicalBrandPop
    )
}
