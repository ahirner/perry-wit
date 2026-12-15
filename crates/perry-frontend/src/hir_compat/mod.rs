//! The boundary for source facts and compiler-generated forms that Perry HIR erases.
use crate::engine::builtins::GeneratorKind;
use crate::modules;
use perry_hir::{
    ir::{CompareOp, Expr, Stmt},
    types::LocalId,
};
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{Diagnostic, bail_internal, codes};
use std::collections::HashMap;
use swc_common::util::take::Take;
use swc_common::{GLOBALS, Globals, Mark, SyntaxContext};
use swc_ecma_transforms_base::resolver;
use swc_ecma_visit::{VisitMut, VisitMutWith};

mod calls;
mod classes;
mod dispose;
pub(crate) use calls::{
    Access, GlobalLookup, LiteralOp, MemberKey, Reference, RuntimeCall, THIS_BEFORE_SUPER,
    call_arguments, checked_local, class_receiver, collection_slot, global_name, global_receiver,
    instance_class, member, runtime_call, stringify_replacer,
};
pub(crate) use classes::{
    ClassOp, FieldKey, FreshStatics, PrivateName, StaticInit, SuperAccess, class_op,
    direct_constructor, hidden_field, is_static_block, static_slot, super_arguments, super_member,
};
pub(crate) use dispose::{dispose_method, is_dispose_symbol, take_dispose_aliases};
mod locations;
pub(crate) use calls::{is_array_insertion, is_response_json, is_source_extern, is_uint8_array};
pub(crate) use locations::{Locations, const_tuple};
pub(crate) use locations::{display_name, function_label, has_source_offset, strip_module_prefix};
mod iteration;
pub(crate) use iteration::selected_operand;
mod methods;
pub(crate) use iteration::{
    Availability, Binding, Iteration, Locals, RecordExpr, dense_literal, tuple_position,
};
mod streams;
mod timers;
mod witnesses;
pub(crate) use streams::is_writable_to_web;
pub(crate) use timers::is_timer_module;
pub(crate) use witnesses::{
    ExportDeclaration, ResourceClasses, SourceWitness, Target, Witness, Witnesses, adapter_name,
};

struct Prepare<'a> {
    locations: &'a Locations<'a>,
    analysis: &'a mut crate::source::Analysis,
    local_types: Vec<ast::ModuleItem>,
    type_names: LocalTypeNames,
    type_scope: Vec<ast::Ident>,
    unresolved: SyntaxContext,
    error: Option<Diagnostic>,
    generators: bool,
    generator: Option<GeneratorKind>,
    /// Whether the statement list visited next is the consequent of a `switch` case, whose
    /// declarations the whole `switch` block holds.
    case: bool,
}

impl Prepare<'_> {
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

const RECORD_INTERSECTION: &str = "perry:record-intersection";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Utility {
    Exclude,
    Extract,
    NonNullable,
    Record,
    Readonly,
    Partial,
    Required,
    Pick,
    Omit,
    Intersection,
}

impl Utility {
    pub(crate) fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "Exclude" => Self::Exclude,
            "Extract" => Self::Extract,
            "NonNullable" => Self::NonNullable,
            "Record" => Self::Record,
            "Readonly" => Self::Readonly,
            "Partial" => Self::Partial,
            "Required" => Self::Required,
            "Pick" => Self::Pick,
            "Omit" => Self::Omit,
            RECORD_INTERSECTION => Self::Intersection,
            _ => return None,
        })
    }

    pub(crate) fn filters_union(self) -> bool {
        matches!(self, Self::Exclude | Self::Extract | Self::NonNullable)
    }

    fn record_member(ty: &ast::TsType) -> bool {
        let ast::TsType::TsTypeRef(reference) = ty else {
            return false;
        };
        let ast::TsEntityName::Ident(name) = &reference.type_name else {
            return false;
        };
        matches!(
            Self::from_name(&name.sym),
            Some(Self::Partial | Self::Required | Self::Pick | Self::Omit | Self::Intersection)
        )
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
        // Perry erases non-primitive intersections before the record fields are known.
        if !intersection
            .types
            .iter()
            .all(|member| Utility::record_member(member))
        {
            return;
        }
        let span = intersection.span;
        *ty = ast::TsTypeRef {
            span,
            type_name: ast::TsEntityName::Ident(ast::Ident::new_no_ctxt(
                RECORD_INTERSECTION.into(),
                span,
            )),
            type_params: Some(Box::new(ast::TsTypeParamInstantiation {
                span,
                params: std::mem::take(&mut intersection.types),
            })),
        }
        .into();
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
        let outer = self.generator;
        self.generator = match (function.is_generator, function.is_async) {
            (false, _) => None,
            (true, false) => Some(GeneratorKind::Sync),
            (true, true) => Some(GeneratorKind::Async),
        };
        let scope = self.enter_types(function.type_params.as_deref());
        function.visit_mut_children_with(self);
        self.type_scope.truncate(scope);
        // Keep the protocol on the signature for Perry's fixed-state transform.
        // Only source type parameters participate in local type captures.
        if self.generator == Some(GeneratorKind::Async) {
            function.is_async = false;
            let marker = ast::Ident::new_no_ctxt(ASYNC_GENERATOR.into(), function.span);
            type_parameters(&mut function.type_params, function.span)
                .push(type_parameter(marker, None));
        }
        self.generator = outer;
    }

    fn visit_mut_constructor(&mut self, constructor: &mut ast::Constructor) {
        let outer = self.generator.take();
        constructor.visit_mut_children_with(self);
        self.generator = outer;
    }

    fn visit_mut_var_declarator(&mut self, decl: &mut ast::VarDeclarator) {
        decl.visit_mut_children_with(self);
        if matches!(decl.name, ast::Pat::Array(_))
            && let Some(source) = &mut decl.init
        {
            *source = streams::iteration_source(source.take());
        }
    }

    fn visit_mut_assign_expr(&mut self, assign: &mut ast::AssignExpr) {
        assign.visit_mut_children_with(self);
        if matches!(
            assign.left,
            ast::AssignTarget::Pat(ast::AssignTargetPat::Array(_))
        ) {
            assign.right = streams::iteration_source(assign.right.take());
        }
    }

    fn visit_mut_expr(&mut self, expr: &mut ast::Expr) {
        let async_generator =
            matches!(expr, ast::Expr::Fn(f) if f.function.is_async && f.function.is_generator);
        expr.visit_mut_children_with(self);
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
        let outer = self.generator.take();
        let scope = self.enter_types(arrow.type_params.as_deref());
        arrow.visit_mut_children_with(self);
        self.type_scope.truncate(scope);
        if let Some(result) = arrow.return_type.take() {
            preserve_annotation(&mut arrow.type_params, result.span, result.type_ann);
        }
        self.generator = outer;
    }

    fn visit_mut_stmts(&mut self, stmts: &mut Vec<ast::Stmt>) {
        let case = std::mem::take(&mut self.case);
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
        if !case {
            self.declare_generators(stmts);
        }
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

    fn visit_mut_switch_case(&mut self, case: &mut ast::SwitchCase) {
        case.test.visit_mut_with(self);
        self.case = true;
        case.cons.visit_mut_with(self);
    }

    fn visit_mut_stmt(&mut self, statement: &mut ast::Stmt) {
        let mut inner = &mut *statement;
        let mut labels = Vec::new();
        while let ast::Stmt::Labeled(labeled) = inner {
            labels.push((labeled.span, labeled.label.clone()));
            inner = &mut labeled.body;
        }
        if let ast::Stmt::ForOf(iteration) = inner {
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
        member.visit_mut_children_with(self);
        classes::preserve_member(member);
    }
}

fn keep_expression(expr: ast::Expr, span: swc_common::Span) -> ast::Expr {
    ast::SeqExpr {
        span,
        exprs: vec![Box::new(expr)],
    }
    .into()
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
        let analysis = crate::source::analyze(&mut ast, &mut locations, top_level, unresolved)?;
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
        unresolved,
        error: None,
        generators: false,
        generator: None,
        case: false,
    };
    ast.visit_mut_with(&mut prepare);
    if let Some(error) = prepare.error {
        return Err(error);
    }
    let generators = prepare.generators;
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
    Ok((
        crate::source::SourceModule::bind(module, analysis, locations, witnesses.resources),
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

pub(crate) struct Signature<'h> {
    pub(crate) generator: Option<GeneratorKind>,
    pub(crate) type_params: &'h [perry_hir::types::TypeParam],
    pub(crate) result: &'h perry_hir::types::Type,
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

    pub(crate) fn function(function: &'h perry_hir::ir::Function) -> Self {
        Self::new(&function.type_params, &function.return_type)
    }

    pub(crate) fn closure(expr: &'h Expr) -> Option<Self> {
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
pub(crate) fn declaration_flags(
    source: &crate::source::ModuleDeclarations,
    id: LocalId,
) -> crate::engine::types::LocalFlags {
    source
        .local(id)
        .map_or(crate::engine::types::LocalFlags::GENERATED, |local| {
            local.flags
        })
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

pub(crate) fn is_object_literal(name: &str) -> bool {
    name.starts_with("__AnonShape_")
}

pub(crate) fn is_import_initializer(callee: &Expr) -> bool {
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
            functions.filter(|function| !modules::runtime_member(&function.name).is_some())
        {
            let Stmt::Return(Some(expr), _) = &function.body[0] else {
                panic!("expected constructor return");
            };
            if function.name == "builtin" {
                assert!(matches!(
                    constructors::collection(expr),
                    Some(crate::source::Constructor {
                        kind: crate::source::CollectionKind::Set,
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
pub(crate) fn static_property(part: &perry_hir::ir::ObjectPart) -> Option<&str> {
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

pub(crate) fn error_class(code: u32) -> Result<perry_mir::ErrorKind> {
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
pub(crate) use objects::{literal_option, object_literal_pairs, read_file_text};

/// Perry's generator pass also instruments ordinary closures. Their lexical
/// class environment already supplies the private key for each access.
pub(crate) fn redundant_brand(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::PrivateLexicalBrand(_)
            | Expr::PrivateLexicalBrandPush(_)
            | Expr::PrivateLexicalBrandPop
    )
}
