//! Source validation, lexical binding facts and expression locations from SWC.
use crate::engine::types::LocalFlags;
use crate::hir_compat::Locations;
pub(crate) mod constructors;
pub(crate) use constructors::{CollectionKind, Constructor};
mod names;
mod parser;
mod program;
mod statics;
mod strings;
pub(crate) use constructors::RegExpArguments;
pub(crate) use names::{FreshNames, MODULE_PREFIX, is_reserved_binding, module_binding_name};
pub(crate) use parser::parse;
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{Result, unsupported};
pub(crate) use program::{
    Arguments, Bodies, Callee, CallerKind, InstanceBodies, InstanceClass, InstanceFunction,
    ModuleDeclarations, SourceCall, SourceModule, authored_body,
};
pub(crate) use statics::StaticMethod;
use std::collections::{HashMap, HashSet};
pub(crate) use strings::ConstantStrings;
use swc_common::Span;
use swc_ecma_visit::{Visit, VisitMut, VisitMutWith, VisitWith};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ClassId(pub(crate) perry_hir::ir::ClassId);

pub(crate) use perry_hir::ir::ClassComputedMemberKind as MemberKind;

pub(crate) fn has_parent(class: &perry_hir::ir::Class) -> bool {
    class.extends.is_some() || class.extends_name.is_some() || class.extends_expr.is_some()
}

impl ClassId {
    pub(crate) fn of(class: &perry_hir::ir::Class) -> Option<Self> {
        (!crate::hir_compat::is_object_literal(&class.name)).then_some(Self(class.id))
    }
}

/// Lexical facts about one binding name or pattern, keyed by its start offset.
/// The scanner records a site only when it learns a fact there. A declaration without a record,
/// such as an unannotated parameter, a `catch` binding or a nested function name, has no facts.
#[derive(Clone, Copy, Default)]
struct SourceBinding {
    inferred_end: Option<u32>,
    flags: LocalFlags,
}

pub(crate) fn validate_ast(module: &ast::Module, locations: &Locations<'_>) -> Result<()> {
    #[derive(Default)]
    struct SyntaxValidator {
        invalid_surrogate: Option<Span>,
        from_async: Option<Span>,
        enum_decl: Option<Span>,
    }

    impl Visit for SyntaxValidator {
        fn visit_ts_enum_decl(&mut self, decl: &ast::TsEnumDecl) {
            if !decl.declare {
                self.enum_decl.get_or_insert(decl.span);
            }
        }
        fn visit_str(&mut self, string: &ast::Str) {
            if string.value.as_str().is_none() {
                self.invalid_surrogate.get_or_insert(string.span);
            }
        }
        fn visit_tpl_element(&mut self, text: &ast::TplElement) {
            if text.cooked.as_ref().is_some_and(|v| v.as_str().is_none()) {
                self.invalid_surrogate.get_or_insert(text.span);
            }
        }
        // `perry-hir` reads `Array.fromAsync` as a global binding `fromAsync`.
        fn visit_member_expr(&mut self, member: &ast::MemberExpr) {
            if matches!(member.obj.as_ref(), ast::Expr::Ident(id) if id.sym == "Array")
                && matches!(&member.prop, ast::MemberProp::Ident(id) if id.sym == "fromAsync")
            {
                self.from_async.get_or_insert(member.span);
            }
            member.visit_children_with(self);
        }
    }

    let mut v = SyntaxValidator::default();
    module.visit_with(&mut v);
    for (hit, msg) in [
        (
            v.invalid_surrogate,
            "lone UTF-16 surrogate in a string literal; Perry strings contain Unicode scalars only",
        ),
        (v.from_async, "Array.fromAsync is not supported"),
        (
            v.enum_decl,
            "TypeScript enum declarations are not supported yet; use a union of string or number literals instead",
        ),
    ] {
        if let Some(span) = hit {
            return Err(locations.annotate(unsupported!("{msg}"), span));
        }
    }
    Ok(())
}

#[derive(Default)]
pub(crate) struct Analysis {
    pub(crate) using_sites: HashSet<u32>,
    bindings: HashMap<u32, SourceBinding>,
    pub(crate) classes: HashSet<ast::Id>,
    arrays: HashSet<ast::Id>,
    pub(crate) sparse_arrays: bool,
    /// The `name` of each anonymous function, arrow and class expression, by start offset.
    function_names: HashMap<u32, FunctionName>,
    /// The start offsets of the methods, getters and setters of object literals, which are no
    /// constructors.
    methods: HashSet<u32>,

    pub(crate) names: FreshNames,
}

impl Analysis {
    fn binding(&mut self, span: Span) -> &mut SourceBinding {
        self.bindings.entry(span.lo.0).or_default()
    }

    pub(crate) fn array_source(&self, source: &ast::Expr) -> bool {
        match source {
            ast::Expr::Array(array) => !array.elems.is_empty(),
            ast::Expr::Ident(id) => self.arrays.contains(&id.to_id()),
            ast::Expr::Paren(paren) => self.array_source(&paren.expr),
            _ => false,
        }
    }

    pub(crate) fn record_iteration(&mut self, span: Span) {
        self.record_inferred(span);
        self.binding(span).flags.insert(LocalFlags::FOR_OF);
    }

    /// A binding at `span` that the compiler declares without a type annotation.
    pub(crate) fn record_inferred(&mut self, span: Span) {
        self.binding(span).inferred_end = Some(span.hi.0);
    }

    /// The `name` of the anonymous function, arrow or class expression starting at `lo`, which
    /// Perry displays under the name of an enclosing binding.
    pub(crate) fn function_name(&self, lo: u32) -> Option<&FunctionName> {
        self.function_names.get(&lo)
    }

    /// Records that `value`, if an anonymous function, arrow or class expression, takes `name`
    /// (NamedEvaluation); it has none elsewhere.
    fn name_function(&mut self, value: &ast::Expr, name: FunctionName) {
        if let Some(lo) = anonymous_function(value) {
            self.function_names.insert(lo, name);
        }
    }
}

/// The `name` an anonymous function, arrow or class expression takes from where it stands.
pub(crate) enum FunctionName {
    /// It stands where nothing names it, so its `name` is empty.
    Unnamed,
    /// A binding, an assignment to a name, a property or field key, a default or
    /// `export default` names it.
    Named(String),
    /// A computed key names it when the program runs.
    Computed,
}

impl FunctionName {
    fn of_key(key: &ast::PropName) -> Self {
        match key {
            ast::PropName::Ident(key) => Self::Named(key.sym.to_string()),
            ast::PropName::Str(key) => key
                .value
                .as_str()
                .map_or(Self::Computed, |key| Self::Named(key.to_owned())),
            ast::PropName::Num(key) if key.value.fract() == 0.0 && key.value.abs() < 1e21 => {
                Self::Named(format!("{}", key.value as i128))
            }
            _ => Self::Computed,
        }
    }
}

/// The start offset of an anonymous function, arrow or class expression, inside parentheses and
/// type assertions, which IsAnonymousFunctionDefinition sees through.
fn anonymous_function(expr: &ast::Expr) -> Option<u32> {
    match expr {
        ast::Expr::Paren(inner) => anonymous_function(&inner.expr),
        ast::Expr::TsAs(inner) => anonymous_function(&inner.expr),
        ast::Expr::TsTypeAssertion(inner) => anonymous_function(&inner.expr),
        ast::Expr::TsNonNull(inner) => anonymous_function(&inner.expr),
        ast::Expr::TsSatisfies(inner) => anonymous_function(&inner.expr),
        ast::Expr::TsConstAssertion(inner) => anonymous_function(&inner.expr),
        ast::Expr::Fn(function) if function.ident.is_none() => Some(function.function.span.lo.0),
        ast::Expr::Arrow(arrow) => Some(arrow.span.lo.0),
        ast::Expr::Class(class) if class.ident.is_none() => Some(class.class.span.lo.0),
        _ => None,
    }
}

pub(crate) fn analyze(
    module: &mut ast::Module,
    locations: &mut Locations<'_>,
    top_level: swc_common::SyntaxContext,
) -> Analysis {
    struct AstScanner<'a, 's> {
        locations: &'a mut Locations<'s>,
        top_level: swc_common::SyntaxContext,
        analysis: Analysis,
    }

    impl AstScanner<'_, '_> {
        fn record_pattern(&mut self, pat: &ast::Pat, parameter: bool) {
            walk_pattern(pat, false, &mut |site, annotated| {
                let (span, name) = match site {
                    BindingSite::Name(name) => (name.span, Some(name)),
                    BindingSite::Pattern(span) => (span, None),
                };
                if let Some(name) = name
                    && !name.optional
                    && let Some(ann) = &name.type_ann
                    && ann.type_ann.is_ts_array_type()
                {
                    self.analysis.arrays.insert(name.to_id());
                }
                if parameter {
                    if annotated {
                        self.analysis
                            .binding(span)
                            .flags
                            .insert(LocalFlags::PARAM_ANNOTATED);
                    }
                } else if let Some(name) = name {
                    let binding = self.analysis.binding(span);
                    if !annotated {
                        binding.inferred_end = Some(span.hi.0);
                    }
                    if name.ctxt == self.top_level {
                        binding.flags.insert(LocalFlags::MODULE);
                    }
                }
            });
        }
    }

    impl VisitMut for AstScanner<'_, '_> {
        fn visit_mut_using_decl(&mut self, decl: &mut ast::UsingDecl) {
            self.analysis.using_sites.insert(decl.span.lo.0);
            self.analysis
                .using_sites
                .extend(decl.decls.iter().map(|binding| binding.span.lo.0));
            decl.visit_mut_children_with(self);
        }

        fn visit_mut_class_decl(&mut self, decl: &mut ast::ClassDecl) {
            self.analysis.classes.insert(decl.ident.to_id());
            decl.visit_mut_children_with(self);
        }

        fn visit_mut_ident(&mut self, ident: &mut ast::Ident) {
            self.analysis.names.reserve(&ident.sym);
        }

        fn visit_mut_new_expr(&mut self, expr: &mut ast::NewExpr) {
            self.analysis.sparse_arrays |=
                expr.callee.as_ident().is_some_and(|id| id.sym == "Array")
                    && expr.args.as_ref().is_some_and(|args| args.len() == 1);
            expr.visit_mut_children_with(self);
        }

        fn visit_mut_array_lit(&mut self, array: &mut ast::ArrayLit) {
            self.analysis.sparse_arrays |= array.elems.iter().any(Option::is_none);
            array.visit_mut_children_with(self);
        }
        fn visit_mut_param(&mut self, param: &mut ast::Param) {
            self.record_pattern(&param.pat, true);
            param.visit_mut_children_with(self);
        }
        fn visit_mut_arrow_expr(&mut self, arrow: &mut ast::ArrowExpr) {
            for pat in &arrow.params {
                self.record_pattern(pat, true);
            }
            arrow.visit_mut_children_with(self);
        }
        fn visit_mut_for_stmt(&mut self, stmt: &mut ast::ForStmt) {
            if let Some(ast::VarDeclOrExpr::VarDecl(var)) = &stmt.init
                && var.kind == ast::VarDeclKind::Let
            {
                for decl in &var.decls {
                    pattern_bindings(&decl.name, &mut |id, _| {
                        self.analysis
                            .binding(id.span)
                            .flags
                            .insert(LocalFlags::FOR_HEAD);
                    });
                }
            }
            stmt.visit_mut_children_with(self);
        }
        fn visit_mut_for_head(&mut self, head: &mut ast::ForHead) {
            if let ast::ForHead::VarDecl(var) = head {
                for decl in &mut var.decls {
                    self.record_pattern(&decl.name, false);
                    decl.visit_mut_children_with(self);
                }
            } else {
                head.visit_mut_children_with(self);
            }
        }
        fn visit_mut_var_decl(&mut self, declaration: &mut ast::VarDecl) {
            for decl in &mut declaration.decls {
                if let ast::Pat::Ident(name) = &decl.name {
                    if let Some(init) = &decl.init {
                        let named = FunctionName::Named(name.sym.to_string());
                        self.analysis.name_function(init, named);
                    }
                    match &decl.init {
                        None => self
                            .analysis
                            .binding(name.span)
                            .flags
                            .insert(LocalFlags::DEFERRED),
                        Some(init)
                            if matches!(
                                init.unwrap_parens(),
                                ast::Expr::TsAs(_) | ast::Expr::TsTypeAssertion(_)
                            ) =>
                        {
                            self.analysis
                                .binding(name.span)
                                .flags
                                .insert(LocalFlags::ASSERTED);
                        }
                        Some(init)
                            if declaration.kind == ast::VarDeclKind::Const
                                && name.type_ann.is_none()
                                && self.analysis.array_source(init) =>
                        {
                            self.analysis.arrays.insert(name.to_id());
                        }
                        _ => {}
                    }
                }
                self.record_pattern(&decl.name, false);
                decl.visit_mut_children_with(self);
            }
        }
        fn visit_mut_update_expr(&mut self, update: &mut ast::UpdateExpr) {
            strip_target_assertions(&mut update.arg);
            update.visit_mut_children_with(self);
        }
        fn visit_mut_simple_assign_target(&mut self, target: &mut ast::SimpleAssignTarget) {
            if let ast::SimpleAssignTarget::Paren(group) = target {
                strip_target_assertions(&mut group.expr);
            }
            target.visit_mut_children_with(self);
        }
        fn visit_mut_assign_expr(&mut self, assign: &mut ast::AssignExpr) {
            use ast::AssignOp::{AndAssign, Assign, NullishAssign, OrAssign};
            if matches!(assign.op, Assign | AndAssign | OrAssign | NullishAssign)
                && let ast::AssignTarget::Simple(ast::SimpleAssignTarget::Ident(name)) =
                    &assign.left
            {
                let named = FunctionName::Named(name.sym.to_string());
                self.analysis.name_function(&assign.right, named);
            }
            assign.visit_mut_children_with(self);
        }
        fn visit_mut_key_value_prop(&mut self, prop: &mut ast::KeyValueProp) {
            // `__proto__: value` sets the prototype instead of defining a property.
            let proto = match &prop.key {
                ast::PropName::Ident(key) => key.sym == "__proto__",
                ast::PropName::Str(key) => key.value.as_str() == Some("__proto__"),
                _ => false,
            };
            if !proto {
                self.analysis
                    .name_function(&prop.value, FunctionName::of_key(&prop.key));
            }
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_method_prop(&mut self, prop: &mut ast::MethodProp) {
            self.analysis.methods.insert(prop.function.span.lo.0);
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_getter_prop(&mut self, prop: &mut ast::GetterProp) {
            self.analysis.methods.insert(prop.span.lo.0);
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_setter_prop(&mut self, prop: &mut ast::SetterProp) {
            self.analysis.methods.insert(prop.span.lo.0);
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_class_prop(&mut self, prop: &mut ast::ClassProp) {
            if let Some(value) = &prop.value {
                self.analysis
                    .name_function(value, FunctionName::of_key(&prop.key));
            }
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_private_prop(&mut self, prop: &mut ast::PrivateProp) {
            if let Some(value) = &prop.value {
                let named = FunctionName::Named(format!("#{}", prop.key.name));
                self.analysis.name_function(value, named);
            }
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_assign_pat(&mut self, pattern: &mut ast::AssignPat) {
            if let ast::Pat::Ident(name) = pattern.left.as_ref() {
                let named = FunctionName::Named(name.sym.to_string());
                self.analysis.name_function(&pattern.right, named);
            }
            pattern.visit_mut_children_with(self);
        }
        fn visit_mut_assign_pat_prop(&mut self, prop: &mut ast::AssignPatProp) {
            if let Some(value) = &prop.value {
                let named = FunctionName::Named(prop.key.sym.to_string());
                self.analysis.name_function(value, named);
            }
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_export_default_expr(&mut self, export: &mut ast::ExportDefaultExpr) {
            let named = FunctionName::Named("default".to_owned());
            self.analysis.name_function(&export.expr, named);
            export.visit_mut_children_with(self);
        }
        fn visit_mut_expr(&mut self, expr: &mut ast::Expr) {
            if matches!(
                expr,
                ast::Expr::Fn(_) | ast::Expr::Arrow(_) | ast::Expr::Class(_)
            ) && let Some(lo) = anonymous_function(expr)
            {
                (self.analysis.function_names)
                    .entry(lo)
                    .or_insert(FunctionName::Unnamed);
            }
            expr.visit_mut_children_with(self);
            self.locations.bind_expression(expr);
        }
    }

    fn strip_target_assertions(expr: &mut ast::Expr) {
        use swc_common::util::take::Take;
        loop {
            let inner = match expr {
                ast::Expr::Paren(p) => &mut p.expr,
                ast::Expr::TsAs(a) => &mut a.expr,
                ast::Expr::TsTypeAssertion(a) => &mut a.expr,
                ast::Expr::TsNonNull(a) => &mut a.expr,
                ast::Expr::TsSatisfies(a) => &mut a.expr,
                _ => return,
            };
            *expr = *inner.take();
        }
    }

    let mut scanner = AstScanner {
        locations,
        top_level,
        analysis: Analysis::default(),
    };
    module.visit_mut_with(&mut scanner);
    scanner.analysis
}

enum BindingSite<'a> {
    Name(&'a ast::BindingIdent),
    Pattern(Span),
}

pub(crate) fn pattern_bindings<'a>(
    pat: &'a ast::Pat,
    visit: &mut impl FnMut(&'a ast::Ident, bool),
) {
    walk_pattern(pat, false, &mut |site, annotated| {
        if let BindingSite::Name(id) = site {
            visit(id, annotated);
        }
    });
}

fn walk_pattern<'a>(
    pat: &'a ast::Pat,
    inherited: bool,
    visit: &mut impl FnMut(BindingSite<'a>, bool),
) {
    match pat {
        ast::Pat::Ident(binding) => visit(
            BindingSite::Name(binding),
            inherited || binding.type_ann.is_some(),
        ),
        ast::Pat::Array(array) => {
            let annotated = inherited || array.type_ann.is_some();
            visit(BindingSite::Pattern(array.span), annotated);
            for element in array.elems.iter().flatten() {
                walk_pattern(element, annotated, visit);
            }
        }
        ast::Pat::Object(object) => {
            let annotated = inherited || object.type_ann.is_some();
            visit(BindingSite::Pattern(object.span), annotated);
            for prop in &object.props {
                match prop {
                    ast::ObjectPatProp::KeyValue(kv) => walk_pattern(&kv.value, annotated, visit),
                    ast::ObjectPatProp::Assign(assign) => {
                        visit(BindingSite::Name(&assign.key), annotated)
                    }
                    ast::ObjectPatProp::Rest(rest) => walk_pattern(&rest.arg, annotated, visit),
                }
            }
        }
        ast::Pat::Rest(rest) => {
            let annotated = inherited || rest.type_ann.is_some();
            visit(BindingSite::Pattern(rest.span), annotated);
            walk_pattern(&rest.arg, annotated, visit);
        }
        ast::Pat::Assign(assign) => walk_pattern(&assign.left, inherited, visit),
        ast::Pat::Invalid(_) | ast::Pat::Expr(_) => {}
    }
}
