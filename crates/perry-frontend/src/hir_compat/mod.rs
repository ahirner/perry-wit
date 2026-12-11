//! The boundary for source facts and compiler-generated forms that Perry HIR erases.
use crate::modules;
use perry_hir::{
    ir::{CompareOp, Expr, Stmt},
    types::LocalId,
};
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{Diagnostic, bail_internal, codes};
#[cfg(test)]
use std::collections::HashMap;
use swc_common::util::take::Take;
use swc_common::{GLOBALS, Globals, Mark, SyntaxContext};
use swc_ecma_transforms_base::resolver;
use swc_ecma_visit::{VisitMut, VisitMutWith};

mod calls;
mod classes;
mod declarations;
mod dispose;
pub(crate) use calls::{
    Delegate, LiteralOp, MemberKey, RuntimeCall, call_arguments, class_receiver, collection_slot,
    global_name, global_receiver, instance_class, member, member_assignment, runtime_call,
};
pub(crate) use classes::{
    ClassOp, FreshStatics, StaticInit, class_op, direct_constructor, hidden_field, is_static_block,
    private_field, super_arguments, super_method,
};
pub(crate) use dispose::{dispose_method, is_dispose_symbol, take_dispose_aliases};
mod locations;
pub(crate) use calls::{is_array_insertion, is_response_json, is_source_extern, is_uint8_array};
pub(crate) use locations::{Locations, non_null_assertion};
pub(crate) use locations::{display_name, function_label, has_source_offset, strip_module_prefix};
mod iteration;
pub(crate) use iteration::selected_operand;
mod methods;
pub(crate) use iteration::{Availability, Binding, Locals, RecordExpr};
mod streams;
mod timers;
mod witnesses;
pub(crate) use streams::is_writable_to_web;
pub(crate) use timers::is_timer_module;
pub(crate) use witnesses::{
    ExportDeclaration, ResourceClass, ResourceClasses, SourceWitness, Target, Witnesses,
    adapter_name,
};

struct Prepare<'a> {
    analysis: &'a mut crate::source::Analysis,
    result_aliases: Vec<ast::ModuleItem>,
    unresolved: SyntaxContext,
    error: Option<Diagnostic>,
    generators: bool,
    in_generator: bool,
    /// Whether the statement list visited next is the consequent of a `switch` case, whose
    /// declarations the whole `switch` block holds.
    case: bool,
}

impl Prepare<'_> {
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
    fn visit_mut_ts_type_element(&mut self, member: &mut ast::TsTypeElement) {
        member.visit_mut_children_with(self);
        if let ast::TsTypeElement::TsMethodSignature(method) = member
            && let Some(result) = method.type_ann.take()
        {
            let span = method.span;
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

    fn visit_mut_decl(&mut self, decl: &mut ast::Decl) {
        if let ast::Decl::TsInterface(interface) = decl
            && interface.extends.is_empty()
            && matches!(
                interface.body.body.as_slice(),
                [ast::TsTypeElement::TsIndexSignature(_)]
            )
        {
            // Perry retains index signatures on type literals but drops them on interfaces.
            *decl = ast::TsTypeAliasDecl {
                span: interface.span,
                declare: interface.declare,
                id: interface.id.take(),
                type_params: interface.type_params.take(),
                type_ann: Box::new(ast::TsType::TsTypeLit(ast::TsTypeLit {
                    span: interface.body.span,
                    members: std::mem::take(&mut interface.body.body),
                })),
            }
            .into();
        }
        decl.visit_mut_children_with(self);
    }

    fn visit_mut_function(&mut self, function: &mut ast::Function) {
        self.generators |= function.is_generator;
        let outer = std::mem::replace(&mut self.in_generator, function.is_generator);
        function.visit_mut_children_with(self);
        self.in_generator = outer;
    }

    fn visit_mut_arrow_expr(&mut self, arrow: &mut ast::ArrowExpr) {
        let outer = std::mem::take(&mut self.in_generator);
        arrow.visit_mut_children_with(self);
        if let Some(result) = &arrow.return_type {
            // Lower the annotation in the same type environment. Perry's arrow closure drops it.
            let name = format!("{ARROW_RESULT}{}", arrow.span.lo.0);
            self.result_aliases.push(
                ast::TsTypeAliasDecl {
                    span: result.span,
                    declare: false,
                    id: ast::Ident::new_no_ctxt(name.into(), result.span),
                    type_params: arrow.type_params.clone(),
                    type_ann: result.type_ann.clone(),
                }
                .into(),
            );
        }
        self.in_generator = outer;
    }

    fn visit_mut_stmts(&mut self, stmts: &mut Vec<ast::Stmt>) {
        let case = std::mem::take(&mut self.case);
        stmts.visit_mut_children_with(self);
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
        if let ast::Stmt::ForOf(iteration) = statement {
            match self.lower_for_of(iteration.take()) {
                Ok(lowered) => *statement = lowered,
                Err(error) => {
                    self.error.get_or_insert(error);
                    return;
                }
            }
        }
        statement.visit_mut_children_with(self);
    }

    fn visit_mut_call_expr(&mut self, call: &mut ast::CallExpr) {
        call.visit_mut_children_with(self);
        methods::preserve_arguments(call, self.unresolved, &self.analysis.classes);
    }

    fn visit_mut_opt_call(&mut self, call: &mut ast::OptCall) {
        call.visit_mut_children_with(self);
        methods::preserve_optional_arguments(call);
    }

    fn visit_mut_class_prop(&mut self, prop: &mut ast::ClassProp) {
        prop.visit_mut_children_with(self);
        classes::preserve_field_type(prop);
    }
}

pub(crate) fn lower<'s, 'r>(
    loaded: modules::Loaded<'s>,
    identity: &str,
    world: Option<(&'r wit_parser::Resolve, wit_parser::WorldId)>,
) -> Result<(crate::source::SourceModule<'s>, Vec<SourceWitness<'r>>)> {
    let mut ast = loaded.module;
    let mut locations = loaded.locations;
    let (witnesses, top_level, unresolved) = GLOBALS.set(&Globals::new(), || {
        let unresolved = Mark::new();
        let top_level = Mark::new();
        ast.visit_mut_with(&mut resolver(unresolved, top_level, true));
        let unresolved = SyntaxContext::empty().apply_mark(unresolved);
        locations.collect(&ast);
        timers::check_imports(&ast, &locations)?;
        declarations::check(&ast, &locations)?;
        crate::source::constructors::bind(&mut ast, unresolved, &locations)?;
        streams::preserve_options(&mut ast, unresolved, &locations)?;
        Ok::<_, Diagnostic>((
            witnesses::resolve(&ast, &loaded.exports, world, &mut locations, unresolved)?,
            SyntaxContext::empty().apply_mark(top_level),
            unresolved,
        ))
    })?;
    let mut analysis = crate::source::analyze(&mut ast, &mut locations, top_level);
    let mut prepare = Prepare {
        analysis: &mut analysis,
        result_aliases: Vec::new(),
        unresolved,
        error: None,
        generators: false,
        in_generator: false,
        case: false,
    };
    ast.visit_mut_with(&mut prepare);
    if let Some(error) = prepare.error {
        return Err(error);
    }
    let generators = prepare.generators;
    ast.body.extend(prepare.result_aliases);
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
    if generators {
        perry_transform::transform_generators_without_private_frames(&mut module);
    }
    for class in &mut module.classes {
        for field in &mut class.fields {
            if private_field(field) {
                field.name = perry_hir::private_names::private_value_key(class.id, &field.name);
            }
        }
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

pub(crate) const ARROW_RESULT: &str = "perry:arrow-result:";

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
                        init: None,
                        ..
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

    #[test]
    fn typed_array_bindings_reach_perry_for_of() {
        let source = r#"
function walk<T>(items: T[]) {
    const local: T[] = items, alias = local, literal = [1, 2];
    for (const x of items) {}
    for (const x of local) {}
    for (const x of alias) {}
    for (const x of literal) {}
    { const items = "text"; for (const scalar of items) {} }
}"#;
        let modules = std::collections::BTreeMap::new();
        let loaded = modules::load(source, "loops.ts", &modules, &HashMap::new()).unwrap();
        let (lowered, _) = lower(loaded, "loops.ts", None).unwrap();
        let adapted: Vec<_> = lowered
            .declarations
            .locals
            .iter()
            .flatten()
            .filter(|local| {
                local
                    .flags
                    .contains(crate::engine::types::LocalFlags::FOR_OF)
                    && lowered.locations.is_entry_span(local.span)
            })
            .map(|local| lowered.locations.source_text(local.span).unwrap())
            .collect();
        assert_eq!(adapted, ["for (const scalar of items) {}"]);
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

pub(crate) fn literal_properties(
    parts: &[perry_hir::ir::ObjectPart],
) -> Option<Vec<(&str, &Expr)>> {
    parts
        .iter()
        .map(|part| Some((static_property(part)?, part.value())))
        .collect()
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

pub(crate) fn tuple_position(index: &perry_hir::ir::Expr) -> Option<usize> {
    use perry_hir::ir::Expr;
    match index {
        Expr::Number(n) if *n >= 0.0 && n.fract() == 0.0 => Some(*n as usize),
        Expr::Integer(n) => usize::try_from(*n).ok(),
        _ => None,
    }
}
