//! Original source coordinates for merged AST and HIR declarations.
use perry_hir::ir::Expr;
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{Diagnostic, LineStarts, Result, SourceSpan, codes};
use std::{
    collections::{HashMap, HashSet},
    path::PathBuf,
};
use swc_common::{Span, Spanned};
use swc_ecma_visit::{Visit, VisitWith};

const CONST_TUPLE: &str = "\0perry_const_tuple";
pub(crate) fn has_source_offset(offset: u32) -> bool {
    offset != 0
}

pub(crate) fn function_label(name: &str) -> &str {
    let name = display_name(name);
    if name.is_empty() || name.starts_with("callback_") {
        "anonymous function"
    } else {
        name
    }
}

/// Strip only the internal module-mangling prefix (`__perry_module_<N>_`).
pub(crate) fn strip_module_prefix(name: &str) -> &str {
    name.strip_prefix(crate::source::MODULE_PREFIX)
        .and_then(|rest| {
            let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
            (digits > 0)
                .then(|| rest.get(digits..)?.strip_prefix('_'))
                .flatten()
        })
        .unwrap_or(name)
}

/// Strip internal module-mangling prefixes (`__perry_module_<N>_`) and object-literal method
/// wrappers (`__obj_method_<name>_<N>`) for user-facing diagnostic names.
pub(crate) fn display_name(name: &str) -> &str {
    let name = strip_module_prefix(name);
    name.strip_prefix("__obj_method_")
        .and_then(|rest| {
            let (base, suffix) = rest.rsplit_once('_')?;
            (!base.is_empty() && !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()))
                .then_some(base)
        })
        .unwrap_or(name)
}

struct FunctionInfo {
    label: Option<String>,
    span: Span,
    explicit_return: bool,
}

struct SourceFile<'s> {
    path: PathBuf,
    source: &'s str,
    lines: LineStarts,
    positions: std::ops::RangeInclusive<u32>,
}

enum Access {
    Property,
    Asserted,
    Optional,
}

#[derive(Default)]
pub(crate) struct Locations<'s> {
    files: Vec<SourceFile<'s>>,
    functions: HashMap<String, FunctionInfo>,
    calls: HashMap<u32, Span>,
    members: HashMap<u32, (Span, Access)>,
    types: HashMap<String, Span>,
    imports: HashMap<String, Span>,
    operators: HashMap<u32, Span>,
    assignments: HashMap<u32, Span>,
}

impl<'s> Locations<'s> {
    pub(crate) fn bind_expression(&mut self, expr: &mut ast::Expr) {
        use swc_common::util::take::Take;
        if expr.span().is_dummy() {
            return;
        }
        match expr {
            ast::Expr::TsConstAssertion(assertion)
                if matches!(assertion.expr.unwrap_parens(), ast::Expr::Array(_)) =>
            {
                *expr = ast::SeqExpr {
                    span: assertion.span,
                    exprs: vec![Box::new(CONST_TUPLE.into()), assertion.expr.take()],
                }
                .into();
            }
            ast::Expr::Assign(a) => {
                if let ast::AssignTarget::Simple(ast::SimpleAssignTarget::Member(m)) = &a.left {
                    self.assignments.insert(m.prop.span().lo.0, a.span);
                }
            }
            ast::Expr::Bin(b) => self.bind_operator(&mut b.span, b.left.span().hi),
            ast::Expr::Cond(c) => self.bind_operator(&mut c.span, c.test.span().hi),
            _ => {}
        }
    }

    fn bind_operator(&mut self, site: &mut Span, after_left: swc_common::BytePos) {
        let full = *site;
        // Left-associated operators can share their first byte. Give the outer
        // operator the end of its left operand as its distinct HIR source offset.
        if self.operators.contains_key(&site.lo.0) {
            site.lo = after_left;
        }
        self.operators.insert(site.lo.0, full);
    }

    pub(crate) fn expression_span(&self, expr: &Expr) -> Option<Span> {
        let spans = match expr {
            Expr::Binary { .. }
            | Expr::Logical { .. }
            | Expr::Compare { .. }
            | Expr::Conditional { .. } => &self.operators,
            Expr::PropertySet { .. }
            | Expr::IndexSet { .. }
            | Expr::PutValueSet { .. }
            | Expr::StaticFieldSet { .. } => &self.assignments,
            Expr::New { .. }
            | Expr::NewDynamic { .. }
            | Expr::NewDynamicSpread { .. }
            | Expr::NativeMethodCall { .. }
            | Expr::Call { .. }
            | Expr::CallSpread { .. }
            | Expr::StaticMethodCall { .. } => &self.calls,
            _ => return None,
        };
        spans.get(&expr.byte_offset()?).copied()
    }

    pub(crate) fn add(&mut self, path: PathBuf, source: &'s str) -> Result<u32> {
        let offset = self.files.last().map_or(0, |file| *file.positions.end());
        let end = u32::try_from(u64::from(offset) + source.len() as u64 + 1).map_err(|_| {
            Diagnostic::new(
                codes::INVALID_INPUT,
                "TypeScript sources exceed the 32-bit span range",
            )
        })?;
        self.files.push(SourceFile {
            path,
            source,
            lines: LineStarts::new(source),
            positions: offset + 1..=end,
        });
        Ok(offset)
    }

    pub(crate) fn module_text(&self) -> String {
        let mut text = String::new();
        for file in &self.files {
            text.push_str(file.source);
            text.push('\n');
        }
        text
    }

    pub(crate) fn display_function_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.functions
            .get(name)
            .and_then(|info| info.label.as_deref())
            .unwrap_or_else(|| display_name(name))
    }

    pub(crate) fn register_generated(&mut self, symbol: String, span: Span, label: String) {
        self.functions.entry(symbol).or_insert(FunctionInfo {
            span,
            label: Some(label),
            explicit_return: false,
        });
    }

    pub(crate) fn has_explicit_return(&self, name: &str) -> bool {
        self.functions
            .get(name)
            .is_some_and(|info| info.explicit_return)
    }

    pub(crate) fn declaration_span(&self, name: &str) -> Option<SourceSpan> {
        self.functions
            .get(name)
            .and_then(|info| self.span(info.span))
            .or_else(|| self.function_span(name))
    }

    pub(crate) fn function_span(&self, name: &str) -> Option<SourceSpan> {
        self.functions
            .get(name)
            .filter(|info| info.label.is_none())
            .and_then(|info| self.span(info.span))
    }

    pub(crate) fn source_at(&self, position: u32) -> Option<&'s str> {
        let file = self.file_at(position)?;
        file.source
            .get((position - file.positions.start()) as usize..)
    }

    pub(crate) fn source_text(&self, span: Span) -> Option<&'s str> {
        self.source_at(span.lo.0)?
            .get(..(span.hi.0.checked_sub(span.lo.0)?) as usize)
    }

    fn member_source(&self, offset: u32) -> Option<Span> {
        Some(self.members.get(&offset)?.0)
    }

    pub(crate) fn member_text(&self, offset: u32) -> Option<&'s str> {
        self.source_text(self.member_source(offset)?)
    }

    pub(crate) fn offset_span(&self, start: u32, len: u32) -> Option<SourceSpan> {
        self.span(Span::new(
            swc_common::BytePos(start),
            swc_common::BytePos(start.saturating_add(len)),
        ))
    }

    pub(crate) fn call_span(&self, byte_offset: u32) -> Option<SourceSpan> {
        self.calls
            .get(&byte_offset)
            .and_then(|span| self.span(*span))
            .or_else(|| self.offset_span(byte_offset, 1))
    }

    pub(crate) fn permits_missing_property(&self, byte_offset: u32) -> bool {
        matches!(self.members.get(&byte_offset), Some((_, Access::Optional)))
            || self.is_javascript(byte_offset)
    }

    pub(crate) fn asserted_receiver(&self, byte_offset: u32) -> bool {
        matches!(self.members.get(&byte_offset), Some((_, Access::Asserted)))
    }

    pub(crate) fn member_span(&self, byte_offset: u32) -> Option<SourceSpan> {
        self.member_source(byte_offset)
            .and_then(|span| self.span(span))
            .or_else(|| self.call_span(byte_offset))
    }

    pub(crate) fn type_span(&self, name: &str) -> Option<SourceSpan> {
        self.types.get(name).and_then(|span| self.span(*span))
    }

    pub(crate) fn import_span(&self, source: &str) -> Option<SourceSpan> {
        self.imports
            .get(source.strip_prefix("node:").unwrap_or(source))
            .and_then(|span| self.span(*span))
    }

    pub(crate) fn annotate_call(&self, error: Diagnostic, byte_offset: u32) -> Diagnostic {
        error.with_fallback_span(self.call_span(byte_offset))
    }

    pub(crate) fn span(&self, span: Span) -> Option<SourceSpan> {
        let file = self.file_at(span.lo.0)?;
        let start = (span.lo.0 - file.positions.start()) as usize;
        let end = span.hi.0.checked_sub(*file.positions.start())? as usize;
        (end <= file.source.len()).then(|| file.lines.span(&file.path, file.source, start, end))
    }

    pub(crate) fn in_runtime(&self, position: u32) -> bool {
        self.file_at(position)
            .is_some_and(|file| file.path == std::path::Path::new(super::RUNTIME_MODULE))
    }

    // The HIR omits the position on strict assignments to a global name.
    pub(crate) fn javascript_binding(&self, offset: u32, span: Option<Span>, owner: &str) -> bool {
        let position = if has_source_offset(offset) {
            offset
        } else {
            span.or_else(|| self.functions.get(owner).map(|info| info.span))
                .map_or(1, |span| span.lo.0)
        };
        self.is_javascript(position)
    }

    pub(crate) fn is_javascript(&self, position: u32) -> bool {
        matches!(
            self.file_at(position)
                .and_then(|file| file.path.extension()?.to_str()),
            Some("js" | "mjs" | "cjs")
        )
    }

    fn file_at(&self, position: u32) -> Option<&SourceFile<'s>> {
        let index = self
            .files
            .partition_point(|file| *file.positions.end() < position);
        self.files
            .get(index)
            .filter(|file| file.positions.contains(&position))
    }

    pub(crate) fn annotate(&self, error: Diagnostic, span: Span) -> Diagnostic {
        error.with_fallback_span(self.span(span))
    }

    pub(crate) fn annotate_expression(&self, error: Diagnostic, expr: &Expr) -> Diagnostic {
        error.with_fallback_span(self.expression_span(expr).and_then(|span| self.span(span)))
    }

    pub(crate) fn collect(&mut self, module: &perry_parser::swc_ecma_ast::Module) {
        struct Collector<'a, 's> {
            locations: &'a mut Locations<'s>,
            class_name: Option<String>,
        }
        impl Visit for Collector<'_, '_> {
            fn visit_fn_decl(&mut self, function: &ast::FnDecl) {
                let name = function.ident.sym.to_string();
                self.locations.functions.insert(
                    name,
                    FunctionInfo {
                        label: None,
                        span: function.function.span,
                        explicit_return: function.function.return_type.is_some(),
                    },
                );
                function.visit_children_with(self);
            }
            fn visit_var_declarator(&mut self, decl: &ast::VarDeclarator) {
                if let (ast::Pat::Ident(ident), Some(init)) = (&decl.name, &decl.init) {
                    let info = match &**init {
                        ast::Expr::Arrow(arrow) => Some(FunctionInfo {
                            label: None,
                            span: arrow.span,
                            explicit_return: arrow.return_type.is_some(),
                        }),
                        ast::Expr::Fn(fn_expr) => Some(FunctionInfo {
                            label: None,
                            span: fn_expr.function.span,
                            explicit_return: fn_expr.function.return_type.is_some(),
                        }),
                        _ => None,
                    };
                    if let Some(info) = info {
                        let name = ident.id.sym.to_string();
                        self.locations.functions.entry(name).or_insert(info);
                    }
                }
                decl.visit_children_with(self);
            }
            fn visit_call_expr(&mut self, call: &ast::CallExpr) {
                if call.span.lo.0 != 0 {
                    let token = match &call.callee {
                        ast::Callee::Expr(callee) => match crate::source::operand(callee).expr {
                            ast::Expr::Member(m) => m.prop.span().lo,
                            ast::Expr::SuperProp(m) => m.prop.span().lo,
                            _ => call.span.lo,
                        },
                        _ => call.span.lo,
                    };
                    // Native calls use the call start, ordinary methods use the member token.
                    self.locations.calls.insert(call.span.lo.0, call.span);
                    self.locations.calls.insert(token.0, call.span);
                }
                call.visit_children_with(self);
            }
            fn visit_object_pat_prop(&mut self, prop: &ast::ObjectPatProp) {
                let key = match prop {
                    ast::ObjectPatProp::KeyValue(kv) => Some(kv.key.span()),
                    ast::ObjectPatProp::Assign(a) => Some(a.key.span()),
                    ast::ObjectPatProp::Rest(_) => None,
                };
                if let Some(span) = key {
                    self.locations
                        .members
                        .insert(span.lo.0, (span, Access::Optional));
                }
                prop.visit_children_with(self);
            }
            fn visit_opt_chain_expr(&mut self, chain: &ast::OptChainExpr) {
                if chain.optional
                    && let ast::OptChainBase::Member(member) = chain.base.as_ref()
                {
                    self.locations
                        .members
                        .insert(member.prop.span().lo.0, (member.span, Access::Optional));
                    member.visit_children_with(self);
                } else {
                    chain.visit_children_with(self);
                }
            }
            fn visit_member_expr(&mut self, member: &ast::MemberExpr) {
                let access = if crate::source::operand(&member.obj).asserted_non_null {
                    Access::Asserted
                } else {
                    Access::Property
                };
                self.locations
                    .members
                    .insert(member.prop.span().lo.0, (member.span, access));
                member.visit_children_with(self);
            }
            fn visit_new_expr(&mut self, new_expr: &ast::NewExpr) {
                if new_expr.span.lo.0 != 0 {
                    self.locations
                        .calls
                        .insert(new_expr.span.lo.0, new_expr.span);
                }
                new_expr.visit_children_with(self);
            }
            fn visit_ts_interface_decl(&mut self, decl: &ast::TsInterfaceDecl) {
                self.locations
                    .types
                    .insert(decl.id.sym.to_string(), decl.span);
                decl.visit_children_with(self);
            }
            fn visit_ts_type_alias_decl(&mut self, decl: &ast::TsTypeAliasDecl) {
                self.locations
                    .types
                    .insert(decl.id.sym.to_string(), decl.span);
                decl.visit_children_with(self);
            }
            fn visit_class_decl(&mut self, decl: &ast::ClassDecl) {
                self.locations
                    .types
                    .insert(decl.ident.sym.to_string(), decl.class.span);
                let previous = self.class_name.replace(decl.ident.sym.to_string());
                decl.visit_children_with(self);
                self.class_name = previous;
            }
            fn visit_constructor(&mut self, ctor: &ast::Constructor) {
                if let Some(class_name) = &self.class_name {
                    self.locations.functions.insert(
                        format!("{class_name}::constructor"),
                        FunctionInfo {
                            label: None,
                            span: ctor.span,
                            explicit_return: false,
                        },
                    );
                }
                ctor.visit_children_with(self);
            }
            fn visit_class_method(&mut self, method: &ast::ClassMethod) {
                if let Some(class_name) = &self.class_name
                    && let Some(name) = crate::source::declared_key(&method.key)
                {
                    let prefix = match method.kind {
                        ast::MethodKind::Method => "",
                        ast::MethodKind::Getter => "get_",
                        ast::MethodKind::Setter => "set_",
                    };
                    self.locations.functions.insert(
                        format!("{class_name}::{prefix}{name}"),
                        FunctionInfo {
                            label: None,
                            span: method.function.span,
                            explicit_return: method.function.return_type.is_some(),
                        },
                    );
                }
                method.visit_children_with(self);
            }
            fn visit_import_decl(&mut self, import: &ast::ImportDecl) {
                let source = import.src.value.to_string_lossy();
                self.locations.imports.insert(
                    source.strip_prefix("node:").unwrap_or(&source).to_owned(),
                    import.span,
                );
            }
        }
        module.visit_with(&mut Collector {
            locations: self,
            class_name: None,
        });
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum CallerKind {
    Initializer,
    Export,
    Function,
    Class,
}
