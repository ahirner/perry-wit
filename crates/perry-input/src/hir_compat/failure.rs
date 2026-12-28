use super::ast::{self, Callee, ClassMember, Expr};
use crate::source::{constructors::global, declared_key};
use perry_wit_diagnostics::{Code, codes};
use swc_common::{Span, Spanned, SyntaxContext};
use swc_ecma_visit::{Visit, VisitWith};

/// Perry still returns untyped errors for these forms. Inspect resolved syntax
/// only after lowering failed. A successful lowering may have folded a dead call.
#[cold]
pub(super) fn source_error(
    module: &ast::Module,
    unresolved: SyntaxContext,
) -> (Code, Option<Span>) {
    let mut check = Check {
        unresolved,
        failure: None,
    };
    module.visit_with(&mut check);
    check
        .failure
        .unwrap_or((codes::UNSUPPORTED_CONSTRUCT, None))
}

struct Check {
    unresolved: SyntaxContext,
    failure: Option<(Code, Option<Span>)>,
}

impl Check {
    fn record(&mut self, code: Code, span: Span) {
        self.failure = Some(match self.failure {
            None => (code, Some(span)),
            Some((prior, _)) => (prior, None),
        });
    }
}

impl Visit for Check {
    fn visit_class_member(&mut self, member: &ClassMember) {
        let key = match member {
            ClassMember::ClassProp(p) if p.is_static => Some(&p.key),
            ClassMember::Method(m) if m.is_static => Some(&m.key),
            ClassMember::AutoAccessor(a) => {
                self.record(codes::UNSUPPORTED_CONSTRUCT, a.span);
                return;
            }
            _ => None,
        };
        if let Some(key) = key
            && declared_key(key) == Some("prototype")
        {
            self.record(codes::PARSE_ERROR, key.span());
        } else {
            member.visit_children_with(self);
        }
    }

    fn visit_expr(&mut self, expr: &Expr) {
        expr.visit_children_with(self);
        match expr {
            Expr::Call(call)
                if let Callee::Expr(callee) = &call.callee
                    && let Expr::Ident(id) = callee.as_ref()
                    && id.ctxt == self.unresolved =>
            {
                let needed = match id.sym.as_ref() {
                    "atob" | "btoa" | "structuredClone"
                        if !perry_hir::patched_builtins::global_function_patched(&id.sym) =>
                    {
                        1
                    }
                    "perryResolveStaticPlugin" => 1,
                    "fetchWithAuth" => 2,
                    "fetchPostWithAuth" => 3,
                    "__perry_declared_keys" | "__perry_declared_keys_object" => {
                        if let Some(arg) = call.args.iter().find(|arg| {
                            !matches!(arg.expr.unwrap_parens(), Expr::Lit(ast::Lit::Str(_)))
                        }) {
                            self.record(codes::INTERNAL, arg.expr.span());
                        }
                        return;
                    }
                    _ => return,
                };
                if call.args.len() < needed {
                    self.record(codes::TYPE_MISMATCH, call.span);
                }
            }
            Expr::New(new) if new.args.as_ref().is_none_or(Vec::is_empty) => {
                let callee = new.callee.unwrap_with(|e| match e {
                    Expr::Paren(p) => Some(&p.expr),
                    Expr::TsAs(a) => Some(&a.expr),
                    Expr::TsTypeAssertion(a) => Some(&a.expr),
                    Expr::TsNonNull(n) => Some(&n.expr),
                    Expr::TsSatisfies(s) => Some(&s.expr),
                    _ => None,
                });
                if global(callee, self.unresolved) == Some("URL") {
                    self.record(codes::TYPE_MISMATCH, new.span);
                }
            }
            _ => {}
        }
    }
}
