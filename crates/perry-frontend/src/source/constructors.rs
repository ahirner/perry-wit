//! Lexically bound builtin constructors and their source operands.
use crate::hir_compat::Locations;
use perry_hir::{ir::Expr, types::Type};
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{Diagnostic, Result, codes, diag, unsupported};
use swc_common::{DUMMY_SP, Span, SyntaxContext, util::take::Take};
use swc_ecma_visit::{VisitMut, VisitMutWith};

/// Perry appends live capture values to a static `new`. They supply the
/// constructor environment and never contribute to `arguments` or rest.
pub(crate) fn arguments(expr: &Expr) -> Result<(&[Expr], &[Expr])> {
    let (args, captures) = match expr {
        Expr::New {
            args,
            cap_args_appended,
            ..
        } => (args, *cap_args_appended as usize),
        Expr::NewDynamic { args, .. } => return Ok((args, &[])),
        _ => return Err(Diagnostic::internal("expected a constructor call")),
    };
    let count = args
        .len()
        .checked_sub(captures)
        .ok_or_else(|| Diagnostic::internal("invalid constructor capture count"))?;
    Ok(args.split_at(count))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CollectionKind {
    Map,
    Set,
}

impl CollectionKind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Map => "Map",
            Self::Set => "Set",
        }
    }
}

pub(crate) struct Constructor<'a> {
    pub(crate) kind: CollectionKind,
    pub(crate) types: &'a [Type],
    pub(crate) init: Option<&'a Expr>,
}

#[derive(Clone, Copy)]
pub(crate) struct RegExpArguments<'a> {
    pub(crate) construct: bool,
    pub(crate) pattern: Option<&'a Expr>,
    pub(crate) flags: Option<&'a Expr>,
    pub(crate) extra: &'a [Expr],
}

impl<'a> RegExpArguments<'a> {
    pub(crate) fn operands(self) -> impl Iterator<Item = &'a Expr> {
        self.pattern.into_iter().chain(self.flags).chain(self.extra)
    }
}

pub(crate) fn regexp(expr: &Expr) -> Option<RegExpArguments<'_>> {
    match expr {
        Expr::RegExpDynamic { pattern, flags, .. } => Some(RegExpArguments {
            construct: true,
            pattern: Some(pattern),
            flags: flags.as_deref(),
            extra: &[],
        }),
        Expr::Call {
            args, type_args, ..
        } => {
            let (marker, _) = constructor_marker(type_args)?;
            let construct = match marker {
                "perry:RegExp" => false,
                "perry:new RegExp" => true,
                _ => return None,
            };
            let mut args = args.iter();
            Some(RegExpArguments {
                construct,
                pattern: args.next(),
                flags: args.next(),
                extra: args.as_slice(),
            })
        }
        _ => None,
    }
}

pub(crate) fn collection(expr: &Expr) -> Option<Constructor<'_>> {
    let Expr::Call {
        args, type_args, ..
    } = expr
    else {
        return None;
    };
    let (marker, types) = constructor_marker(type_args)?;
    let kind = match marker {
        "perry:new Map" => CollectionKind::Map,
        "perry:new Set" => CollectionKind::Set,
        _ => return None,
    };
    Some(Constructor {
        kind,
        types,
        init: args
            .first()
            .filter(|arg| !matches!(arg, Expr::Null | Expr::Undefined)),
    })
}

fn constructor_marker(types: &[Type]) -> Option<(&str, &[Type])> {
    let (Type::Named(marker), types) = types.split_last()? else {
        return None;
    };
    Some((marker, types))
}

fn is_regexp(callee: &ast::Expr, unresolved: SyntaxContext) -> bool {
    match callee.unwrap_parens() {
        ast::Expr::Ident(id) => id.ctxt == unresolved && id.sym == "RegExp",
        ast::Expr::Member(member) => {
            matches!(member.obj.unwrap_parens(), ast::Expr::Ident(id) if id.ctxt == unresolved && id.sym == "globalThis")
                && matches!(&member.prop, ast::MemberProp::Ident(id) if id.sym == "RegExp")
        }
        _ => false,
    }
}

pub(crate) fn bind(
    module: &mut ast::Module,
    unresolved: SyntaxContext,
    locations: &Locations<'_>,
) -> Result<()> {
    struct Binder {
        unresolved: SyntaxContext,
        diagnostic: Option<(Span, Diagnostic)>,
    }
    impl VisitMut for Binder {
        fn visit_mut_expr(&mut self, expr: &mut ast::Expr) {
            expr.visit_mut_children_with(self);
            if let ast::Expr::Call(call) = expr
                && call.args.iter().all(|arg| arg.spread.is_none())
                && let ast::Callee::Expr(callee) = &call.callee
                && is_regexp(callee, self.unresolved)
            {
                if let ast::Expr::Ident(id) = callee.unwrap_parens() {
                    // The upstream bare-call intrinsic discards the call's type marker.
                    call.callee = ast::Callee::Expr(Box::new(ast::Expr::Member(ast::MemberExpr {
                        span: id.span,
                        obj: Box::new(ast::Expr::Ident(ast::Ident::new(
                            "globalThis".into(),
                            id.span,
                            self.unresolved,
                        ))),
                        prop: ast::MemberProp::Ident(ast::IdentName::new("RegExp".into(), id.span)),
                    })));
                }
                mark(call, "perry:RegExp");
                return;
            }
            let ast::Expr::New(new) = expr else { return };
            if is_regexp(&new.callee, self.unresolved)
                && new.args.iter().flatten().all(|arg| arg.spread.is_none())
            {
                *expr = constructor_call(new, "perry:new RegExp");
                return;
            }
            let ast::Expr::Ident(name) = new.callee.unwrap_parens() else {
                return;
            };
            if name.ctxt != self.unresolved {
                return;
            }
            let args = new.args.as_deref().unwrap_or_default();
            let kind = match name.sym.as_ref() {
                "Map" => CollectionKind::Map,
                "Set" => CollectionKind::Set,
                _ => return,
            };
            let problem = if args.len() > 1 || args.iter().any(|arg| arg.spread.is_some()) {
                Some(unsupported!(
                    "{} takes at most one iterable argument",
                    name.sym
                ))
            } else {
                match (kind, new.type_args.as_ref().map(|args| args.params.len())) {
                    (CollectionKind::Map, Some(n)) if n != 2 => Some(diag!(
                        codes::TYPE_MISMATCH,
                        "new Map takes key and value type arguments"
                    )),
                    (CollectionKind::Set, Some(n)) if n != 1 => Some(diag!(
                        codes::TYPE_MISMATCH,
                        "new Set takes one element type argument"
                    )),
                    _ => None,
                }
            };
            if let Some(problem) = problem {
                self.diagnostic.get_or_insert((new.span, problem));
                return;
            }
            *expr = constructor_call(
                new,
                match kind {
                    CollectionKind::Map => "perry:new Map",
                    CollectionKind::Set => "perry:new Set",
                },
            );
        }
    }
    let mut binder = Binder {
        unresolved,
        diagnostic: None,
    };
    module.visit_mut_with(&mut binder);
    match binder.diagnostic {
        Some((span, err)) => Err(locations.annotate(err, span)),
        None => Ok(()),
    }
}

/// A source identifier cannot contain a colon or space. Perry retains named type
/// arguments on a Call, including its original arguments and diagnostic span.
fn mark(call: &mut ast::CallExpr, marker: &str) {
    let types = call.type_args.get_or_insert_with(|| {
        Box::new(ast::TsTypeParamInstantiation {
            span: DUMMY_SP,
            params: Vec::new(),
        })
    });
    types
        .params
        .push(Box::new(ast::TsType::TsTypeRef(ast::TsTypeRef {
            span: DUMMY_SP,
            type_name: ast::TsEntityName::Ident(ast::Ident::new_no_ctxt(marker.into(), DUMMY_SP)),
            type_params: None,
        })));
}

fn constructor_call(new: &mut ast::NewExpr, marker: &str) -> ast::Expr {
    let mut call = ast::CallExpr {
        span: new.span,
        ctxt: new.ctxt,
        callee: ast::Callee::Expr(new.callee.take()),
        type_args: new.type_args.take(),
        args: new.args.take().unwrap_or_default(),
    };
    mark(&mut call, marker);
    ast::Expr::Call(call)
}
