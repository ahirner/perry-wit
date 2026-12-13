//! Lexically bound builtin constructors and their source operands.
use crate::hir_compat::Locations;
use perry_hir::{ir::Expr, types::Type};
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{
    Diagnostic, Result, bail_unsupported, codes, diag, ensure_unsupported, unsupported,
};
use std::collections::HashSet;
use swc_common::{DUMMY_SP, SyntaxContext, util::take::Take};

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

pub(super) fn bind(
    expr: &mut ast::Expr,
    unresolved: SyntaxContext,
    locations: &Locations<'_>,
) -> Result<()> {
    if let ast::Expr::Call(call) = expr
        && call.args.iter().all(|arg| arg.spread.is_none())
        && let ast::Callee::Expr(callee) = &call.callee
        && is_regexp(callee, unresolved)
    {
        if let ast::Expr::Ident(id) = callee.unwrap_parens() {
            // The upstream bare-call intrinsic discards the call's type marker.
            call.callee = ast::Callee::Expr(Box::new(ast::Expr::Member(ast::MemberExpr {
                span: id.span,
                obj: Box::new(ast::Expr::Ident(ast::Ident::new(
                    "globalThis".into(),
                    id.span,
                    unresolved,
                ))),
                prop: ast::MemberProp::Ident(ast::IdentName::new("RegExp".into(), id.span)),
            })));
        }
        mark(call, "perry:RegExp");
        return Ok(());
    }
    let ast::Expr::New(new) = expr else {
        return Ok(());
    };
    if is_regexp(&new.callee, unresolved)
        && new.args.iter().flatten().all(|arg| arg.spread.is_none())
    {
        *expr = constructor_call(new, "perry:new RegExp");
        return Ok(());
    }
    let ast::Expr::Ident(name) = new.callee.unwrap_parens() else {
        return Ok(());
    };
    if name.ctxt != unresolved {
        return Ok(());
    }
    let args = new.args.as_deref().unwrap_or_default();
    let kind = match name.sym.as_ref() {
        "TextDecoder" => return normalize_decoder_constructor(new, locations),
        "Map" => CollectionKind::Map,
        "Set" => CollectionKind::Set,
        _ => return Ok(()),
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
        return Err(locations.annotate(problem, new.span));
    }
    *expr = constructor_call(
        new,
        match kind {
            CollectionKind::Map => "perry:new Map",
            CollectionKind::Set => "perry:new Set",
        },
    );
    Ok(())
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

fn normalize_decoder_constructor(new: &mut ast::NewExpr, locations: &Locations) -> Result<()> {
    let Some(args) = new.args.as_mut() else {
        return Ok(());
    };
    ensure_unsupported!(
        args.len() <= 2 && args.iter().all(|a| a.spread.is_none()),
        "TextDecoder takes a literal UTF-8 label and inline options"
    );
    let Some(options) = args.get_mut(1) else {
        return Ok(());
    };
    if matches!(&*options.expr, ast::Expr::Ident(i) if i.sym == "undefined") {
        return Ok(());
    }
    let ast::Expr::Object(options) = &mut *options.expr else {
        bail_unsupported!("TextDecoder options must be an inline object");
    };
    let mut names = HashSet::new();
    for property in &mut options.props {
        let ast::PropOrSpread::Prop(property) = property else {
            bail_unsupported!("TextDecoder option spreads are unsupported");
        };
        if let ast::Prop::Shorthand(id) = &**property {
            **property = ast::Prop::KeyValue(ast::KeyValueProp {
                key: ast::PropName::Ident(ast::IdentName::new(id.sym.clone(), id.span)),
                value: Box::new(ast::Expr::Ident(id.clone())),
            });
        }
        let ast::Prop::KeyValue(field) = &**property else {
            bail_unsupported!("TextDecoder options need ordinary fields");
        };
        let name = match &field.key {
            ast::PropName::Ident(id) => id.sym.as_ref(),
            ast::PropName::Str(text) => text.value.as_str().ok_or_else(|| {
                locations.annotate(
                    Diagnostic::unsupported("TextDecoder option key is not valid UTF-8"),
                    text.span,
                )
            })?,
            _ => bail_unsupported!("TextDecoder option keys must be literal"),
        };
        ensure_unsupported!(
            matches!(name, "fatal" | "ignoreBOM") && names.insert(name),
            "unknown or repeated TextDecoder option {name}"
        );
        ensure_unsupported!(
            matches!(
                &*field.value,
                ast::Expr::Ident(_) | ast::Expr::Lit(ast::Lit::Bool(_))
            ),
            "TextDecoder constructor flags must be booleans or local bindings"
        );
    }
    Ok(())
}
