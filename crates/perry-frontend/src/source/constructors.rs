//! Lexically bound builtin constructors and their source operands.
use crate::hir_compat::Locations;
use perry_hir::{ir::Expr, types::Type};
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{
    Diagnostic, Result, bail_unsupported, codes, diag, ensure_unsupported, unsupported,
};
use std::collections::HashSet;
use swc_common::{DUMMY_SP, SyntaxContext, util::take::Take};
use swc_ecma_utils::ExprFactory;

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
    (args.len().checked_sub(captures))
        .and_then(|count| args.split_at_checked(count))
        .ok_or_else(|| Diagnostic::internal("invalid constructor capture count"))
}

pub(crate) use perry_mir::iteration::CollectionKind;

pub(crate) struct Constructor<'a> {
    pub(crate) kind: CollectionKind,
    pub(crate) name: &'a str,
    pub(crate) types: &'a [Type],
    pub(crate) args: &'a [Expr],
}

fn collection_kind(name: &str) -> Option<CollectionKind> {
    let home = perry_mir::BuiltinHome::class(name.strip_prefix("Weak").unwrap_or(name))?;
    CollectionKind::of_home(home)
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
    let (construct, pattern, flags, extra) = match expr {
        Expr::RegExpDynamic {
            pattern,
            flags,
            is_call,
        } => (!is_call, Some(pattern.as_ref()), flags.as_deref(), &[][..]),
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
            (construct, args.next(), args.next(), args.as_slice())
        }
        _ => return None,
    };
    Some(RegExpArguments {
        construct,
        pattern,
        flags: flags.filter(|v| !matches!(v, Expr::Undefined)),
        extra,
    })
}

pub(crate) fn collection(expr: &Expr) -> Option<Constructor<'_>> {
    let Expr::Call {
        args, type_args, ..
    } = expr
    else {
        return None;
    };
    let (marker, types) = constructor_marker(type_args)?;
    let name = marker.strip_prefix("perry:new ")?;
    Some(Constructor {
        kind: collection_kind(name)?,
        name,
        types,
        args: match args.as_slice() {
            [Expr::Null | Expr::Undefined] => &[],
            args => args,
        },
    })
}

pub(super) fn by_value(types: &[Type]) -> bool {
    matches!(constructor_marker(types), Some(("perry:new", _)))
}

fn constructor_marker(types: &[Type]) -> Option<(&str, &[Type])> {
    let (Type::Named(marker), types) = types.split_last()? else {
        return None;
    };
    Some((marker, types))
}

fn global(callee: &ast::Expr, unresolved: SyntaxContext) -> Option<&str> {
    match callee.unwrap_parens() {
        ast::Expr::Ident(id) if id.ctxt == unresolved => Some(&id.sym),
        ast::Expr::Member(member) if matches!(member.obj.unwrap_parens(), ast::Expr::Ident(id) if id.ctxt == unresolved && id.sym == "globalThis") => {
            crate::modules::static_name(&member.prop)
        }
        _ => None,
    }
}

/// Whether `Function` throws for its constant arguments.
fn rejects_text(args: &[ast::ExprOrSpread]) -> bool {
    let texts = args.iter().map(|arg| match arg.spread {
        None => super::scripts::constant_text(&arg.expr),
        Some(_) => None,
    });
    let Some(mut texts) = texts.collect::<Option<Vec<_>>>() else {
        return false;
    };
    let body = texts.pop().unwrap_or_default();
    let params = texts.join(",");
    !super::parser::is_script(&format!("(function ({params}\n) {{\n{body}\n}})"))
}

pub(super) fn bind(
    expr: &mut ast::Expr,
    unresolved: SyntaxContext,
    locations: &Locations<'_>,
) -> Result<()> {
    let (callee, args) = match expr {
        ast::Expr::New(new) => (Some(&*new.callee), new.args.as_mut()),
        ast::Expr::Call(call) => (call.callee.as_expr().map(|e| &**e), Some(&mut call.args)),
        _ => return Ok(()),
    };
    if callee.and_then(|callee| global(callee, unresolved)) == Some("Function")
        && let Some(args) = args
        && rejects_text(args)
    {
        // Perry throws the `SyntaxError` only for a text that its own parser rejects.
        *args = vec![ast::Expr::from("}").into()];
        return Ok(());
    }
    if let ast::Expr::Call(call) = expr
        && call.args.iter().all(|arg| arg.spread.is_none())
        && let ast::Callee::Expr(callee) = &call.callee
        && global(callee, unresolved) == Some("RegExp")
    {
        mark(call, "perry:RegExp");
        return Ok(());
    }
    let ast::Expr::New(new) = expr else {
        return Ok(());
    };
    let builtin = global(&new.callee, unresolved);
    if matches!(builtin, Some("DataView" | "WeakRef"))
        || builtin.is_some_and(|name| {
            perry_hir::ir::typed_array_kind_for_name(name).is_some()
                && new
                    .args
                    .as_ref()
                    .is_some_and(|args| args.len() > 1 || args.iter().any(|a| a.spread.is_some()))
        })
        || builtin == Some("URL")
            && new
                .args
                .as_ref()
                .is_some_and(|args| args.len() > 2 || args.iter().any(|arg| arg.spread.is_some()))
        || builtin.is_some_and(|name| {
            perry_mir::BuiltinHome::prototype(name)
                .first()
                .is_some_and(|p| p.wraps_primitive())
        })
        || builtin.is_none() && new.args.iter().flatten().any(|arg| arg.spread.is_some())
    {
        // Keep every operand and spread position when Perry would drop them.
        *new.callee = new.callee.take().wrap_with_paren();
        *expr = constructor_call(new, "perry:new");
        return Ok(());
    }
    let args = new.args.as_deref().unwrap_or_default();
    if builtin == Some("RegExp") && args.iter().all(|arg| arg.spread.is_none()) {
        *expr = constructor_call(new, "perry:new RegExp");
        return Ok(());
    }
    let ast::Expr::Ident(name) = new.callee.unwrap_parens() else {
        return Ok(());
    };
    if name.ctxt != unresolved {
        return Ok(());
    }
    if name.sym == "TextDecoder" {
        return normalize_decoder_constructor(new, locations);
    }
    let Some(kind) = collection_kind(&name.sym) else {
        return Ok(());
    };
    let problem = if args.iter().any(|arg| arg.spread.is_some()) {
        Some(unsupported!(
            "spread arguments to new {} are not supported yet",
            name.sym
        ))
    } else {
        match (kind, new.type_args.as_ref().map(|args| args.params.len())) {
            (CollectionKind::Map, Some(n)) if n != 2 => Some(diag!(
                codes::TYPE_MISMATCH,
                "new {} takes key and value type arguments",
                name.sym
            )),
            (CollectionKind::Set, Some(n)) if n != 1 => Some(diag!(
                codes::TYPE_MISMATCH,
                "new {} takes one element type argument",
                name.sym
            )),
            _ => None,
        }
    };
    if let Some(problem) = problem {
        return Err(locations.annotate(problem, new.span));
    }
    // Only Map and Set need type arguments for the layout of their entries.
    // Weak collections store boxed keys and values behind a runtime handle.
    if name.sym != kind.name() {
        new.type_args = None;
    }
    let marker = format!("perry:new {}", name.sym);
    *expr = constructor_call(new, &marker);
    Ok(())
}

/// A source identifier cannot contain a colon or space. Perry retains named type
/// arguments on a Call, including its original arguments and diagnostic span.
fn mark(call: &mut ast::CallExpr, marker: &str) {
    if matches!(marker, "perry:RegExp" | "perry:new RegExp") {
        // The shorthand HIR constructor drops the span and conflates call and new.
        call.callee = ast::Callee::Expr(ast::Expr::undefined(call.span));
    }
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
