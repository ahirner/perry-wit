//! Normalize array and string method calls into uniform AST call shapes before HIR lowering.
use perry_parser::swc_ecma_ast as ast;
use std::collections::HashSet;
use swc_common::util::take::Take;
use swc_ecma_utils::ExprFactory;

/// Keep the original name through Perry's eager JSON.parse<T> alias expansion.
/// A one-member union leaves imported names and array elements for the solver.
pub(super) fn preserve_parse_type(expr: &mut ast::Expr, unresolved: swc_common::SyntaxContext) {
    let (value, hint) = match expr {
        ast::Expr::TsAs(a) => (a.expr.unwrap_parens_mut(), Some(&a.type_ann)),
        ast::Expr::TsTypeAssertion(a) => (a.expr.unwrap_parens_mut(), Some(&a.type_ann)),
        ast::Expr::Call(c) if c.type_args.is_some() => (expr, None),
        _ => return,
    };
    if let ast::Expr::Call(call) = value
        && let ast::Callee::Expr(callee) = &call.callee
        && let ast::Expr::Member(m) = &**callee
        && matches!(&*m.obj, ast::Expr::Ident(id) if id.ctxt == unresolved && id.sym == "JSON")
        && crate::names::static_name(&m.prop) == Some("parse")
    {
        let types = match (&mut call.type_args, hint) {
            (Some(args), None) if args.params.len() == 1 => std::mem::take(&mut args.params),
            (None, Some(ty)) => vec![ty.clone()],
            _ => return,
        };
        let span = call.span;
        call.type_args = Some(Box::new(ast::TsTypeParamInstantiation {
            span,
            params: vec![Box::new(ast::TsUnionType { span, types }.into())],
        }));
    }
}

pub(super) fn preserve_arguments(
    call: &mut ast::CallExpr,
    unresolved: swc_common::SyntaxContext,
    classes: &HashSet<ast::Id>,
    locations: &super::Locations,
) {
    let ast::Callee::Expr(callee) = &mut call.callee else {
        return;
    };
    use crate::builtin::{Home, drops_arguments};
    // A static that `builtins.ts` implements stays a call of a member of the constructor, which
    // perry-hir reads as the global binding only within parentheses.
    if let ast::Expr::Member(member) = &mut **callee
        && let ast::Expr::Ident(class) = member.obj.as_ref()
        && class.ctxt == unresolved
        && let Some(method) = crate::names::static_name(&member.prop)
    {
        // A dense argument list reaches the native ReflectApply unchanged.
        if class.sym == "Reflect" {
            if locations.in_runtime(class.span.lo.0) {
                return;
            }
            if method == "apply"
                && let [_, _, list] = call.args.as_slice()
                && call.args.iter().all(|arg| arg.spread.is_none())
                && let ast::Expr::Array(array) = list.expr.unwrap_parens()
                && array
                    .elems
                    .iter()
                    .all(|arg| arg.as_ref().is_some_and(|a| a.spread.is_none()))
            {
                return;
            }
        }
        if crate::builtin::static_function(&class.sym, method).is_some()
            || class.sym == "Number"
                && drops_arguments(Home::NumberConstructor, method, call.args.len())
        {
            if let ast::MemberProp::Computed(property) = &member.prop {
                member.prop =
                    ast::MemberProp::Ident(ast::IdentName::new(method.into(), property.span));
            }
            *member.obj = member.obj.take().wrap_with_paren();
            **callee = callee.take().wrap_with_paren();
            return;
        }
        // Native statics such as Response.json keep their HIR even when a prototype has the same method.
        if perry_mir::ValueKind::builtin(&class.sym).is_some()
            || !crate::builtin::Home::statics(&class.sym).is_empty()
        {
            return;
        }
    }
    let preserve = match &**callee {
        ast::Expr::Ident(id) => {
            id.sym == "queueMicrotask"
                || id.ctxt == unresolved
                    && (drops_arguments(Home::Global, &id.sym, call.args.len())
                        || !locations.in_runtime(id.span.lo.0)
                            && (!call.args.is_empty() || locations.is_javascript(id.span.lo.0))
                            && crate::builtin::host_function(&id.sym).is_some())
        }
        ast::Expr::Member(member) if let ast::MemberProp::Ident(method) = &member.prop => {
            method.sym == "nextTick"
                && matches!(&*member.obj, ast::Expr::Ident(_))
                && !call.args.is_empty()
                || call.type_args.is_some()
                    && matches!(member.obj.as_ref(), ast::Expr::Ident(id) if classes.contains(&id.to_id()))
                // A method that `builtins.ts` implements stays a call of the member.
                || crate::builtin::prototype_method(method.sym.as_ref())
        }
        _ => false,
    };
    if preserve {
        **callee = callee.take().wrap_with_paren();
    }
}

/// Perry folds named calls inside an optional chain into array operations that discard
/// trailing arguments. A literal key keeps the call inside the same short-circuit guard.
pub(super) fn preserve_optional_arguments(call: &mut ast::OptCall) {
    let member = match call.callee.as_mut() {
        ast::Expr::OptChain(chain) => chain.base.as_mut_member(),
        expr => expr.as_mut_member(),
    };
    if let Some(member) = member
        && let ast::MemberProp::Ident(name) = &mut member.prop
        && crate::builtin::prototype_method(&name.sym)
    {
        member.prop = ast::MemberProp::Computed(ast::ComputedPropName {
            span: name.span,
            expr: ast::Str {
                span: name.span,
                value: std::mem::take(&mut name.sym).into(),
                raw: None,
            }
            .into(),
        });
    }
}
