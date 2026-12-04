//! Normalize array and string method calls into uniform AST call shapes before HIR lowering.
use perry_parser::swc_ecma_ast as ast;
use std::collections::HashSet;
use swc_common::util::take::Take;
use swc_ecma_utils::ExprFactory;

pub(crate) enum Preservation {
    Upstream,
    Always,
    Arguments,
    Options,
}

impl Preservation {
    pub(crate) fn needed(&self, count: usize) -> bool {
        match self {
            Self::Upstream => false,
            Self::Always => true,
            Self::Arguments => count > 0,
            Self::Options => count > 1,
        }
    }
}

pub(super) fn preserve_arguments(
    call: &mut ast::CallExpr,
    classes: &HashSet<ast::Id>,
    unresolved: swc_common::SyntaxContext,
) {
    let ast::Callee::Expr(callee) = &mut call.callee else {
        return;
    };
    if let ast::Expr::Member(member) = &**callee
        && matches!(member.obj.as_ref(), ast::Expr::Ident(id) if id.sym == "Reflect" && id.ctxt == unresolved)
        && (member.prop.is_ident_with("set")
            || matches!(&member.prop, ast::MemberProp::Computed(k) if matches!(k.expr.as_ref(), ast::Expr::Lit(ast::Lit::Str(s)) if s.value == "set")))
        && call.args.iter().all(|arg| arg.spread.is_none())
    {
        // Perry represents omission as Undefined and drops arguments beyond the fourth.
        if call.args.len() > 3 {
            let span = call.span;
            let mut rest = call.args.split_off(3);
            let receiver: ast::Expr = if rest.len() == 1 {
                ast::SeqExpr {
                    span,
                    exprs: vec![Box::new(0.0.into()), rest.pop().unwrap().expr],
                }
                .into()
            } else {
                ast::ArrayLit {
                    span,
                    elems: rest.into_iter().map(Some).collect(),
                }
                .computed_member(ast::Expr::from(0.0))
                .into()
            };
            call.args.push(receiver.as_arg());
        }
        return;
    }
    // Perry's microtask intrinsics discard the call site. An ordinary call retains it.
    let preserve = match &**callee {
        ast::Expr::Ident(id) => id.sym == "queueMicrotask",
        ast::Expr::Member(member) if let ast::MemberProp::Ident(method) = &member.prop => {
            method.sym == "nextTick"
                && matches!(&*member.obj, ast::Expr::Ident(_))
                && !call.args.is_empty()
                || call.type_args.is_some()
                    && matches!(member.obj.as_ref(), ast::Expr::Ident(id) if classes.contains(&id.to_id()))
                || crate::methods::Method::preserve_arguments(method.sym.as_ref(), call.args.len())
        }
        _ => false,
    };
    if preserve {
        **callee = callee.take().wrap_with_paren();
    }
}
