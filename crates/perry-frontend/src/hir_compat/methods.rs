//! Normalize array and string method calls into uniform AST call shapes before HIR lowering.
use perry_parser::swc_ecma_ast as ast;
use std::collections::HashSet;
use swc_common::util::take::Take;
use swc_ecma_utils::ExprFactory;

pub(crate) enum Preservation {
    Upstream,
    Always,
    Options,
}

impl Preservation {
    pub(crate) fn needed(&self, count: usize) -> bool {
        match self {
            Self::Upstream => false,
            Self::Always => true,
            Self::Options => count > 1,
        }
    }
}

pub(super) fn preserve_arguments(call: &mut ast::CallExpr, classes: &HashSet<ast::Id>) {
    let ast::Callee::Expr(callee) = &mut call.callee else {
        return;
    };
    // Perry's microtask intrinsics discard the call site. An ordinary call retains it.
    // A static that `builtins.ts` implements stays a call of a member of the constructor, which
    // perry-hir reads as the global binding only within parentheses.
    if let ast::Expr::Member(member) = &mut **callee
        && let (ast::Expr::Ident(class), ast::MemberProp::Ident(method)) =
            (member.obj.as_ref(), &member.prop)
    {
        use crate::engine::boundary::{BuiltinKey, Home, script_member, static_function};
        if static_function(&class.sym, &method.sym).is_some() {
            *member.obj = member.obj.take().wrap_with_paren();
            **callee = callee.take().wrap_with_paren();
            return;
        }
        if script_member(Home::statics(&class.sym), BuiltinKey::Name(&method.sym)).is_some() {
            return;
        }
    }
    let preserve = match &**callee {
        ast::Expr::Ident(id) => id.sym == "queueMicrotask",
        ast::Expr::Member(member) if let ast::MemberProp::Ident(method) = &member.prop => {
            method.sym == "nextTick"
                && matches!(&*member.obj, ast::Expr::Ident(_))
                && !call.args.is_empty()
                || call.type_args.is_some()
                    && matches!(member.obj.as_ref(), ast::Expr::Ident(id) if classes.contains(&id.to_id()))
                || crate::methods::Method::preserve_arguments(method.sym.as_ref(), call.args.len())
                // A method that `builtins.ts` implements stays a call of the member.
                || crate::engine::boundary::prototype_method(method.sym.as_ref())
        }
        _ => false,
    };
    if preserve {
        **callee = callee.take().wrap_with_paren();
    }
}
