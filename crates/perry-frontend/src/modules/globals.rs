//! Globals that embedded TypeScript modules implement: the web globals that a free reference or
//! a `globalThis` access reaches, and the `Reflect` functions that a free `Reflect.<name>` reads.
use perry_parser::swc_ecma_ast as ast;
use std::collections::{BTreeMap, BTreeSet};
use swc_common::SyntaxContext;
use swc_ecma_visit::{Visit, VisitWith};

/// Web globals implemented in TypeScript. A free reference to one of [GLOBAL_NAMES] in any module
/// reads the export of that name.
pub(super) const WEB_GLOBALS: (&str, &str) = ("web:globals", include_str!("../web/globals.ts"));
const GLOBAL_NAMES: [&str; 2] = ["Event", "EventTarget"];

/// The namespaces whose free member reads resolve to TypeScript implementations.
pub(super) const REFLECT: (&str, &str) = ("perry:reflect", include_str!("../reflect.ts"));
pub(super) const MATH: (&str, &str) = ("perry:math", include_str!("../math.ts"));

/// The property a static member read names: `object.name` or `object["name"]`.
pub(crate) fn static_name(prop: &ast::MemberProp) -> Option<&str> {
    match prop {
        ast::MemberProp::Ident(name) => Some(name.sym.as_ref()),
        ast::MemberProp::Computed(computed) => match computed.expr.as_ref() {
            ast::Expr::Lit(ast::Lit::Str(text)) => text.value.as_str(),
            _ => None,
        },
        ast::MemberProp::PrivateName(_) => None,
    }
}

/// Free references to web globals, `globalThis` accesses that observe them, and the free
/// `Reflect` of a member read that [REFLECT] implements.
#[derive(Default)]
pub(super) struct GlobalRefs {
    pub(super) free: BTreeSet<ast::Id>,
    pub(super) on_global_this: BTreeSet<&'static str>,
    pub(super) namespaces: BTreeMap<&'static str, ast::Id>,
}

/// Keep direct Math calls and apply with a dense argument literal in the HIR.
pub(super) fn native_call(call: &ast::CallExpr, global: impl FnOnce(&ast::Ident) -> bool) -> bool {
    let ast::Callee::Expr(callee) = &call.callee else {
        return false;
    };
    let ast::Expr::Member(member) = callee.unwrap_parens() else {
        return false;
    };
    let ast::Expr::Ident(id) = member.obj.as_ref() else {
        return false;
    };
    if call.args.iter().any(|arg| arg.spread.is_some()) || !global(id) {
        return false;
    }
    match (
        id.sym.as_ref(),
        static_name(&member.prop),
        call.args.as_slice(),
    ) {
        ("Math", Some(_), _) => true,
        ("Reflect", Some("apply"), [_, _, list]) => {
            matches!(list.expr.unwrap_parens(), ast::Expr::Array(array)
                if array.elems.iter().all(|arg| arg.as_ref().is_some_and(|a| a.spread.is_none())))
        }
        _ => false,
    }
}

pub(super) fn free_globals(module: &ast::Module, free: SyntaxContext) -> GlobalRefs {
    struct Scanner {
        free_ctxt: SyntaxContext,
        refs: GlobalRefs,
    }
    impl Scanner {
        fn free(&self, expr: &ast::Expr, name: &str) -> Option<ast::Id> {
            match expr {
                ast::Expr::Ident(id) if id.ctxt == self.free_ctxt && id.sym.as_ref() == name => {
                    Some(id.to_id())
                }
                _ => None,
            }
        }
    }
    impl Visit for Scanner {
        fn visit_call_expr(&mut self, call: &ast::CallExpr) {
            if native_call(call, |id| id.ctxt == self.free_ctxt) {
                call.args.visit_with(self);
            } else {
                call.visit_children_with(self);
            }
        }
        fn visit_member_expr(&mut self, member: &ast::MemberExpr) {
            if let Some(name) = static_name(&member.prop) {
                if let Some(id) = self.free(&member.obj, "Math")
                    && !matches!(
                        name,
                        "E" | "LN10" | "LN2" | "LOG10E" | "LOG2E" | "PI" | "SQRT1_2" | "SQRT2"
                    )
                {
                    self.refs.namespaces.insert(MATH.0, id);
                } else if let Some(id) = self.free(&member.obj, "Reflect")
                    && name != "ownKeys"
                {
                    self.refs.namespaces.insert(REFLECT.0, id);
                }
            }
            if self.free(&member.obj, "globalThis").is_some() {
                match &member.prop {
                    ast::MemberProp::Ident(prop) => {
                        if let Some(&name) = GLOBAL_NAMES.iter().find(|&&n| n == prop.sym.as_ref())
                        {
                            self.refs.on_global_this.insert(name);
                        }
                    }
                    ast::MemberProp::Computed(c) => {
                        self.refs.on_global_this.extend(GLOBAL_NAMES);
                        c.visit_with(self);
                    }
                    ast::MemberProp::PrivateName(_) => {}
                }
                return;
            }
            member.visit_children_with(self);
        }
        fn visit_bin_expr(&mut self, bin: &ast::BinExpr) {
            if bin.op == ast::BinaryOp::In && self.free(&bin.right, "globalThis").is_some() {
                match bin.left.as_ref() {
                    ast::Expr::Lit(ast::Lit::Str(s)) => {
                        if let Some(&name) =
                            GLOBAL_NAMES.iter().find(|&&n| s.value.as_str() == Some(n))
                        {
                            self.refs.on_global_this.insert(name);
                        }
                    }
                    _ => self.refs.on_global_this.extend(GLOBAL_NAMES),
                }
            }
            bin.visit_children_with(self);
        }
        fn visit_ident(&mut self, id: &ast::Ident) {
            if id.ctxt == self.free_ctxt && GLOBAL_NAMES.contains(&id.sym.as_ref()) {
                self.refs.free.insert(id.to_id());
            }
        }
    }
    let mut scanner = Scanner {
        free_ctxt: free,
        refs: GlobalRefs::default(),
    };
    module.visit_with(&mut scanner);
    scanner.refs
}

pub(super) fn install_global_this_stmt(name: &str, binding: &ast::Ident) -> ast::ModuleItem {
    let span = swc_common::DUMMY_SP;
    let prop = |key: &str, value: ast::Expr| {
        ast::PropOrSpread::Prop(Box::new(ast::Prop::KeyValue(ast::KeyValueProp {
            key: ast::PropName::Ident(ast::IdentName::new(key.into(), span)),
            value: Box::new(value),
        })))
    };
    let bool_expr = |value: bool| ast::Expr::Lit(ast::Lit::Bool(ast::Bool { span, value }));
    let descriptor = ast::Expr::Object(ast::ObjectLit {
        span,
        props: vec![
            prop("value", ast::Expr::Ident(binding.clone())),
            prop("writable", bool_expr(true)),
            prop("enumerable", bool_expr(false)),
            prop("configurable", bool_expr(true)),
        ],
    });
    let callee = ast::Callee::Expr(Box::new(ast::Expr::Member(ast::MemberExpr {
        span,
        obj: Box::new(ast::Expr::Ident(ast::Ident::new_no_ctxt(
            "Object".into(),
            span,
        ))),
        prop: ast::MemberProp::Ident(ast::IdentName::new("defineProperty".into(), span)),
    })));
    let arg = |expr: ast::Expr| ast::ExprOrSpread {
        spread: None,
        expr: Box::new(expr),
    };
    let call = ast::CallExpr {
        span,
        callee,
        args: vec![
            arg(ast::Expr::Ident(ast::Ident::new_no_ctxt(
                "globalThis".into(),
                span,
            ))),
            arg(ast::Expr::Lit(ast::Lit::Str(ast::Str {
                span,
                value: name.into(),
                raw: None,
            }))),
            arg(descriptor),
        ],
        ..Default::default()
    };
    ast::ModuleItem::Stmt(ast::Stmt::Expr(ast::ExprStmt {
        span,
        expr: Box::new(ast::Expr::Call(call)),
    }))
}
