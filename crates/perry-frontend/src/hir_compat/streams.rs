//! Preserve iterator acquisition, stepping and abrupt completion across HIR lowering.
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{bail_unsupported, ensure_unsupported};
use swc_common::{DUMMY_SP, util::take::Take};
use swc_ecma_utils::ExprFactory;

pub(crate) fn is_writable_to_web(expr: &perry_hir::ir::Expr) -> bool {
    matches!(expr, perry_hir::ir::Expr::NativeMethodCall {
        module, class_name: Some(class), object: None, method, ..
    } if matches!(module.as_str(), "stream" | "node:stream") && class == "Writable" && method == "toWeb")
}

impl super::Prepare<'_> {
    pub(super) fn lower_for_of(
        &mut self,
        mut iteration: ast::ForOfStmt,
        labels: Vec<(swc_common::Span, ast::Ident)>,
    ) -> Result<ast::Stmt> {
        let label_loop = |body: ast::Stmt| {
            labels.into_iter().rev().fold(body, |body, (span, label)| {
                ast::LabeledStmt {
                    span,
                    label,
                    body: Box::new(body),
                }
                .into()
            })
        };
        let ast::ForHead::VarDecl(declaration) = &mut iteration.left else {
            bail_unsupported!("iteration requires a const or let binding");
        };
        const ONE_BINDING: &str = "iteration requires one const or let binding";
        let kind = declaration.kind;
        ensure_unsupported!(kind != ast::VarDeclKind::Var, "{ONE_BINDING}");
        let [declarator] = declaration.decls.as_mut_slice() else {
            bail_unsupported!("{ONE_BINDING}");
        };
        if !iteration.is_await
            && self.generator.is_none()
            && self.analysis.array_source(&iteration.right)
        {
            return Ok(label_loop(iteration.into()));
        }
        let binding = declarator.name.take();
        let prefix = self.analysis.names.prefix("loop");
        let ident = |suffix| ast::Ident::new_no_ctxt(format!("{prefix}{suffix}").into(), DUMMY_SP);
        let source = iteration.right;
        let body = *iteration.body;
        let asynchronous = iteration.is_await;
        let statements = if asynchronous || self.generator.is_some() {
            let state = ident("iterator");
            let active = ident("active");
            let item = ident("value");
            let error = ident("error");
            let threw = ident("threw");
            let open = if asynchronous {
                // A generator stores its iterator in a dynamic frame between steps.
                // Keep native reader leasing for loops with a typed iterator local.
                let acquire = if self.generator.is_some() {
                    "protocolIterator"
                } else {
                    "openAsyncIterator"
                };
                call(acquire, vec![source.as_arg()])
            } else {
                call("openIterator", vec![source.as_arg(), false.as_arg()])
            };
            let close = if asynchronous {
                ast::TryStmt {
                    span: DUMMY_SP,
                    block: block(vec![when(
                        active.clone(),
                        awaited(call(
                            "closeAsyncIterator",
                            vec![state.clone().as_arg(), threw.clone().as_arg()],
                        ))
                        .into_stmt(),
                    )]),
                    handler: None,
                    finalizer: Some(block(vec![
                        call("releaseAsyncIterator", vec![state.clone().as_arg()]).into_stmt(),
                    ])),
                }
                .into()
            } else {
                when(
                    active.clone(),
                    call(
                        "closeIterator",
                        vec![state.clone().as_arg(), threw.clone().as_arg()],
                    )
                    .into_stmt(),
                )
            };
            let set_active = |flag: bool| {
                flag.make_assign_to(ast::AssignOp::Assign, active.clone().into())
                    .into_stmt()
            };
            let mut loop_body = vec![set_active(false)];
            let (done, value): (ast::Expr, ast::Expr) = if asynchronous {
                let step = ident("step");
                let next = awaited(call("nextAsyncIterator", vec![state.clone().as_arg()]));
                loop_body.push(
                    next.into_var_decl(ast::VarDeclKind::Const, step.clone().into())
                        .into(),
                );
                (
                    step.clone().make_member("done".into()).into(),
                    step.make_member("value".into()).into(),
                )
            } else {
                let step = call("stepIterator", vec![state.clone().as_arg(), 0.0.as_arg()]);
                (
                    step.make_eq(f64::INFINITY),
                    call("iteratorValue", vec![state.clone().as_arg()]),
                )
            };
            loop_body.extend([
                when(done, ast::BreakStmt::default()),
                value
                    .into_var_decl(ast::VarDeclKind::Const, item.clone().into())
                    .into(),
                set_active(true),
                item.into_var_decl(kind, binding).into(),
                body,
            ]);
            let read = ast::WhileStmt {
                span: iteration.span,
                test: true.into(),
                body: Box::new(block(loop_body).into()),
            };
            let on_error = ast::CatchClause {
                span: DUMMY_SP,
                param: Some(error.clone().into()),
                body: block(vec![
                    true.make_assign_to(ast::AssignOp::Assign, threw.clone().into())
                        .into_stmt(),
                    ast::ThrowStmt {
                        span: DUMMY_SP,
                        arg: Box::new(error.into()),
                    }
                    .into(),
                ]),
            };
            vec![
                open.into_var_decl(ast::VarDeclKind::Const, state.clone().into())
                    .into(),
                false
                    .into_var_decl(ast::VarDeclKind::Let, threw.into())
                    .into(),
                false
                    .into_var_decl(ast::VarDeclKind::Let, active.into())
                    .into(),
                ast::TryStmt {
                    span: iteration.span,
                    block: block(vec![label_loop(read.into())]),
                    handler: Some(on_error),
                    finalizer: Some(block(vec![close])),
                }
                .into(),
            ]
        } else {
            // Perry resolves the lexical scope and destructuring pattern. MIR supplies
            // the current element and owns the loop bounds, cursor, and control flow.
            let element =
                ast::Ident::new_no_ctxt(format!("{prefix}element").into(), iteration.span);
            self.analysis.record_iteration(iteration.span);
            let init = source.into_var_decl(ast::VarDeclKind::Const, element.clone().into());
            // The synthetic initializer carries the whole iterable. Perry must
            // select the destructuring protocol for its element instead.
            let item: ast::Expr = if matches!(binding, ast::Pat::Array(_)) {
                ast::TsAsExpr {
                    span: DUMMY_SP,
                    expr: Box::new(element.into()),
                    type_ann: Box::new(ast::TsType::TsKeywordType(ast::TsKeywordType {
                        span: DUMMY_SP,
                        kind: ast::TsKeywordTypeKind::TsUnknownKeyword,
                    })),
                }
                .into()
            } else {
                element.into()
            };
            let item = item.into_var_decl(kind, binding);
            return Ok(label_loop(
                ast::ForStmt {
                    span: iteration.span,
                    init: Some(ast::VarDeclOrExpr::VarDecl(Box::new(init))),
                    test: None,
                    update: None,
                    body: Box::new(block(vec![item.into(), body]).into()),
                }
                .into(),
            ));
        };
        Ok(ast::BlockStmt {
            span: iteration.span,
            stmts: statements,
            ..Default::default()
        }
        .into())
    }
}

fn call(name: &str, args: Vec<ast::ExprOrSpread>) -> ast::Expr {
    ast::Ident::new_no_ctxt(crate::source::module_binding_name(0, name).into(), DUMMY_SP)
        .as_call(DUMMY_SP, args)
}

pub(super) fn suspension(expr: &mut ast::Expr) {
    *expr = match expr {
        ast::Expr::Await(a) => suspend(a.span, "await", Some(a.arg.take())),
        ast::Expr::Yield(y) => suspend(
            y.span,
            if y.delegate { "delegate" } else { "yield" },
            y.arg.take(),
        ),
        _ => return,
    };
}

pub(super) fn suspend(
    span: swc_common::Span,
    kind: &str,
    value: Option<Box<ast::Expr>>,
) -> ast::Expr {
    let kind = ast::Lit::Str(ast::Str {
        span,
        value: kind.into(),
        raw: None,
    });
    let value = value.unwrap_or_else(|| ast::Expr::undefined(span));
    let action = call("generatorSuspension", vec![kind.as_arg(), value.as_arg()]);
    ast::YieldExpr {
        span,
        arg: Some(Box::new(action)),
        delegate: false,
    }
    .into()
}

fn when(test: impl ExprFactory, body: impl Into<ast::Stmt>) -> ast::Stmt {
    ast::IfStmt {
        span: DUMMY_SP,
        test: test.into(),
        cons: Box::new(body.into()),
        alt: None,
    }
    .into()
}

fn block(stmts: Vec<ast::Stmt>) -> ast::BlockStmt {
    ast::BlockStmt {
        stmts,
        ..Default::default()
    }
}

fn awaited(call: ast::Expr) -> ast::AwaitExpr {
    ast::AwaitExpr {
        span: DUMMY_SP,
        arg: call.into(),
    }
}
