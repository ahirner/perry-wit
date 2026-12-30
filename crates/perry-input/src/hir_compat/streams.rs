//! Preserve iterator acquisition, stepping and abrupt completion across HIR lowering.
use super::call;
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::bail_unsupported;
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
        iteration: ast::ForOfStmt,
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
                call("openSyncIterator", vec![source.as_arg()])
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
                        "closeSyncIterator",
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
            let step = ident("step");
            let method = ident("next");
            let next = if asynchronous {
                awaited(call("nextAsyncIterator", vec![state.clone().as_arg()])).into()
            } else {
                call(
                    "nextSyncIterator",
                    vec![state.clone().as_arg(), method.clone().as_arg()],
                )
            };
            loop_body.push(
                next.into_var_decl(ast::VarDeclKind::Const, step.clone().into())
                    .into(),
            );
            let done: ast::Expr = step.clone().make_member("done".into()).into();
            let value: ast::Expr = step.make_member("value".into()).into();
            loop_body.extend([
                when(done, ast::BreakStmt::default()),
                value
                    .into_var_decl(ast::VarDeclKind::Const, item.clone().into())
                    .into(),
                set_active(true),
                bind(iteration.left, item)?,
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
            let mut setup: Vec<ast::Stmt> = vec![
                open.into_var_decl(ast::VarDeclKind::Const, state.clone().into())
                    .into(),
            ];
            if !asynchronous {
                setup.push(
                    state
                        .clone()
                        .make_member("next".into())
                        .into_var_decl(ast::VarDeclKind::Const, method.into())
                        .into(),
                );
            }
            setup.extend([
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
            ]);
            setup
        } else {
            // Perry resolves the lexical scope and destructuring pattern. MIR supplies
            // the current element and owns the loop bounds, cursor, and control flow.
            let element =
                ast::Ident::new_no_ctxt(format!("{prefix}element").into(), iteration.span);
            self.analysis.record_inferred(iteration.span);
            self.analysis
                .record_iteration(iteration.span, super::Binding::Element);
            let source = iteration_source(source);
            let init = source.into_var_decl(ast::VarDeclKind::Const, element.clone().into());
            return Ok(label_loop(
                ast::ForStmt {
                    span: iteration.span,
                    init: Some(ast::VarDeclOrExpr::VarDecl(Box::new(init))),
                    test: None,
                    update: None,
                    body: Box::new(block(vec![bind(iteration.left, element)?, body]).into()),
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

/// Keep the same iterator record for a known generator, an array and an
/// unresolved call. The solver picks the cursor once the source has a layout.
pub(super) fn iteration_source(source: Box<ast::Expr>) -> Box<ast::Expr> {
    ast::TsAsExpr {
        span: DUMMY_SP,
        expr: source,
        type_ann: Box::new(
            ast::TsKeywordType {
                span: DUMMY_SP,
                kind: ast::TsKeywordTypeKind::TsUnknownKeyword,
            }
            .into(),
        ),
    }
    .into()
}

fn bind(head: ast::ForHead, value: ast::Ident) -> Result<ast::Stmt> {
    let initialize = |value: ast::Ident, declarations: &mut [ast::VarDeclarator]| -> Result<()> {
        let [binding] = declarations else {
            bail_unsupported!("iteration requires one binding")
        };
        binding.init = Some(Box::new(value.into()));
        Ok(())
    };
    Ok(match head {
        ast::ForHead::VarDecl(mut decl) => {
            initialize(value, &mut decl.decls)?;
            ast::Decl::Var(decl).into()
        }
        ast::ForHead::UsingDecl(mut decl) => {
            initialize(value, &mut decl.decls)?;
            ast::Decl::Using(decl).into()
        }
        ast::ForHead::Pat(pattern) => {
            let Ok(target) = ast::AssignTarget::try_from(pattern) else {
                bail_unsupported!("invalid iteration assignment target")
            };
            value
                .make_assign_to(ast::AssignOp::Assign, target)
                .into_stmt()
        }
    })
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
