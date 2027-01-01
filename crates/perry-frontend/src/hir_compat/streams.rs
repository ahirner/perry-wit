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

    /// Assigns to an array pattern whose targets suspend. An object pattern on `patternElements`
    /// evaluates each target before it reads the next element, as an array pattern does.
    pub(super) fn assign_elements(
        &mut self,
        targets: Vec<Option<ast::Pat>>,
        source: Box<ast::Expr>,
    ) -> Result<ast::Expr> {
        let prefix = self.analysis.names.prefix("pattern");
        let ident =
            |name: &str| ast::Ident::new_no_ctxt(format!("{prefix}{name}").into(), DUMMY_SP);
        let (seed, elements) = (ident("source"), ident("elements"));
        let hole: Box<ast::Expr> = Box::new(elements.clone().make_member("hole".into()).into());
        let mut steps = Vec::new();
        for (index, element) in targets.into_iter().enumerate() {
            let (key, mut target) = match element {
                None => ("next", hole.clone().into()),
                Some(ast::Pat::Rest(rest)) => ("rest", *rest.arg),
                Some(target) => ("next", target),
            };
            let binding = match &mut target {
                ast::Pat::Assign(assign) => &mut *assign.left,
                target => target,
            };
            let value = ident(&index.to_string());
            let nested = binding.is_array().then(|| {
                let undefined = ast::Expr::undefined(DUMMY_SP);
                let declared = undefined.into_var_decl(ast::VarDeclKind::Let, value.clone().into());
                steps.push(declared.into());
                std::mem::replace(binding, value.clone().into())
            });
            let read = ast::KeyValuePatProp {
                key: ast::PropName::Ident(key.into()),
                value: Box::new(target),
            };
            let read = ast::ObjectPat {
                span: DUMMY_SP,
                props: vec![read.into()],
                optional: false,
                type_ann: None,
            };
            steps.push(
                elements
                    .clone()
                    .make_assign_to(
                        ast::AssignOp::Assign,
                        ast::AssignTargetPat::Object(read).into(),
                    )
                    .into_stmt(),
            );
            if let Some(ast::Pat::Array(pattern)) = nested {
                steps.push(
                    self.assign_elements(pattern.elems, Box::new(value.into()))?
                        .into_stmt(),
                );
            }
        }
        let head = ast::VarDecl {
            kind: ast::VarDeclKind::Const,
            decls: vec![ast::VarDeclarator {
                name: elements.into(),
                ..Take::dummy()
            }],
            ..Default::default()
        };
        let pass = ast::ForOfStmt {
            span: DUMMY_SP,
            is_await: false,
            left: ast::ForHead::VarDecl(Box::new(head)),
            right: Box::new(call("patternElements", vec![seed.clone().as_arg()])),
            body: Box::new(block(steps).into()),
        };
        let result = ast::ReturnStmt {
            span: DUMMY_SP,
            arg: Some(Box::new(seed.clone().into())),
        };
        let body = ast::FunctionBody {
            span: DUMMY_SP,
            stmts: vec![self.lower_for_of(pass, Vec::new())?, result.into()],
        };
        let builder = ast::ArrowExpr {
            params: vec![seed.into()],
            body: Box::new(ast::ArrowFunctionBody::FunctionBody(body)),
            ..Default::default()
        };
        Ok(builder.as_call(DUMMY_SP, vec![source.as_arg()]))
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

pub(super) fn when(test: impl ExprFactory, body: impl Into<ast::Stmt>) -> ast::Stmt {
    ast::IfStmt {
        span: DUMMY_SP,
        test: test.into(),
        cons: Box::new(body.into()),
        alt: None,
    }
    .into()
}

pub(super) fn block(stmts: Vec<ast::Stmt>) -> ast::BlockStmt {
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
