use super::Expr;
use crate::intrinsics::LiteralOp;
use perry_hir::ir::{Module, ObjectPart, Stmt};

// A literal that can suspend is emitted as a call on an empty object. Once
// generators have been lowered, its ordered data copies can use ObjectSpread.
pub(super) fn normalize(module: &mut Module) {
    perry_hir::walker::module_for_each_code_root_mut(module, &mut |root| {
        statements(root.stmts);
    });
}

fn statements(body: &mut [Stmt]) {
    for stmt in body {
        match stmt {
            Stmt::Expr(e) | Stmt::Throw(e) => expression(e),
            Stmt::Let { init, .. } | Stmt::Return(init, _) => init.iter_mut().for_each(expression),
            Stmt::While { condition, body } | Stmt::DoWhile { condition, body } => {
                expression(condition);
                statements(body);
            }
            Stmt::For {
                init,
                condition,
                update,
                body,
            } => {
                if let Some(init) = init {
                    statements(std::slice::from_mut(init));
                }
                condition.iter_mut().chain(update).for_each(expression);
                statements(body);
            }
            Stmt::Labeled { body, .. } => statements(std::slice::from_mut(body)),
            Stmt::If {
                condition,
                then_branch,
                else_branch,
            } => {
                expression(condition);
                statements(then_branch);
                if let Some(body) = else_branch {
                    statements(body);
                }
            }
            Stmt::Try {
                body,
                catch,
                finally,
                ..
            } => {
                statements(body);
                if let Some(catch) = catch {
                    statements(&mut catch.body);
                }
                if let Some(body) = finally {
                    statements(body);
                }
            }
            Stmt::Switch {
                discriminant,
                cases,
                ..
            } => {
                expression(discriminant);
                for case in cases {
                    case.test.iter_mut().for_each(expression);
                    statements(&mut case.body);
                }
            }
            Stmt::Break
            | Stmt::Continue
            | Stmt::LabeledBreak(_)
            | Stmt::LabeledContinue(_)
            | Stmt::PreallocateBoxes(_)
            | Stmt::PreallocateTdzBoxes(_)
            | Stmt::ReleaseBoxes(_) => {}
        }
    }
}

fn expression(expr: &mut Expr) {
    fold_builder(expr);
    if let Expr::Closure { body, .. } = expr {
        statements(body);
    }
    perry_hir::walker::walk_expr_children_mut(expr, &mut expression);
    let (Expr::Call { callee, args, .. } | Expr::RegionCall { callee, args }) = expr else {
        return;
    };
    let Expr::ExternFuncRef { name, .. } = &**callee else {
        return;
    };
    let mut fields = vec![];
    let (object, key) = match (LiteralOp::of(name), args.as_mut_slice()) {
        (Some(LiteralOp::Accessor), [object, key, get, set]) => {
            for (name, slot) in [("get", get), ("set", set)] {
                if !matches!(slot, Expr::Undefined) {
                    fields.push((name.to_owned(), std::mem::replace(slot, Expr::Undefined)));
                }
            }
            (object, key)
        }
        (Some(LiteralOp::Data), [object, key, value]) => {
            fields.push((
                "value".to_owned(),
                std::mem::replace(value, Expr::Undefined),
            ));
            fields.push(("writable".to_owned(), Expr::Bool(true)));
            (object, key)
        }
        _ => return,
    };
    fields.push(("enumerable".to_owned(), Expr::Bool(true)));
    fields.push(("configurable".to_owned(), Expr::Bool(true)));
    *expr = Expr::ObjectDefineProperty(
        Box::new(std::mem::replace(object, Expr::Undefined)),
        Box::new(std::mem::replace(key, Expr::Undefined)),
        Box::new(Expr::Object(fields)),
    );
}

fn fold_builder(expr: &mut Expr) {
    let Expr::Call {
        callee,
        args,
        byte_offset,
        ..
    } = expr
    else {
        return;
    };
    let Expr::Closure {
        params,
        body,
        byte_offset: at,
        ..
    } = &mut **callee
    else {
        return;
    };
    let ([param], [Expr::Object(seed)], [writes @ .., Stmt::Return(Some(Expr::LocalGet(id)), _)]) =
        (params.as_slice(), args.as_slice(), body.as_mut_slice())
    else {
        return;
    };
    if at != byte_offset || !seed.is_empty() || param.id != *id || writes.is_empty() {
        return;
    }
    let mut parts = Vec::new();
    let mut rest = writes;
    loop {
        let (temp, stmt, tail) = match rest {
            [
                Stmt::Let {
                    id,
                    init: Some(value),
                    ..
                },
                stmt,
                tail @ ..,
            ] => (Some((*id, value)), stmt, tail),
            [stmt, tail @ ..] => (None, stmt, tail),
            [] => break,
        };
        let Stmt::Expr(Expr::Call { callee, args, .. }) = stmt else {
            return;
        };
        let Expr::ExternFuncRef { name, .. } = &**callee else {
            return;
        };
        let [Expr::LocalGet(dest), args @ ..] = args.as_mut_slice() else {
            return;
        };
        if dest != id {
            return;
        }
        match (LiteralOp::of(name), temp) {
            (Some(LiteralOp::Spread), None) => {
                let [src] = args else { return };
                parts.push((None, src));
            }
            (Some(LiteralOp::Data), Some((temp, value))) => {
                let [Expr::String(key), Expr::LocalGet(src)] = args else {
                    return;
                };
                if *src != temp || matches!(value, Expr::Closure { .. }) {
                    return;
                }
                parts.push((Some(key), value));
            }
            _ => return,
        }
        rest = tail;
    }
    if parts.iter().any(|(key, _)| key.is_none()) {
        let parts = parts
            .into_iter()
            .map(|(key, value)| {
                let value = std::mem::replace(value, Expr::Undefined);
                match key {
                    Some(name) => ObjectPart::Define(std::mem::take(name), value),
                    None => ObjectPart::Spread(value),
                }
            })
            .collect();
        *expr = Expr::ObjectSpread { parts };
    }
}
