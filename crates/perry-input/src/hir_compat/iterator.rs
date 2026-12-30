use perry_hir::{
    ir::{CompareOp, Expr},
    types::LocalId,
};
use rustc_hash::FxHashMap;

/// A guarded record carries scalar locals for a dense literal, or a live iterator.
#[derive(Default)]
pub struct IteratorRecords(FxHashMap<LocalId, bool>);

pub enum IteratorAction<'e> {
    RequireObject(&'e Expr),
    Select(&'e Expr),
    Open(&'e Expr),
    Finish(&'e Expr, &'e Expr, Option<&'e Expr>),
    Start(&'e Expr),
    Pull {
        source: &'e Expr,
        cursor: LocalId,
        write: Option<&'e Expr>,
    },
    Append(&'e Expr, &'e Expr),
    Close,
}

fn native(e: &Expr) -> Option<(&str, &[Expr])> {
    match e {
        Expr::NativeMethodCall {
            module,
            class_name: None,
            object: None,
            method,
            args,
            ..
        } if module == "__perry_runtime" => Some((method, args)),
        _ => None,
    }
}

impl IteratorRecords {
    pub fn declare(&mut self, id: LocalId, init: &Expr) -> Option<bool> {
        let ("arrayRecordNeedsIterator", args) = native(init)? else {
            return None;
        };
        let active = match args {
            [] => false,
            [Expr::LocalSet(src, val)] | [Expr::LocalSet(src, val), Expr::Bool(_)] if matches!(&**val,Expr::LocalGet(x) if x==src) => {
                true
            }
            _ => return None,
        };
        self.0.insert(id, active);
        Some(active)
    }

    fn guard(&self, condition: &Expr) -> Option<bool> {
        if let Expr::Compare {
            op: CompareOp::Eq,
            left,
            right,
            ..
        } = condition
            && matches!(&**right, Expr::Bool(true))
            && let Expr::LocalGet(id) = &**left
        {
            return self.0.get(id).copied();
        }
        None
    }

    pub fn action<'e>(&self, e: &'e Expr) -> Option<IteratorAction<'e>> {
        use IteratorAction::*;
        if let Expr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } = e
        {
            return Some(Select(if self.guard(condition)? {
                then_expr
            } else {
                else_expr
            }));
        }
        Some(match native(e)? {
            ("requireObjectCoercible", [x, Expr::Number(_), Expr::String(_)]) => RequireObject(x),
            ("arrayRecordIndex", [x]) => Select(x),
            (
                "arrayRecordPayload",
                [
                    x @ Expr::LocalGet(src),
                    Expr::LocalSet(_, choice),
                    Expr::LocalSet(release, v),
                ],
            ) if src == release
                && matches!(&**v, Expr::Undefined)
                && let Expr::Conditional {
                    condition,
                    then_expr,
                    else_expr,
                    ..
                } = &**choice
                && self.guard(condition).is_some()
                && matches!(&**else_expr,Expr::LocalGet(id) if id==src)
                && let Expr::GetIterator(value) = &**then_expr
                && matches!(&**value,Expr::LocalGet(id) if id==src) =>
            {
                if self.guard(condition)? {
                    Open(x)
                } else {
                    Select(x)
                }
            }
            ("iteratorNextMethod", [x]) => Start(x),
            (
                "iteratorStep",
                [
                    source,
                    Expr::LocalGet(cursor),
                    write @ Expr::LocalSet(_, marker),
                    tail @ ..,
                ],
            ) if matches!(native(marker), Some(("iteratorStepOutput", []))) => {
                let read = match tail {
                    [] => true,
                    [Expr::Bool(b)] => *b,
                    _ => return None,
                };
                Pull {
                    source,
                    cursor: *cursor,
                    write: read.then_some(write),
                }
            }
            ("iteratorRestAppend", [list, value]) => Append(list, value),
            ("iteratorCloseIfNotDone", [cursor, done]) => Finish(cursor, done, None),
            ("iteratorCloseOnThrow", [cursor, done, reason]) => Finish(cursor, done, Some(reason)),
            ("arrayRecordClose", [_, _, _, _, _]) => Close,
            _ => return None,
        })
    }
}
