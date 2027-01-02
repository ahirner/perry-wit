//! Cut a structured loop just before its test. A continue skips the remaining
//! statements but still reaches the update. A break skips the update too.
use super::*;

struct Loop<'a> {
    prefix: Vec<&'a Stmt>,
    test: Option<&'a ir::Expr>,
    body: &'a [Stmt],
    update: Option<&'a ir::Expr>,
    suffix: &'a [Stmt],
}

fn split(body: &[Stmt]) -> Option<Loop<'_>> {
    for (index, stmt) in body.iter().enumerate() {
        let (head, declarations) = match stmt {
            Stmt::If {
                condition: ir::Expr::Bool(true),
                then_branch,
                else_branch: None,
            } => {
                // Perry wraps the lexical scope of a for initializer this way.
                let Some((head @ Stmt::For { .. }, declarations)) = then_branch.split_last() else {
                    continue;
                };
                (head, declarations)
            }
            _ => (stmt, &[][..]),
        };
        let (init, test, statements, update) = match head {
            Stmt::While { condition, body } => (None, Some(condition), body, None),
            Stmt::For {
                init,
                condition,
                body,
                update,
            } => (init.as_deref(), condition.as_ref(), body, update.as_ref()),
            _ => continue,
        };
        let prefix = body[..index]
            .iter()
            .chain(declarations)
            .chain(init)
            .collect();
        return Some(Loop {
            prefix,
            test,
            body: statements,
            update,
            suffix: &body[index + 1..],
        });
    }
    None
}

fn transfer(locals: &[usize]) -> Block {
    Block::Repeat(row(locals.iter().copied().map(Expr::Local).enumerate()))
}

fn branch(test: Expr, yes: Block, no: Block, rest: Block) -> Block {
    Block::If(Box::new(test), Box::new(yes), Box::new(no), Box::new(rest))
}

fn mark(flag: usize) -> Block {
    let set = Expr::Assign(flag, Box::new(Expr::Atom(Leaf::Bit(true))));
    Block::Evaluate(Box::new(set), Box::new(Block::End))
}

fn flag(id: usize, body: Block) -> Block {
    Block::Let(id, Box::new(Expr::Atom(Leaf::Bit(false))), Box::new(body))
}

#[derive(Clone, Copy)]
struct Jumps {
    stop: usize,
    skip: usize,
}

impl Capture<'_> {
    fn loop_body(&mut self, body: &[Stmt], jumps: Jumps, label: Option<&str>) -> Option<Block> {
        self.statements += body.len();
        (self.statements <= LONGEST).then_some(())?;
        body.iter().rev().try_fold(Block::End, |rest, stmt| {
            let more = |rest| {
                branch(
                    Expr::Local(jumps.stop),
                    Block::End,
                    branch(Expr::Local(jumps.skip), Block::End, rest, Block::End),
                    Block::End,
                )
            };
            Some(match stmt {
                Stmt::Let { lexical: false, .. } => return None,
                Stmt::Break if label.is_none() => mark(jumps.stop),
                Stmt::Continue if label.is_none() => mark(jumps.skip),
                Stmt::LabeledBreak(name) if Some(name.as_str()) == label => mark(jumps.skip),
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    let test = self.expr(condition)?;
                    let yes = self.loop_body(then_branch, jumps, label)?;
                    let no =
                        self.loop_body(else_branch.as_deref().unwrap_or_default(), jumps, label)?;
                    branch(test, yes, no, more(rest))
                }
                // The copy-back of a captured head runs even on a rewritten continue.
                Stmt::Labeled { label, body } => {
                    let Stmt::DoWhile {
                        body,
                        condition: ir::Expr::Bool(false),
                    } = &**body
                    else {
                        return None;
                    };
                    let skip = self.temporary();
                    let inner = self.loop_body(body, Jumps { skip, ..jumps }, Some(label))?;
                    flag(
                        skip,
                        branch(Expr::Atom(Leaf::Bit(true)), inner, Block::End, rest),
                    )
                }
                _ => self.statement(stmt, rest)?,
            })
        })
    }

    fn carried(&self, code: &Code<'_>, prefix: &[&Stmt]) -> Vec<usize> {
        let mut locals = Vec::new();
        let mut cells = Vec::new();
        for param in code.params {
            if self.module.interfaces.cell(param.id) {
                cells.push(param.id as usize);
            } else if self.module.locals.changes(param.id) {
                locals.push(param.id as usize);
            }
        }
        for stmt in prefix {
            match stmt {
                Stmt::Let { id, .. } if self.module.interfaces.cell(*id) => {
                    if !cells.contains(&(*id as usize)) {
                        cells.push(*id as usize);
                    }
                }
                Stmt::Let { id, .. } => locals.push(*id as usize),
                _ => {}
            }
        }
        // Slot promotion visits local allocations in reverse declaration order.
        locals.reverse();
        locals.extend(cells);
        locals
    }

    fn initialize(&mut self, prefix: Vec<&Stmt>, mut entry: Block) -> Option<Block> {
        let mut hoisted = HashSet::new();
        for stmt in &prefix {
            if let Stmt::PreallocateBoxes(ids) = stmt {
                hoisted.extend(ids.iter().copied());
            }
        }
        for stmt in prefix.into_iter().rev() {
            entry = match stmt {
                Stmt::PreallocateBoxes(_) => entry,
                Stmt::Let {
                    id,
                    lexical: false,
                    init: Some(e),
                    ..
                } if hoisted.contains(id) && self.module.interfaces.cell(*id) => {
                    let value = self.expr(e)?;
                    if matches!(e, ir::Expr::Undefined) {
                        hoisted.remove(id);
                        Block::Let(
                            *id as usize,
                            Box::new(self.cell(*id, Some(value))),
                            Box::new(entry),
                        )
                    } else {
                        Block::Evaluate(Box::new(self.assign(*id, value)), Box::new(entry))
                    }
                }
                _ => self.statement(stmt, entry)?,
            };
        }
        hoisted.is_empty().then_some(entry)
    }

    pub(super) fn structured(&mut self, code: &Code<'_>, end: Block) -> Option<Block> {
        let Some(loop_) = split(code.body) else {
            return self.block(code.body, end);
        };
        self.statements += loop_.prefix.len() + 1;
        (self.statements <= LONGEST).then_some(())?;
        let test = match loop_.test {
            Some(test) => self.expr(test)?,
            None => Expr::Atom(Leaf::Bit(true)),
        };
        let suffix = self.block(loop_.suffix, end)?;
        // A loop whose body leaves unconditionally has no backedge in MIR.
        if let Some((last, before)) = loop_.body.split_last()
            && matches!(last, Stmt::Return(..) | Stmt::Throw(..) | Stmt::Break)
            && before
                .iter()
                .all(|stmt| matches!(stmt, Stmt::Let { .. } | Stmt::Expr(_)))
        {
            let body = if matches!(last, Stmt::Break) {
                before
            } else {
                loop_.body
            };
            let entered = self.block(body, Block::End)?;
            return self.initialize(loop_.prefix, branch(test, entered, Block::End, suffix));
        }
        let locals = self.carried(code, &loop_.prefix);
        let entry = self.initialize(loop_.prefix, transfer(&locals))?;
        let jumps = Jumps {
            stop: self.temporary(),
            skip: self.temporary(),
        };
        let body = self.loop_body(loop_.body, jumps, None)?;
        let repeat = transfer(&locals);
        let update = match loop_.update {
            Some(expr) => Block::Evaluate(Box::new(self.expr(expr)?), Box::new(repeat)),
            None => repeat,
        };
        let after = branch(Expr::Local(jumps.stop), Block::End, update, Block::End);
        let iteration = branch(Expr::Atom(Leaf::Bit(true)), body, Block::End, after);
        let entered = flag(jumps.stop, flag(jumps.skip, iteration));
        let mut step = branch(test, entered, Block::End, suffix);
        for (i, id) in locals.into_iter().enumerate().rev() {
            step = Block::Let(id, Box::new(Expr::Carried(i)), Box::new(step));
        }
        Some(Block::Loop(Box::new(entry), Box::new(step)))
    }
}
