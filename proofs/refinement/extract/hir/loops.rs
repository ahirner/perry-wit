//! Translate loops, labeled statements and the jumps out of them.
use super::*;

/// The labels to which the jumps in a statement lead.
pub(super) struct Jumps<'a> {
    names: Vec<&'a str>,
    leave: usize,
    /// Only a loop goes on.
    next: Option<usize>,
}

enum Test<'a> {
    Before(&'a ir::Expr),
    After(&'a ir::Expr),
    Never,
}

fn labeled(label: usize, body: Block, rest: Block) -> Block {
    Block::Labeled(label, Box::new(body), Box::new(rest))
}

impl<'a> Capture<'a> {
    pub(super) fn labeled(
        &mut self,
        mut names: Vec<&'a str>,
        stmt: &'a Stmt,
        rest: Block,
    ) -> Option<Block> {
        match stmt {
            Stmt::Labeled { label, body } => {
                names.push(label);
                self.labeled(names, body, rest)
            }
            Stmt::While { condition, body } => {
                self.repeat(names, Test::Before(condition), body, None, rest)
            }
            Stmt::DoWhile { body, condition } => {
                self.repeat(names, Test::After(condition), body, None, rest)
            }
            Stmt::For {
                init,
                condition,
                update,
                body,
            } => {
                let test = condition.as_ref().map_or(Test::Never, Test::Before);
                let repeat = self.repeat(names, test, body, update.as_ref(), rest)?;
                match init.as_deref() {
                    None => Some(repeat),
                    Some(Stmt::Expr(init)) => Some(Block::Evaluate(
                        Box::new(self.expr(init)?),
                        Box::new(repeat),
                    )),
                    Some(_) => None,
                }
            }
            stmt => {
                let jumps = Jumps {
                    names,
                    leave: self.temporary(),
                    next: None,
                };
                let leave = jumps.leave;
                let body = self.within(jumps, std::slice::from_ref(stmt))?;
                Some(labeled(leave, body, rest))
            }
        }
    }

    fn repeat(
        &mut self,
        names: Vec<&'a str>,
        test: Test<'a>,
        body: &'a [Stmt],
        update: Option<&'a ir::Expr>,
        rest: Block,
    ) -> Option<Block> {
        let (name, leave, next) = (self.temporary(), self.temporary(), self.temporary());
        let jumps = Jumps {
            names,
            leave,
            next: Some(next),
        };
        let body = self.within(jumps, body)?;
        let update = match update {
            Some(update) => Block::Evaluate(Box::new(self.expr(update)?), Box::new(Block::End)),
            None => Block::End,
        };
        let mut pass = |condition, held| {
            let condition = Box::new(self.expr(condition)?);
            let failed = Box::new(Block::Break(leave));
            Some(Block::If(
                condition,
                Box::new(held),
                failed,
                Box::new(Block::End),
            ))
        };
        let round = match test {
            Test::Before(condition) => pass(condition, labeled(next, body, update))?,
            Test::After(condition) => labeled(next, body, pass(condition, update)?),
            Test::Never => labeled(next, body, update),
        };
        Some(labeled(leave, Block::Repeat(name, Box::new(round)), rest))
    }

    fn within(&mut self, jumps: Jumps<'a>, body: &'a [Stmt]) -> Option<Block> {
        self.jumps.push(jumps);
        let body = self.block(body, Block::End);
        self.jumps.pop();
        body
    }

    pub(super) fn jump(&self, stmt: &Stmt) -> Option<Block> {
        let mut around = self.jumps.iter().rev();
        let label = match stmt {
            Stmt::Break => around.find(|jumps| jumps.next.is_some())?.leave,
            Stmt::Continue => around.find_map(|jumps| jumps.next)?,
            Stmt::LabeledBreak(name) => around.find(|jumps| jumps.names.contains(&&**name))?.leave,
            Stmt::LabeledContinue(name) => {
                around.find(|jumps| jumps.names.contains(&&**name))?.next?
            }
            _ => return None,
        };
        Some(Block::Break(label))
    }
}
