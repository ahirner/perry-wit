use super::{scalar::Code, value::Block};
use crate::engine::solve::{
    issue::{Domain, Progress, resume, traverse},
    root::Traversal,
};
use crate::engine::{relation::Register, solve::body::Branch, types::NameId};
use perry_hir::ir::UpdateOp;
use perry_mir::{PlironResultExt, RegisterTypes};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    basic_block::BasicBlock,
    builtin::{op_interfaces::OneRegionInterface, ops::FuncOp},
    context::{Context, Ptr},
    op::Op,
    region::Region,
    r#type::Typed,
    value::Value,
};

impl super::super::issue::Continuation for (&mut Flow, &mut Context) {
    type Value = Value;
    type Exit = Result<()>;

    fn storage(&self, v: Self::Value) -> pliron::r#type::TypeHandle {
        v.get_type(self.1)
    }

    fn stop(self, v: Self::Value) -> Self::Exit {
        self.0.unreachable(self.1, v)
    }
}

enum Scope {
    Protected {
        start: Block,
        handler: Block,
        binding: Register,
    },
    Conditional {
        alternate: Option<Block>,
        exit: Option<Block>,
    },
    Loop {
        repeat: Block,
        cursor: Option<(Value, UpdateOp)>,
        step: Option<Block>,
        exit: Option<Block>,
    },
    Label(NameId, Option<Block>),
    Switch(Vec<Option<Block>>, Option<Block>),
    Unreachable,
}

pub(super) struct Flow {
    region: Ptr<Region>,
    current: Option<Block>,
    stack: Vec<Scope>,
}

fn jump(ctx: &mut Context, block: Block, target: Block) {
    perry_mir::BrOp::new(ctx, target, vec![])
        .get_operation()
        .insert_at_back(block, ctx);
}

fn split(ctx: &mut Context, block: Block, test: Value, yes: Block, no: Block) {
    perry_mir::CondBrOp::new(ctx, test, yes, vec![], no, vec![])
        .get_operation()
        .insert_at_back(block, ctx);
}

fn fresh(ctx: &mut Context, region: Ptr<Region>) -> Block {
    let b = BasicBlock::new(ctx, None, vec![]);
    b.insert_at_back(region, ctx);
    b
}

fn protect(ctx: &mut Context, start: Block, handler: Block) {
    use pliron::{
        irbuild::{
            inserter::OpInsertionPoint,
            listener::DummyListener,
            rewriter::{IRRewriter, Rewriter},
        },
        linked_list::LinkedList,
        operation::Operation,
    };
    let mut pending = Vec::new();
    for block in std::iter::successors(Some(start), |b| b.deref(ctx).get_next()) {
        for op in block.iter(ctx) {
            if perry_mir::may_throw(ctx, op)
                && !Operation::is_op::<perry_mir::ForwardOp>(op, ctx)
                && !op
                    .deref(ctx)
                    .get_next()
                    .is_some_and(|next| Operation::is_op::<perry_mir::CaughtOp>(next, ctx))
            {
                pending.push((block, op));
            }
        }
    }
    let mut writer = IRRewriter::<DummyListener>::default();
    for (block, op) in pending.into_iter().rev() {
        let next = writer.split_block(ctx, block, OpInsertionPoint::AfterOperation(op), None);
        perry_mir::branch_on_throw(ctx, block, handler, next);
    }
}

fn invalid() -> Diagnostic {
    Diagnostic::internal("unbalanced control transfer")
}

impl Flow {
    pub(super) fn new(ctx: &Context, function: &FuncOp) -> Self {
        Self {
            region: function.get_region(ctx),
            current: Some(function.get_entry_block(ctx)),
            stack: Vec::new(),
        }
    }

    pub(super) fn settle(
        &mut self,
        ctx: &mut Context,
        types: &RegisterTypes,
        v: Value,
        forward: bool,
    ) -> Result<Value> {
        use super::value::put;
        use perry_mir::{self as mir, Intrinsic, PlironResultExt};
        use pliron::r#type::Typed;
        let code = self.code(types).ok_or_else(invalid)?;
        let wait = |ctx: &mut Context, block: Block, p: Value| -> Result<Value> {
            if forward {
                let op = mir::ForwardOp::new(ctx, p).to_diag(ctx)?;
                Ok(put(block, op, ctx))
            } else {
                let op = mir::AwaitOp::new(ctx, p).to_diag(ctx)?;
                Ok(put(block, op, ctx))
            }
        };
        let plain = |ctx: &mut Context, block: Block| -> Result<Value> {
            if forward {
                return Ok(v);
            }
            let promise = put(block, mir::PromiseResolvedOp::new(ctx, v), ctx);
            wait(ctx, block, promise)
        };
        let ty = v.get_type(ctx);
        if ty != types.dynamic {
            return if mir::typed::<mir::PromiseType>(ctx, ty).is_some() {
                wait(ctx, code.block, v)
            } else {
                plain(ctx, code.block)
            };
        }
        let view = code.service(ctx, Intrinsic::JsonPromiseOrigin, vec![v]);
        let absent = code.nullish(ctx, view);
        let immediate = fresh(ctx, self.region);
        let pending = fresh(ctx, self.region);
        let exit = BasicBlock::new(ctx, None, vec![types.dynamic]);
        exit.insert_at_back(self.region, ctx);
        split(ctx, code.block, absent, immediate, pending);
        let value = plain(ctx, immediate)?;
        mir::BrOp::new(ctx, exit, vec![value])
            .get_operation()
            .insert_at_back(immediate, ctx);
        let promise = put(pending, mir::UnwrapOp::new(ctx, view).to_diag(ctx)?, ctx);
        wait(ctx, pending, promise)?;
        let value = Code {
            block: pending,
            types,
        }
        .service(ctx, Intrinsic::JsonPromiseValue, vec![v]);
        mir::BrOp::new(ctx, exit, vec![value])
            .get_operation()
            .insert_at_back(pending, ctx);
        self.current = Some(exit);
        Ok(exit.deref(ctx).get_argument(0))
    }

    fn join(&mut self, ctx: &mut Context, destination: Option<Block>) {
        if let Some(target) = destination {
            if let Some(b) = self.current.replace(target) {
                jump(ctx, b, target);
            }
        }
    }

    fn leave(
        &mut self,
        ctx: &mut Context,
        b: Block,
        name: Option<NameId>,
        advance: bool,
    ) -> Result<()> {
        let i = match name {
            None => self.stack.iter().rposition(|s| {
                matches!(s, Scope::Loop { .. }) || (!advance && matches!(s, Scope::Switch(..)))
            }),
            Some(l) => {
                let at = self
                    .stack
                    .iter()
                    .rposition(|s| matches!(s,Scope::Label(n,_) if *n==l))
                    .ok_or_else(invalid)?;
                if advance {
                    (at + 1..self.stack.len()).find(|&j| !matches!(self.stack[j], Scope::Label(..)))
                } else {
                    Some(at)
                }
            }
        }
        .ok_or_else(invalid)?;
        let slot = match &mut self.stack[i] {
            Scope::Loop { step, .. } if advance => step,
            Scope::Loop { exit, .. } | Scope::Label(_, exit) | Scope::Switch(_, exit)
                if !advance =>
            {
                exit
            }
            _ => return Err(invalid()),
        };
        let target = *slot.get_or_insert_with(|| fresh(ctx, self.region));
        jump(ctx, b, target);
        self.current = None;
        Ok(())
    }

    pub(super) fn position(&self) -> Option<Value> {
        match self.stack.last()? {
            Scope::Loop {
                cursor: Some((position, _)),
                ..
            } => Some(*position),
            _ => None,
        }
    }

    pub(super) fn each(
        &mut self,
        ctx: &mut Context,
        types: &RegisterTypes,
        walk: &Traversal<'_>,
        acquire: impl FnOnce(Block, &mut Context) -> Result<(Value, Option<Value>)>,
    ) -> Result<Option<Value>> {
        self.stack.push(Scope::Unreachable);
        let Some(block) = self.current else {
            return Ok(None);
        };
        let (source, start) = acquire(block, ctx)?;
        let progress = traverse((self, ctx), source, types.never, |(flow, ctx), v| {
            let item = flow.iteration(ctx, types, walk, block, v, start)?;
            Ok(((flow, ctx), item))
        })?;
        Self::progress(progress)
    }

    fn iteration(
        &mut self,
        ctx: &mut Context,
        types: &RegisterTypes,
        walk: &Traversal<'_>,
        block: Block,
        source: Value,
        start: Option<Value>,
    ) -> Result<Value> {
        let repeat = BasicBlock::new(ctx, None, vec![types.number]);
        repeat.insert_at_back(self.region, ctx);
        use super::value::put;
        use perry_mir::{ArrayLenOp, ArrayNewOp, Intrinsic as I};
        let init = Code { block, types };
        let head = Code {
            block: repeat,
            types,
        };
        let first = init.literal(ctx, walk.first as f64);
        let initial = start.map_or(first, |v| init.number(ctx, v));
        let at = repeat.deref(ctx).get_argument(0);
        let (items, key, position, limit) = if walk.source.indexed() {
            let bound = if walk.extent.array_like() { init } else { head };
            let n = put(bound.block, ArrayLenOp::new(ctx, source), ctx);
            (source, at, at, bound.cast(ctx, n, types.number))
        } else {
            let input = init.json(ctx, source);
            let fixed = init.flag(ctx, walk.extent.array_like());
            let bound = init.service(ctx, I::JsonIterationBound, vec![input, fixed]);
            let empty = init.service(ctx, I::JsonUndefined, vec![]);
            let slot = put(block, ArrayNewOp::new(ctx, types.dynamic, vec![empty]), ctx);
            let pos = head.service(ctx, I::JsonIteratorNext, vec![input, at, slot, bound]);
            (
                slot,
                init.literal(ctx, 0.0),
                pos,
                init.literal(ctx, f64::INFINITY),
            )
        };
        perry_mir::BrOp::new(ctx, repeat, vec![initial])
            .get_operation()
            .insert_at_back(block, ctx);
        let test = head.compare(ctx, walk.guard, Domain::Number, position, limit);
        let body = fresh(ctx, self.region);
        let exit = fresh(ctx, self.region);
        split(ctx, repeat, test, body, exit);
        *self.stack.last_mut().ok_or_else(invalid)? = Scope::Loop {
            repeat,
            step: None,
            exit: Some(exit),
            cursor: Some((position, walk.step)),
        };
        self.current = Some(body);
        Ok(put(
            body,
            perry_mir::ArrayGetOp::new(ctx, items, key).to_diag(ctx)?,
            ctx,
        ))
    }

    pub(super) fn transfer(
        &mut self,
        ctx: &mut Context,
        branch: Branch,
        types: &perry_mir::RegisterTypes,
        read: impl FnOnce(Block, &mut Context, Register) -> Result<Value>,
    ) -> Result<()> {
        use Branch::*;
        match branch {
            End => match self.stack.pop().ok_or_else(invalid)? {
                Scope::Conditional { alternate, exit } => self.join(ctx, alternate.or(exit)),
                Scope::Loop {
                    repeat,
                    exit,
                    cursor,
                    ..
                } => {
                    if let Some(b) = self.current.take() {
                        if let Some((position, step)) = cursor {
                            let next = Code { block: b, types }.advance(ctx, step, position);
                            perry_mir::BrOp::new(ctx, repeat, vec![next])
                                .get_operation()
                                .insert_at_back(b, ctx);
                        } else {
                            jump(ctx, b, repeat);
                        }
                    }
                    self.current = exit;
                }
                Scope::Protected { .. } => return Err(invalid()),
                Scope::Label(_, exit) | Scope::Switch(_, exit) => self.join(ctx, exit),
                Scope::Unreachable => {}
            },
            Case(i) => match self.stack.last_mut().ok_or_else(invalid)? {
                Scope::Switch(arms, _) => {
                    let start = arms.get_mut(i as usize).ok_or_else(invalid)?.take();
                    self.join(ctx, start);
                }
                Scope::Unreachable => {}
                _ => return Err(invalid()),
            },
            Catch => match self.stack.last_mut().ok_or_else(invalid)? {
                Scope::Protected { start, handler, .. } => {
                    let exit = self.current.replace(*handler).map(|from| {
                        let after = fresh(ctx, self.region);
                        jump(ctx, from, after);
                        after
                    });
                    protect(ctx, *start, *handler);
                    if handler.num_preds(ctx) == 0 {
                        BasicBlock::erase(*handler, ctx);
                        self.current = None;
                    }
                    *self.stack.last_mut().ok_or_else(invalid)? = Scope::Conditional {
                        alternate: None,
                        exit,
                    };
                }
                Scope::Unreachable => {}
                _ => return Err(invalid()),
            },
            Else => match self.stack.last_mut().ok_or_else(invalid)? {
                Scope::Conditional { alternate, exit } => {
                    if let Some(b) = self.current {
                        let next = fresh(ctx, self.region);
                        jump(ctx, b, next);
                        *exit = Some(next);
                    }
                    self.current = Some(alternate.take().ok_or_else(invalid)?);
                }
                Scope::Unreachable => {}
                _ => return Err(invalid()),
            },
            Advance(_) => {
                let target = match self.stack.last_mut().ok_or_else(invalid)? {
                    Scope::Loop { step, .. } => step.take(),
                    Scope::Unreachable => None,
                    _ => return Err(invalid()),
                };
                self.join(ctx, target);
            }
            _ => {
                let Some(b) = self.current else {
                    if matches!(
                        branch,
                        Protect(_) | Loop(_) | If(_) | Nullish(_) | Label(_) | Switch(_)
                    ) {
                        self.stack.push(Scope::Unreachable);
                    }
                    return Ok(());
                };
                match branch {
                    Protect(binding) => {
                        let status = perry_mir::SignatureType::Status.canonical(ctx);
                        let handler = BasicBlock::new(ctx, None, vec![status]);
                        handler.insert_at_back(self.region, ctx);
                        let start = fresh(ctx, self.region);
                        jump(ctx, b, start);
                        self.current = Some(start);
                        self.stack.push(Scope::Protected {
                            start,
                            handler,
                            binding,
                        });
                    }
                    Loop(_) => {
                        let repeat = fresh(ctx, self.region);
                        jump(ctx, b, repeat);
                        self.current = Some(repeat);
                        self.stack.push(Scope::Loop {
                            repeat,
                            cursor: None,
                            step: None,
                            exit: None,
                        });
                    }
                    Label(n) => self.stack.push(Scope::Label(n, None)),
                    Switch(n) => self.stack.push(Scope::Switch(vec![None; n as usize], None)),
                    Select(i, test) => {
                        let Some(Scope::Switch(arms, _)) = self.stack.last_mut() else {
                            return Err(invalid());
                        };
                        let target = *arms
                            .get_mut(i as usize)
                            .ok_or_else(invalid)?
                            .get_or_insert_with(|| fresh(ctx, self.region));
                        if let Some(r) = test {
                            let v = read(b, ctx, r)?;
                            let condition = Code { block: b, types }.truth(ctx, v);
                            let next = fresh(ctx, self.region);
                            split(ctx, b, condition, target, next);
                            self.current = Some(next);
                        } else {
                            jump(ctx, b, target);
                            self.current = None;
                        }
                    }
                    Break(n) | Continue(n) => {
                        self.leave(ctx, b, n, matches!(branch, Continue(_)))?
                    }
                    If(r) | Nullish(r) | Test(r) => {
                        let v = read(b, ctx, r)?;
                        let code = Code { block: b, types };
                        let condition = if matches!(branch, Nullish(_)) {
                            code.nullish(ctx, v)
                        } else {
                            code.truth(ctx, v)
                        };
                        let yes = fresh(ctx, self.region);
                        let no = if matches!(branch, Test(_)) {
                            let Some(Scope::Loop { exit, .. }) = self.stack.last_mut() else {
                                return Err(invalid());
                            };
                            *exit.get_or_insert_with(|| fresh(ctx, self.region))
                        } else {
                            let no = fresh(ctx, self.region);
                            self.stack.push(Scope::Conditional {
                                alternate: Some(no),
                                exit: None,
                            });
                            no
                        };
                        split(ctx, b, condition, yes, no);
                        self.current = Some(yes);
                    }
                    End | Else | Catch | Advance(_) | Case(_) => unreachable!(),
                }
            }
        }
        Ok(())
    }
    pub(super) fn code<'a>(&self, types: &'a perry_mir::RegisterTypes) -> Option<Code<'a>> {
        Some(Code {
            block: self.current?,
            types,
        })
    }
    pub(super) fn resume(
        &mut self,
        ctx: &mut Context,
        types: &RegisterTypes,
        value: Value,
    ) -> Result<Option<Value>> {
        Self::progress(resume((self, ctx), value, types.never))
    }

    fn progress(out: Progress<(&mut Flow, &mut Context)>) -> Result<Option<Value>> {
        match out {
            Progress::Continue(_, v) => Ok(Some(v)),
            Progress::End(done) => done.map(|_| None),
        }
    }

    fn unreachable(&mut self, ctx: &mut Context, value: Value) -> Result<()> {
        let block = self.current.take().ok_or_else(invalid)?;
        perry_mir::UnreachableOp::new(ctx, value)
            .get_operation()
            .insert_at_back(block, ctx);
        Ok(())
    }
    pub(super) fn handler(&self) -> Option<(Register, Block)> {
        self.stack.iter().rev().find_map(|scope| match scope {
            Scope::Protected {
                handler, binding, ..
            } => Some((*binding, *handler)),
            _ => None,
        })
    }

    pub(super) fn check_handler(&self, destination: Option<Register>) -> Result<()> {
        if self.handler().map(|(r, _)| r) == destination {
            Ok(())
        } else {
            Err(Diagnostic::internal(
                "exception destination differs from the active handler",
            ))
        }
    }

    pub(super) fn raise(&mut self, ctx: &mut Context, value: Value) -> Result<()> {
        let block = self.current.take().ok_or_else(invalid)?;
        let status = super::value::put(block, perry_mir::RaiseOp::new(ctx, value), ctx);
        let exit = match self.handler().map(|(_, target)| target) {
            Some(target) => perry_mir::BrOp::new(ctx, target, vec![status]).get_operation(),
            None => perry_mir::RethrowOp::new(ctx, status).get_operation(),
        };
        exit.insert_at_back(block, ctx);
        Ok(())
    }
    pub(super) fn reply(&mut self, ctx: &mut Context, value: Option<Value>) -> Result<()> {
        super::value::finish(self.current.take().ok_or_else(invalid)?, ctx, value);
        Ok(())
    }
    pub(super) fn close(self) -> Result<()> {
        if self.current.is_some() || !self.stack.is_empty() {
            return Err(invalid());
        }
        Ok(())
    }
}
