//! Structured source control flow expressed as ordinary typed MIR blocks.
use super::*;

mod traversal;
pub(super) use traversal::{ArrayOutput, Holes, Input, Span};

#[derive(Clone, Copy)]
pub(super) enum LoopCondition<'s> {
    Before(Option<&'s Expr>),
    After(&'s Expr),
    Indices(Value, LoopBound),
}

#[derive(Clone, Copy)]
pub(super) enum LoopBound {
    Dynamic(DynamicInput),
    Fixed(Value),
    TypedArray(Value, Intrinsic),
    Array(Value),
    Cursor(LiveCursor),
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn close_iterator(
        &mut self,
        iterator: RuntimeIterator,
        ctx: &mut Context,
        abrupt: bool,
    ) -> Result<()> {
        let abrupt = self.mir.boolean(ctx, abrupt);
        self.call_instance(ctx, iterator.targets.close, &[iterator.state, abrupt])?;
        Ok(())
    }

    /// The position after `position` in a dynamic iterable, `Infinity` once it is done.
    pub(super) fn dynamic_step(
        &mut self,
        ctx: &mut Context,
        input: DynamicInput,
        position: Value,
    ) -> Result<Value> {
        match input {
            DynamicInput::Runtime(iterator) => {
                let next = self
                    .call_instance(ctx, iterator.targets.step, &[iterator.state, position])?
                    .ok_or_else(|| internal!("stepIterator returned no position"))?;
                self.fit(ctx, next, position.get_type(ctx))
            }
            DynamicInput::Cursor { cursor, output } => self.find_item(
                ctx,
                Input::Cursor(cursor, Some(JsonType::get(ctx).into())),
                |b, ctx| Ok(b.mir.number(ctx, f64::INFINITY)),
                |b, ctx, _, _| Ok(b.mir.boolean(ctx, true)),
                |b, ctx, item, index| {
                    let item = b.box_json(ctx, item)?;
                    b.mir.store(ctx, output, item);
                    Ok(index)
                },
            ),
            DynamicInput::Native {
                source,
                output,
                bound,
            } => {
                let operands = vec![source, position, output, bound];
                Ok(self.intrinsic(ctx, Intrinsic::JsonIteratorNext, operands))
            }
        }
    }

    pub(super) fn dynamic_value(
        &mut self,
        ctx: &mut Context,
        input: DynamicInput,
    ) -> Result<Value> {
        match input {
            DynamicInput::Runtime(iterator) => self
                .call_instance(ctx, iterator.targets.value, &[iterator.state])?
                .ok_or_else(|| internal!("iteratorValue returned no value")),
            DynamicInput::Cursor { output, .. } => self.mir.load(ctx, output),
            DynamicInput::Native { output, .. } => {
                let zero = self.mir.number(ctx, 0.0);
                self.element_at(ctx, output, zero)
            }
        }
    }

    pub(super) fn reachable(&self, ctx: &Context, block: Ptr<BasicBlock>) -> bool {
        let entry = self.mir.entry_block();
        let mut seen = HashSet::new();
        let mut pending = vec![block];
        while let Some(block) = pending.pop() {
            if block == entry {
                return true;
            }
            if seen.insert(block) {
                pending.extend(block.preds(ctx));
            }
        }
        false
    }

    pub(super) fn switch(
        &mut self,
        ctx: &mut Context,
        discriminant: &'s Expr,
        cases: &'s [perry_hir::ir::SwitchCase],
        label: Option<&'s str>,
    ) -> Result<()> {
        let value = self.expression(ctx, discriminant)?;
        let done = self.mir.new_block(ctx, "switch_done");
        let blocks: Vec<_> = cases
            .iter()
            .map(|_| self.mir.new_block(ctx, "switch_case"))
            .collect();
        let default = cases
            .iter()
            .zip(&blocks)
            .find(|(case, _)| case.test.is_none())
            .map_or(done, |(_, &block)| block);
        for (case, &block) in cases.iter().zip(&blocks) {
            if let Some(test) = &case.test {
                match self
                    .definitions
                    .plan
                    .instances
                    .selected(self.frame.owner, test)
                {
                    Some(0) => continue,
                    Some(_) => {
                        self.mir.jump(ctx, block);
                        break;
                    }
                    None => {}
                }
                let test = self.expression(ctx, test)?;
                let matches = self.comparison_values(ctx, &CompareOp::Eq, value, test)?;
                let next = self.mir.new_block(ctx, "switch_test");
                self.mir.branch(ctx, matches, block, next);
                self.mir.switch_to(next);
            }
        }
        self.mir.jump(ctx, default);
        self.frame.controls.push(Control::Switch {
            label,
            break_to: done,
        });
        for (index, (case, &block)) in cases.iter().zip(&blocks).enumerate() {
            self.mir.switch_to(block);
            if self.reachable(ctx, block) {
                self.statements(ctx, &case.body)?;
            }
            self.mir
                .jump(ctx, blocks.get(index + 1).copied().unwrap_or(done));
        }
        self.frame.controls.pop();
        self.mir.switch_to(done);
        Ok(())
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    /// Leave with exception `status`: to the innermost handler, or out of the function. Ends
    /// the current block.
    pub(super) fn propagate(&mut self, ctx: &mut Context, status: Value) {
        match self.mir.handler {
            Some(handler) => {
                self.mir.emit(BrOp::new(ctx, handler, vec![status]), ctx);
            }
            None => {
                self.mir.emit(RethrowOp::new(ctx, status), ctx);
            }
        }
    }

    /// Run the bodies of the `finally` blocks that a jump out of them leaves, innermost first,
    /// with only the handlers outside each `try` active.
    pub(super) fn run_finallies(&mut self, ctx: &mut Context, depth: usize) -> Result<()> {
        let cleanup = self
            .frame
            .controls
            .iter()
            .enumerate()
            .skip(depth)
            .rev()
            .find_map(|(i, control)| match *control {
                Control::Finally { body, handler } => Some((i, Ok(body), handler)),
                Control::IteratorClose { iterator, handler } => Some((i, Err(iterator), handler)),
                _ => None,
            });
        let Some((index, action, handler)) = cleanup else {
            return Ok(());
        };
        let inner = self.frame.controls.split_off(index);
        let result = self.with_handler(ctx, handler, None, |b, ctx| {
            match action {
                Ok(body) => b.statements(ctx, body)?,
                Err(iterator) => b.close_iterator(iterator, ctx, false)?,
            }
            if !b.mir.terminated(ctx) {
                b.run_finallies(ctx, depth)?;
            }
            Ok(())
        });
        self.frame.controls.extend(inner);
        result
    }

    /// `try { body } catch (param) { handler } finally { cleanup }`.
    pub(super) fn try_(
        &mut self,
        ctx: &mut Context,
        body: &'s [Stmt],
        catch: Option<&'s perry_hir::ir::CatchClause>,
        finally: Option<&'s [Stmt]>,
    ) -> Result<()> {
        let join = self.mir.new_block(ctx, "join");
        // The exceptional path of `finally`: run it, then throw the exception again.
        let rethrow_block = finally.map(|_| self.catch_handler(ctx));
        let catch_block = catch.map(|_| self.catch_handler(ctx));
        let first = catch_block
            .or(rethrow_block)
            .ok_or_else(|| Diagnostic::internal("try without catch or finally"))?;

        self.with_handler(ctx, Some(first), finally, |b, ctx| b.statements(ctx, body))?;
        if !self.mir.terminated(ctx) {
            self.statements(ctx, finally.unwrap_or_default())?;
            self.mir.jump(ctx, join);
        }

        if let (Some(clause), Some(block)) = (catch, catch_block) {
            let exception = self.catch_exception(ctx, block);
            if let Some((id, _)) = &clause.param {
                let binding = match self.local_storage(*id) {
                    Some(crate::engine::Storage::Value(ty)) => self.shapes.resolved_binding(ty)?,
                    _ => BindingType::plain(exception.get_type(ctx)),
                };
                self.bind_value(ctx, *id, binding, exception)?;
            }
            let handler = rethrow_block.or(self.mir.handler);
            self.with_handler(ctx, handler, finally, |b, ctx| {
                b.statements(ctx, &clause.body)
            })?;
            if !self.mir.terminated(ctx) {
                self.statements(ctx, finally.unwrap_or_default())?;
                self.mir.jump(ctx, join);
            }
        }

        if let Some(block) = rethrow_block {
            let exception = self.catch_exception(ctx, block);
            self.statements(ctx, finally.unwrap_or_default())?;
            if !self.mir.terminated(ctx) {
                let again = self.mir.emit_value(RaiseOp::new(ctx, exception), ctx);
                self.propagate(ctx, again);
            }
        }
        self.mir.switch_to(join);
        Ok(())
    }

    pub(super) fn catch_handler(&self, ctx: &mut Context) -> Handler {
        let ty = IntegerType::get(ctx, 32, Signedness::Signless).into();
        self.mir.result_block(ctx, ty)
    }

    pub(super) fn catch_exception(&mut self, ctx: &mut Context, handler: Handler) -> Value {
        self.mir.switch_to(handler);
        let caught = handler.deref(ctx).get_argument(0);
        self.pass_exit(ctx, caught);
        self.mir.emit_value(CatchOp::new(ctx, caught), ctx)
    }

    /// `process.exit` unwinds through handlers without running them.
    fn pass_exit(&mut self, ctx: &mut Context, status: Value) {
        let exit = self.mir.i32(ctx, EXIT_STATUS);
        let exiting = self.mir.compare(ctx, CompareKind::Eq, status, exit);
        let leave = self.mir.new_block(ctx, "exit");
        let stay = self.mir.new_block(ctx, "handle");
        self.mir.branch(ctx, exiting, leave, stay);
        self.mir.switch_to(leave);
        if self.mir.handler.is_none() {
            let rethrow = RethrowOp::new(ctx, status);
            perry_mir::set_exit_only(ctx, &rethrow);
            self.mir.emit(rethrow, ctx);
        } else {
            self.propagate(ctx, status);
        }
        self.mir.switch_to(stay);
    }

    /// `for (init; condition; update) body`, `while`, and `do … while`.
    pub(super) fn loop_(
        &mut self,
        ctx: &mut Context,
        init: Option<&'s Stmt>,
        condition: LoopCondition<'s>,
        update: Option<&'s Expr>,
        body: &'s [Stmt],
        label: Option<&'s str>,
    ) -> Result<()> {
        let source = match self.definitions.plan.instances.locals.for_of(init) {
            Some(iteration) => Some((iteration.binding, self.iteration_input(ctx, iteration)?)),
            None => {
                if let Some(init) = init {
                    self.statements(ctx, std::slice::from_ref(init))?;
                }
                None
            }
        };
        let emit_body = |b: &mut Self, ctx: &mut Context, next, done| {
            b.frame.controls.push(Control::Loop {
                label,
                continue_to: next,
                break_to: done,
            });
            let lowered = b.statements(ctx, body);
            b.frame.controls.pop();
            lowered
        };
        match source {
            Some((id, input)) => self.iterate(ctx, input, |b, ctx, item, _, next, done| {
                let local = b.initialized_local(ctx, item);
                b.bindings.insert(id, local)?;
                emit_body(b, ctx, next, done)
            }),
            None => self.repeat(ctx, "source", condition, update, emit_body),
        }
    }

    fn iteration_input(
        &mut self,
        ctx: &mut Context,
        iteration: crate::engine::iteration::Iteration<'s>,
    ) -> Result<Input> {
        let source = iteration.source;
        if matches!(source, Expr::UrlSearchParamsNew(_)) {
            bail_unsupported!(
                "synchronous for...of requires a dense typed array or string; URLSearchParams iteration is unsupported"
            );
        }
        let value = self.defined_operand(ctx, source)?;
        if matches!(source, Expr::Array(..)) && matches!(kind(ctx, value)?, Kind::Array) {
            return Ok(Input::Array(value, Holes::Present));
        }
        let id = iteration.binding;
        let item = match self.local_storage(id) {
            Some(crate::engine::Storage::ErasedFunction { .. }) => None,
            storage => Some(self.declared_local(ctx, storage)?.carrier),
        };
        self.with_runtime_site(source, |b| b.iterable_input(ctx, value, item))
    }

    pub(super) fn dynamic_input(
        &mut self,
        ctx: &mut Context,
        value: Value,
    ) -> Result<DynamicInput> {
        let array_like = self.mir.boolean(ctx, false);
        let plans = &self.definitions.plan.instances;
        if let Some(owner) = plans.runtime_owner(self.frame.owner, self.runtime_arm)
            && let Some(targets) = plans.generated_calls.iteration(owner, self.runtime_site)
        {
            let state = self
                .call_instance(ctx, targets.open, &[value, array_like])?
                .ok_or_else(|| internal!("openIterator returned no state"))?;
            return Ok(DynamicInput::Runtime(RuntimeIterator { targets, state }));
        }
        let bound = self.intrinsic(ctx, Intrinsic::JsonIterationBound, vec![value, array_like]);
        let empty = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let output = self
            .mir
            .emit_value(ArrayNewOp::new(ctx, empty.get_type(ctx), vec![empty]), ctx);
        Ok(DynamicInput::Native {
            source: value,
            output,
            bound,
        })
    }

    pub(super) fn iterable_input(
        &mut self,
        ctx: &mut Context,
        value: Value,
        item: Option<TypeHandle>,
    ) -> Result<Input> {
        let ty = value.get_type(ctx);
        if ty.deref(ctx).is::<NeverType>() {
            let items = ArrayType::get(ctx, ty).into();
            return self.fit(ctx, value, items).map(Input::LiveArray);
        }
        Ok(match kind(ctx, value)? {
            Kind::Array => Input::LiveArray(value),
            kind if let Some(ops) = perry_mir::TypedArrayOps::of(kind) => {
                Input::TypedArray(value, ops)
            }
            Kind::Json => Input::Dynamic(self.dynamic_input(ctx, value)?),
            Kind::String => Input::String(value),
            Kind::Record
                if let Some(record) = shapes::iterable_record(ctx, value.get_type(ctx)) =>
            {
                Input::Cursor(self.open_cursor(ctx, value, record)?, item)
            }
            kind if kind == Kind::Exception
                || perry_mir::typed::<RecordType>(ctx, ty)
                    .is_some_and(|record| record.deref(ctx).kind() == RecordKind::Tuple)
                || crate::lower::value_unions::is_value_union(ctx, ty) =>
            {
                let boxed = self.box_json(ctx, value)?;
                Input::Dynamic(self.dynamic_input(ctx, boxed)?)
            }
            _ => bail_unsupported!(
                "synchronous for...of requires a dense typed array or string; this receiver has no supported iterator"
            ),
        })
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    fn repeat<T>(
        &mut self,
        ctx: &mut Context,
        label: &str,
        condition: LoopCondition<'s>,
        update: Option<&'s Expr>,
        body: impl FnOnce(&mut Self, &mut Context, Ptr<BasicBlock>, Ptr<BasicBlock>) -> Result<T>,
    ) -> Result<T> {
        let header = self.mir.new_block(ctx, &format!("{label}_header"));
        let entered = self.mir.new_block(ctx, &format!("{label}_body"));
        let next = self.mir.new_block(ctx, &format!("{label}_next"));
        let done = self.mir.new_block(ctx, &format!("{label}_done"));
        let shared = match condition {
            LoopCondition::Indices(_, LoopBound::Cursor(cursor)) if cursor.shared() => Some(cursor),
            _ => None,
        };
        let exhausted = shared.map_or(done, |_| self.mir.new_block(ctx, "loop_exhausted"));
        let body_first = matches!(condition, LoopCondition::After(_));
        self.mir
            .jump(ctx, if body_first { entered } else { header });
        self.mir.switch_to(header);
        let test = match condition {
            LoopCondition::Before(None | Some(Expr::Bool(true)))
            | LoopCondition::After(Expr::Bool(true)) => None,
            LoopCondition::Before(Some(condition)) | LoopCondition::After(condition) => {
                Some(self.condition(ctx, condition)?)
            }
            LoopCondition::Indices(index, bound) => {
                let (current, limit) = match bound {
                    LoopBound::Cursor(cursor) => {
                        let (position, limit) = self.cursor_bounds(cursor, ctx)?;
                        self.mir.store(ctx, index, position);
                        (position, limit)
                    }
                    LoopBound::Dynamic(input) => {
                        let position = self.mir.load(ctx, index)?;
                        let current = self.dynamic_step(ctx, input, position)?;
                        self.mir.store(ctx, index, current);
                        (current, self.mir.number(ctx, f64::INFINITY))
                    }
                    LoopBound::Fixed(limit) => (self.mir.load(ctx, index)?, limit),
                    LoopBound::TypedArray(view, checked_length) => (
                        self.mir.load(ctx, index)?,
                        self.intrinsic(ctx, checked_length, vec![view]),
                    ),
                    LoopBound::Array(array) => (
                        self.mir.load(ctx, index)?,
                        self.mir.array_length(ctx, array),
                    ),
                };
                Some(self.mir.compare(ctx, CompareKind::Lt, current, limit))
            }
        };
        match test {
            Some(test) => self.mir.branch(ctx, test, entered, exhausted),
            None => self.mir.jump(ctx, entered),
        }
        self.mir.switch_to(entered);
        let output = body(self, ctx, next, done)?;
        self.mir.jump(ctx, next);
        self.mir.switch_to(next);
        if let Some(update) = update {
            self.effect(ctx, update)?;
        }
        if let LoopCondition::Indices(index, bound) = condition
            && !matches!(bound, LoopBound::Cursor(_))
        {
            let current = self.mir.load(ctx, index)?;
            let one = self.mir.number(ctx, 1.0);
            let advanced = self.mir.binary(ctx, BinaryKind::Add, current, one);
            self.mir.store(ctx, index, advanced);
        }
        self.mir.jump(ctx, header);
        if let Some(cursor) = shared {
            self.mir.switch_to(exhausted);
            self.exhaust_cursor(cursor, ctx);
            self.mir.jump(ctx, done);
        }
        self.mir.switch_to(done);
        Ok(output)
    }

    pub(crate) fn index_loop(
        &mut self,
        ctx: &mut Context,
        label: &str,
        start: Value,
        limit: Value,
        body: impl FnOnce(
            &mut Self,
            &mut Context,
            Value,
            Ptr<BasicBlock>,
            Ptr<BasicBlock>,
        ) -> Result<()>,
    ) -> Result<()> {
        let index = self.mir.entry_slot(ctx, start.get_type(ctx));
        self.mir.store(ctx, index, start);
        self.repeat(
            ctx,
            label,
            LoopCondition::Indices(index, LoopBound::Fixed(limit)),
            None,
            |b, ctx, next, done| {
                let current = b.mir.load(ctx, index)?;
                body(b, ctx, current, next, done)
            },
        )
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn with_handler<T>(
        &mut self,
        ctx: &mut Context,
        handler: Option<Handler>,
        finally: Option<&'s [Stmt]>,
        lower: impl FnOnce(&mut Self, &mut Context) -> Result<T>,
    ) -> Result<T> {
        let outer = self.mir.replace_handler(handler);
        let depth = self.frame.controls.len();
        if let Some(body) = finally {
            self.frame.controls.push(Control::Finally {
                body,
                handler: outer,
            });
        }
        let result = lower(self, ctx);
        self.frame.controls.truncate(depth);
        self.mir.replace_handler(outer);
        result
    }
}
