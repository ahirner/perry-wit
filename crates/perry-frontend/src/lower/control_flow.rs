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
    pub(super) fn close_iterator(&mut self, iterator: RuntimeIterator, abrupt: bool) -> Result<()> {
        let abrupt = self.mir.boolean(self.ctx, abrupt);
        self.call_instance(iterator.targets.close, &[iterator.state, abrupt])?;
        Ok(())
    }

    /// The position after `position` in a dynamic iterable, `Infinity` once it is done.
    pub(super) fn dynamic_step(&mut self, input: DynamicInput, position: Value) -> Result<Value> {
        match input {
            DynamicInput::Runtime(iterator) => {
                let next = self
                    .call_instance(iterator.targets.step, &[iterator.state, position])?
                    .ok_or_else(|| internal!("stepIterator returned no position"))?;
                self.fit(next, position.get_type(self.ctx))
            }
            DynamicInput::Cursor { cursor, output } => self.find_item(
                Input::Cursor(cursor, Some(JsonType::get(self.ctx).into())),
                |b| Ok(b.mir.number(b.ctx, f64::INFINITY)),
                |b, _, _| Ok(b.mir.boolean(b.ctx, true)),
                |b, item, index| {
                    let item = b.box_json(item)?;
                    b.mir.store(b.ctx, output, item);
                    Ok(index)
                },
            ),
            DynamicInput::Native {
                source,
                output,
                bound,
            } => {
                let operands = vec![source, position, output, bound];
                Ok(self.intrinsic(Intrinsic::JsonIteratorNext, operands))
            }
        }
    }

    pub(super) fn dynamic_value(&mut self, input: DynamicInput) -> Result<Value> {
        match input {
            DynamicInput::Runtime(iterator) => self
                .call_instance(iterator.targets.value, &[iterator.state])?
                .ok_or_else(|| internal!("iteratorValue returned no value")),
            DynamicInput::Cursor { output, .. } => self.mir.load(self.ctx, output),
            DynamicInput::Native { output, .. } => {
                let zero = self.mir.number(self.ctx, 0.0);
                self.element_at(output, zero)
            }
        }
    }

    pub(super) fn reachable(&self, block: Ptr<BasicBlock>) -> bool {
        let entry = self.mir.entry_block();
        let mut seen = HashSet::new();
        let mut pending = vec![block];
        while let Some(block) = pending.pop() {
            if block == entry {
                return true;
            }
            if seen.insert(block) {
                pending.extend(block.preds(self.ctx));
            }
        }
        false
    }

    pub(super) fn switch(
        &mut self,
        discriminant: &'s Expr,
        cases: &'s [perry_hir::ir::SwitchCase],
        label: Option<&'s str>,
    ) -> Result<()> {
        let value = self.expression(discriminant)?;
        let done = self.mir.new_block(self.ctx, "switch_done");
        let blocks: Vec<_> = cases
            .iter()
            .map(|_| self.mir.new_block(self.ctx, "switch_case"))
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
                        self.mir.jump(self.ctx, block);
                        break;
                    }
                    None => {}
                }
                let test = self.expression(test)?;
                let matches = self.comparison_values(&CompareOp::Eq, value, test)?;
                let next = self.mir.new_block(self.ctx, "switch_test");
                self.mir.branch(self.ctx, matches, block, next);
                self.mir.switch_to(next);
            }
        }
        self.mir.jump(self.ctx, default);
        self.frame.controls.push(Control::Switch {
            label,
            break_to: done,
        });
        for (index, (case, &block)) in cases.iter().zip(&blocks).enumerate() {
            self.mir.switch_to(block);
            if self.reachable(block) {
                self.statements(&case.body)?;
            }
            self.mir
                .jump(self.ctx, blocks.get(index + 1).copied().unwrap_or(done));
        }
        self.frame.controls.pop();
        self.mir.switch_to(done);
        Ok(())
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    /// Leave with exception `status`: to the innermost handler, or out of the function. Ends
    /// the current block.
    pub(super) fn propagate(&mut self, status: Value) {
        match self.mir.handler {
            Some(handler) => {
                self.mir
                    .emit(BrOp::new(self.ctx, handler, vec![status]), self.ctx);
            }
            None => {
                self.mir.emit(RethrowOp::new(self.ctx, status), self.ctx);
            }
        }
    }

    /// Run the bodies of the `finally` blocks that a jump out of them leaves, innermost first,
    /// with only the handlers outside each `try` active.
    pub(super) fn run_finallies(&mut self, depth: usize) -> Result<()> {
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
        let result = self.with_handler(handler, None, |b| {
            match action {
                Ok(body) => b.statements(body)?,
                Err(iterator) => b.close_iterator(iterator, false)?,
            }
            if !b.mir.terminated(b.ctx) {
                b.run_finallies(depth)?;
            }
            Ok(())
        });
        self.frame.controls.extend(inner);
        result
    }

    /// `try { body } catch (param) { handler } finally { cleanup }`.
    pub(super) fn try_(
        &mut self,
        body: &'s [Stmt],
        catch: Option<&'s perry_hir::ir::CatchClause>,
        finally: Option<&'s [Stmt]>,
    ) -> Result<()> {
        let join = self.mir.new_block(self.ctx, "join");
        // The exceptional path of `finally`: run it, then throw the exception again.
        let rethrow_block = finally.map(|_| self.catch_handler());
        let catch_block = catch.map(|_| self.catch_handler());
        let first = catch_block
            .or(rethrow_block)
            .ok_or_else(|| Diagnostic::internal("try without catch or finally"))?;

        self.with_handler(Some(first), finally, |b| b.statements(body))?;
        if !self.mir.terminated(self.ctx) {
            self.statements(finally.unwrap_or_default())?;
            self.mir.jump(self.ctx, join);
        }

        if let (Some(clause), Some(block)) = (catch, catch_block) {
            let exception = self.catch_exception(block);
            if let Some((id, _)) = &clause.param {
                let binding = match self.local_storage(*id) {
                    Some(crate::engine::Storage::Value(ty)) => self.shapes.resolved_binding(ty)?,
                    _ => BindingType::plain(exception.get_type(self.ctx)),
                };
                self.bind_value(*id, binding, exception)?;
            }
            let handler = rethrow_block.or(self.mir.handler);
            self.with_handler(handler, finally, |b| b.statements(&clause.body))?;
            if !self.mir.terminated(self.ctx) {
                self.statements(finally.unwrap_or_default())?;
                self.mir.jump(self.ctx, join);
            }
        }

        if let Some(block) = rethrow_block {
            let exception = self.catch_exception(block);
            self.statements(finally.unwrap_or_default())?;
            if !self.mir.terminated(self.ctx) {
                let again = self
                    .mir
                    .emit_value(RaiseOp::new(self.ctx, exception), self.ctx);
                self.propagate(again);
            }
        }
        self.mir.switch_to(join);
        Ok(())
    }

    pub(super) fn catch_handler(&mut self) -> Handler {
        let ty = IntegerType::get(self.ctx, 32, Signedness::Signless).into();
        self.mir.result_block(self.ctx, ty)
    }

    pub(super) fn catch_exception(&mut self, handler: Handler) -> Value {
        self.mir.switch_to(handler);
        let caught = handler.deref(self.ctx).get_argument(0);
        self.pass_exit(caught);
        self.mir
            .emit_value(CatchOp::new(self.ctx, caught), self.ctx)
    }

    /// `process.exit` unwinds through handlers without running them.
    fn pass_exit(&mut self, status: Value) {
        let exit = self.mir.i32(self.ctx, EXIT_STATUS);
        let exiting = self.mir.compare(self.ctx, CompareKind::Eq, status, exit);
        let leave = self.mir.new_block(self.ctx, "exit");
        let stay = self.mir.new_block(self.ctx, "handle");
        self.mir.branch(self.ctx, exiting, leave, stay);
        self.mir.switch_to(leave);
        if self.mir.handler.is_none() {
            let rethrow = RethrowOp::new(self.ctx, status);
            perry_mir::set_exit_only(self.ctx, &rethrow);
            self.mir.emit(rethrow, self.ctx);
        } else {
            self.propagate(status);
        }
        self.mir.switch_to(stay);
    }

    /// `for (init; condition; update) body`, `while`, and `do … while`.
    pub(super) fn loop_(
        &mut self,
        init: Option<&'s Stmt>,
        condition: LoopCondition<'s>,
        update: Option<&'s Expr>,
        body: &'s [Stmt],
        label: Option<&'s str>,
    ) -> Result<()> {
        let source = match self.definitions.plan.instances.locals.for_of(init) {
            Some(iteration) => Some((iteration.binding, self.iteration_input(iteration)?)),
            None => {
                if let Some(init) = init {
                    self.statements(std::slice::from_ref(init))?;
                }
                None
            }
        };
        let emit_body = |b: &mut Self, next, done| {
            b.frame.controls.push(Control::Loop {
                label,
                continue_to: next,
                break_to: done,
            });
            let lowered = b.statements(body);
            b.frame.controls.pop();
            lowered
        };
        match source {
            Some((id, input)) => self.iterate(input, |b, item, _, next, done| {
                let local = b.initialized_local(item);
                b.bindings.insert(id, local)?;
                emit_body(b, next, done)
            }),
            None => self.repeat("source", condition, update, emit_body),
        }
    }

    fn iteration_input(
        &mut self,
        iteration: crate::engine::iteration::Iteration<'s>,
    ) -> Result<Input> {
        let source = iteration.source;
        if matches!(source, Expr::UrlSearchParamsNew(_)) {
            bail_unsupported!(
                "synchronous for...of requires a dense typed array or string; URLSearchParams iteration is unsupported"
            );
        }
        let value = self.defined_operand(source)?;
        if matches!(source, Expr::Array(..)) && matches!(kind(self.ctx, value)?, Kind::Array) {
            return Ok(Input::Array(value, Holes::Present));
        }
        let id = iteration.binding;
        let item = match self.local_storage(id) {
            Some(crate::engine::Storage::ErasedFunction { .. }) => None,
            storage => Some(self.declared_local(storage)?.carrier),
        };
        self.with_runtime_site(source, |b| b.iterable_input(value, item))
    }

    pub(super) fn dynamic_input(&mut self, value: Value) -> Result<DynamicInput> {
        let array_like = self.mir.boolean(self.ctx, false);
        let plans = &self.definitions.plan.instances;
        if let Some(owner) = plans.runtime_owner(self.frame.owner, self.runtime_arm)
            && let Some(targets) = plans.generated_calls.iteration(owner, self.runtime_site)
        {
            let state = self
                .call_instance(targets.open, &[value, array_like])?
                .ok_or_else(|| internal!("openIterator returned no state"))?;
            return Ok(DynamicInput::Runtime(RuntimeIterator { targets, state }));
        }
        let bound = self.intrinsic(Intrinsic::JsonIterationBound, vec![value, array_like]);
        let empty = self.intrinsic(Intrinsic::JsonUndefined, vec![]);
        let output = self.mir.emit_value(
            ArrayNewOp::new(self.ctx, empty.get_type(self.ctx), vec![empty]),
            self.ctx,
        );
        Ok(DynamicInput::Native {
            source: value,
            output,
            bound,
        })
    }

    pub(super) fn iterable_input(
        &mut self,
        value: Value,
        item: Option<TypeHandle>,
    ) -> Result<Input> {
        let ty = value.get_type(self.ctx);
        if ty.deref(self.ctx).is::<NeverType>() {
            let items = ArrayType::get(self.ctx, ty).into();
            return self.fit(value, items).map(Input::LiveArray);
        }
        Ok(match kind(self.ctx, value)? {
            Kind::Array => Input::LiveArray(value),
            kind if let Some(ops) = perry_mir::TypedArrayOps::of(kind) => {
                Input::TypedArray(value, ops)
            }
            Kind::Json => Input::Dynamic(self.dynamic_input(value)?),
            Kind::String => Input::String(value),
            Kind::Record
                if let Some(record) =
                    shapes::iterable_record(self.ctx, value.get_type(self.ctx)) =>
            {
                Input::Cursor(self.open_cursor(value, record)?, item)
            }
            kind if kind == Kind::Exception
                || perry_mir::typed::<RecordType>(self.ctx, ty)
                    .is_some_and(|record| record.deref(self.ctx).kind() == RecordKind::Tuple)
                || crate::lower::value_unions::is_value_union(self.ctx, ty) =>
            {
                let boxed = self.box_json(value)?;
                Input::Dynamic(self.dynamic_input(boxed)?)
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
        label: &str,
        condition: LoopCondition<'s>,
        update: Option<&'s Expr>,
        body: impl FnOnce(&mut Self, Ptr<BasicBlock>, Ptr<BasicBlock>) -> Result<T>,
    ) -> Result<T> {
        let header = self.mir.new_block(self.ctx, &format!("{label}_header"));
        let entered = self.mir.new_block(self.ctx, &format!("{label}_body"));
        let next = self.mir.new_block(self.ctx, &format!("{label}_next"));
        let done = self.mir.new_block(self.ctx, &format!("{label}_done"));
        let shared = match condition {
            LoopCondition::Indices(_, LoopBound::Cursor(cursor)) if cursor.shared() => Some(cursor),
            _ => None,
        };
        let exhausted = shared.map_or(done, |_| self.mir.new_block(self.ctx, "loop_exhausted"));
        let body_first = matches!(condition, LoopCondition::After(_));
        self.mir
            .jump(self.ctx, if body_first { entered } else { header });
        self.mir.switch_to(header);
        let test = match condition {
            LoopCondition::Before(None | Some(Expr::Bool(true)))
            | LoopCondition::After(Expr::Bool(true)) => None,
            LoopCondition::Before(Some(condition)) | LoopCondition::After(condition) => {
                Some(self.condition(condition)?)
            }
            LoopCondition::Indices(index, bound) => {
                let (current, limit) = match bound {
                    LoopBound::Cursor(cursor) => {
                        let (position, limit) = self.cursor_bounds(cursor)?;
                        self.mir.store(self.ctx, index, position);
                        (position, limit)
                    }
                    LoopBound::Dynamic(input) => {
                        let position = self.mir.load(self.ctx, index)?;
                        let current = self.dynamic_step(input, position)?;
                        self.mir.store(self.ctx, index, current);
                        (current, self.mir.number(self.ctx, f64::INFINITY))
                    }
                    LoopBound::Fixed(limit) => (self.mir.load(self.ctx, index)?, limit),
                    LoopBound::TypedArray(view, checked_length) => (
                        self.mir.load(self.ctx, index)?,
                        self.intrinsic(checked_length, vec![view]),
                    ),
                    LoopBound::Array(array) => (
                        self.mir.load(self.ctx, index)?,
                        self.mir.array_length(self.ctx, array),
                    ),
                };
                Some(self.mir.compare(self.ctx, CompareKind::Lt, current, limit))
            }
        };
        match test {
            Some(test) => self.mir.branch(self.ctx, test, entered, exhausted),
            None => self.mir.jump(self.ctx, entered),
        }
        self.mir.switch_to(entered);
        let output = body(self, next, done)?;
        self.mir.jump(self.ctx, next);
        self.mir.switch_to(next);
        if let Some(update) = update {
            self.effect(update)?;
        }
        if let LoopCondition::Indices(index, bound) = condition
            && !matches!(bound, LoopBound::Cursor(_))
        {
            let current = self.mir.load(self.ctx, index)?;
            let one = self.mir.number(self.ctx, 1.0);
            let advanced = self.mir.binary(self.ctx, BinaryKind::Add, current, one);
            self.mir.store(self.ctx, index, advanced);
        }
        self.mir.jump(self.ctx, header);
        if let Some(cursor) = shared {
            self.mir.switch_to(exhausted);
            self.exhaust_cursor(cursor);
            self.mir.jump(self.ctx, done);
        }
        self.mir.switch_to(done);
        Ok(output)
    }

    pub(crate) fn index_loop(
        &mut self,
        label: &str,
        start: Value,
        limit: Value,
        body: impl FnOnce(&mut Self, Value, Ptr<BasicBlock>, Ptr<BasicBlock>) -> Result<()>,
    ) -> Result<()> {
        let index = self.mir.entry_slot(self.ctx, start.get_type(self.ctx));
        self.mir.store(self.ctx, index, start);
        self.repeat(
            label,
            LoopCondition::Indices(index, LoopBound::Fixed(limit)),
            None,
            |b, next, done| {
                let current = b.mir.load(b.ctx, index)?;
                body(b, current, next, done)
            },
        )
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn with_handler<T>(
        &mut self,
        handler: Option<Handler>,
        finally: Option<&'s [Stmt]>,
        lower: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let outer = self.mir.replace_handler(handler);
        let depth = self.frame.controls.len();
        if let Some(body) = finally {
            self.frame.controls.push(Control::Finally {
                body,
                handler: outer,
            });
        }
        let result = lower(self);
        self.frame.controls.truncate(depth);
        self.mir.replace_handler(outer);
        result
    }
}
