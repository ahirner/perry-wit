//! Structured source control flow expressed as ordinary typed MIR blocks.
use super::*;
use crate::engine::solve::IteratorTargets;
use crate::lower::collections::LiveCursor;

mod traversal;
pub(super) use traversal::{ArrayOutput, Holes, Input, Span};

#[derive(Default)]
pub(super) struct LoopUpdate<'s> {
    pub(super) expression: Option<&'s Expr>,
    pub(super) variables: Vec<LoopVariable>,
}

/// A variable of a loop head that a closure or a class captures.
#[derive(Clone, Copy)]
pub(super) struct LoopVariable {
    pub(super) id: LocalId,
    pub(super) local: LocalBinding,
    pub(super) boxed: bool,
}

#[derive(Clone, Copy)]
pub(super) enum LoopCondition<'s> {
    Before(Option<&'s Expr>),
    After(&'s Expr),
    Indices(Value, LoopBound),
}

#[derive(Clone, Copy)]
pub(crate) struct RuntimeIterator {
    state: Value,
    targets: IteratorTargets,
}

impl RuntimeIterator {
    pub(super) fn close(
        self,
        builder: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        abrupt: bool,
    ) -> Result<()> {
        let abrupt = builder.boolean(ctx, abrupt);
        builder.call_instance(ctx, self.targets.close, &[self.state, abrupt])?;
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(crate) enum DynamicInput {
    Runtime(RuntimeIterator),
    Cursor {
        cursor: LiveCursor,
        output: Value,
    },
    Native {
        source: Value,
        output: Value,
        bound: Value,
    },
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
                |b, ctx| Ok(b.number(ctx, f64::INFINITY)),
                |b, ctx, _, _| Ok(b.boolean(ctx, true)),
                |b, ctx, item, index| {
                    let item = b.box_json(ctx, item)?;
                    b.store(ctx, output, item);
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
            DynamicInput::Cursor { output, .. } => self.load(ctx, output),
            DynamicInput::Native { output, .. } => {
                let zero = self.number(ctx, 0.0);
                self.element_at(ctx, output, zero)
            }
        }
    }

    pub(super) fn enter_case(&mut self, ctx: &mut Context, test: Value) -> Ptr<BasicBlock> {
        let matched = self.new_block(ctx, "case");
        let next = self.new_block(ctx, "next");
        self.branch(ctx, test, matched, next);
        self.switch_to(matched);
        next
    }

    pub(super) fn reachable(&self, ctx: &Context, block: Ptr<BasicBlock>) -> bool {
        let entry = self.entry_block();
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
        let done = self.new_block(ctx, "switch_done");
        let blocks: Vec<_> = cases
            .iter()
            .map(|_| self.new_block(ctx, "switch_case"))
            .collect();
        let default = cases
            .iter()
            .zip(&blocks)
            .find(|(case, _)| case.test.is_none())
            .map_or(done, |(_, &block)| block);
        for (case, &block) in cases.iter().zip(&blocks) {
            if let Some(test) = &case.test {
                match self
                    .shapes
                    .specialization
                    .instances
                    .selected(self.frame.owner, test)
                {
                    Some(0) => continue,
                    Some(_) => {
                        self.jump(ctx, block);
                        break;
                    }
                    None => {}
                }
                let test = self.expression(ctx, test)?;
                let matches = self.comparison_values(ctx, &CompareOp::Eq, value, test)?;
                let next = self.new_block(ctx, "switch_test");
                self.branch(ctx, matches, block, next);
                self.switch_to(next);
            }
        }
        self.jump(ctx, default);
        self.frame.controls.push(Control::Switch {
            label,
            break_to: done,
        });
        for (index, (case, &block)) in cases.iter().zip(&blocks).enumerate() {
            self.switch_to(block);
            if self.reachable(ctx, block) {
                self.statements(ctx, &case.body)?;
            }
            self.jump(ctx, blocks.get(index + 1).copied().unwrap_or(done));
        }
        self.frame.controls.pop();
        self.switch_to(done);
        Ok(())
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    /// Leave with exception `status`: to the innermost handler, or out of the function. Ends
    /// the current block.
    pub(super) fn propagate(&mut self, ctx: &mut Context, status: Value) {
        match self.handler {
            Some(handler) => {
                self.emit(BrOp::new(ctx, handler, vec![status]), ctx);
            }
            None => {
                self.emit(RethrowOp::new(ctx, status), ctx);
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
                Err(iterator) => iterator.close(b, ctx, false)?,
            }
            if !b.terminated(ctx) {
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
        let join = self.new_block(ctx, "join");
        // The exceptional path of `finally`: run it, then throw the exception again.
        let rethrow_block = finally.map(|_| self.catch_handler(ctx));
        let catch_block = catch.map(|_| self.catch_handler(ctx));
        let first = catch_block
            .or(rethrow_block)
            .ok_or_else(|| Diagnostic::internal("try without catch or finally"))?;

        self.with_handler(ctx, Some(first), finally, |b, ctx| b.statements(ctx, body))?;
        if !self.terminated(ctx) {
            self.statements(ctx, finally.unwrap_or_default())?;
            self.jump(ctx, join);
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
            let handler = rethrow_block.or(self.handler);
            self.with_handler(ctx, handler, finally, |b, ctx| {
                b.statements(ctx, &clause.body)
            })?;
            if !self.terminated(ctx) {
                self.statements(ctx, finally.unwrap_or_default())?;
                self.jump(ctx, join);
            }
        }

        if let Some(block) = rethrow_block {
            let exception = self.catch_exception(ctx, block);
            self.statements(ctx, finally.unwrap_or_default())?;
            if !self.terminated(ctx) {
                let again = self.emit_value(RaiseOp::new(ctx, exception), ctx);
                self.propagate(ctx, again);
            }
        }
        self.switch_to(join);
        Ok(())
    }

    pub(super) fn catch_handler(&self, ctx: &mut Context) -> Handler {
        let ty = IntegerType::get(ctx, 32, Signedness::Signless).into();
        self.result_block(ctx, ty)
    }

    pub(super) fn catch_exception(&mut self, ctx: &mut Context, handler: Handler) -> Value {
        self.switch_to(handler);
        let caught = handler.deref(ctx).get_argument(0);
        self.pass_exit(ctx, caught);
        self.emit_value(CatchOp::new(ctx, caught), ctx)
    }

    /// `process.exit` unwinds through handlers without running them.
    fn pass_exit(&mut self, ctx: &mut Context, status: Value) {
        let exit = self.i32(ctx, EXIT_STATUS);
        let exiting = self.compare(ctx, CompareKind::Eq, status, exit);
        let leave = self.new_block(ctx, "exit");
        let stay = self.new_block(ctx, "handle");
        self.branch(ctx, exiting, leave, stay);
        self.switch_to(leave);
        if self.handler.is_none() {
            let rethrow = RethrowOp::new(ctx, status);
            perry_mir::set_exit_only(ctx, &rethrow);
            self.emit(rethrow, ctx);
        } else {
            self.propagate(ctx, status);
        }
        self.switch_to(stay);
    }

    /// `for (init; condition; update) body`, `while`, and `do … while`.
    pub(super) fn loop_(
        &mut self,
        ctx: &mut Context,
        init: Option<&'s Stmt>,
        condition: LoopCondition<'s>,
        update: LoopUpdate<'s>,
        body: &'s [Stmt],
        label: Option<&'s str>,
    ) -> Result<()> {
        let source = match self.shapes.specialization.instances.locals.for_of(init) {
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
                b.shapes.bindings.insert(id, local)?;
                emit_body(b, ctx, next, done)
            }),
            None => self.repeat(ctx, "source", condition, update, emit_body),
        }
    }

    fn iteration_input(
        &mut self,
        ctx: &mut Context,
        iteration: hir_compat::Iteration<'s>,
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
        array_like: bool,
    ) -> Result<DynamicInput> {
        let allow = self.boolean(ctx, array_like);
        let plans = &self.shapes.specialization.instances;
        if let Some(owner) = plans.runtime_owner(self.frame.owner, self.runtime_arm)
            && let Some(targets) = plans.generated_calls.iteration(owner, self.runtime_site)
        {
            let state = self
                .call_instance(ctx, targets.open, &[value, allow])?
                .ok_or_else(|| internal!("openIterator returned no state"))?;
            return Ok(DynamicInput::Runtime(RuntimeIterator { targets, state }));
        }
        let bound = self.intrinsic(ctx, Intrinsic::JsonIterationBound, vec![value, allow]);
        let empty = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let output = self.emit_value(ArrayNewOp::new(ctx, empty.get_type(ctx), vec![empty]), ctx);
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
            kind if let Some(ops) = kind.typed_array() => Input::TypedArray(value, ops),
            Kind::Json => Input::Dynamic(self.dynamic_input(ctx, value, false)?),
            Kind::String => Input::String(value),
            Kind::Record
                if let Some(record) = collections::iterable_record(ctx, value.get_type(ctx)) =>
            {
                Input::Cursor(LiveCursor::open(self, ctx, value, record)?, item)
            }
            kind if kind == Kind::Exception
                || crate::lower::value_unions::is_value_union(ctx, value.get_type(ctx)) =>
            {
                let boxed = self.box_json(ctx, value)?;
                Input::Dynamic(self.dynamic_input(ctx, boxed, false)?)
            }
            _ => bail_unsupported!(
                "synchronous for...of requires a dense typed array or string; this receiver has no supported iterator"
            ),
        })
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    /// CreatePerIterationEnvironment runs before the first test and before each update.
    fn next_iteration(&mut self, ctx: &mut Context, variables: &[LoopVariable]) -> Result<()> {
        for &LoopVariable { local, boxed, .. } in variables {
            let mut value = self.load(ctx, local.slot)?;
            if local.cell.is_some() {
                value = self.record_field(ctx, value, "v")?;
            }
            if boxed {
                value = self.copy_box(ctx, value)?;
            }
            if let Some(layout) = local.cell {
                value = self.new_cell(ctx, layout, value, true);
            }
            self.store(ctx, local.slot, value);
        }
        Ok(())
    }

    fn copy_box(&mut self, ctx: &mut Context, array: Value) -> Result<Value> {
        let (element, item) = if array.get_type(ctx).deref(ctx).is::<JsonType>() {
            (JsonType::get(ctx).into(), self.json_get(ctx, array, "0"))
        } else {
            let first = self.number(ctx, 0.0);
            (
                self.array_element(ctx, array)?,
                self.element_at(ctx, array, first)?,
            )
        };
        let copy = self.emit_value(ArrayNewOp::new(ctx, element, vec![item]), ctx);
        self.fit(ctx, copy, array.get_type(ctx))
    }

    fn repeat<T>(
        &mut self,
        ctx: &mut Context,
        label: &str,
        condition: LoopCondition<'s>,
        update: LoopUpdate<'s>,
        body: impl FnOnce(&mut Self, &mut Context, Ptr<BasicBlock>, Ptr<BasicBlock>) -> Result<T>,
    ) -> Result<T> {
        let header = self.new_block(ctx, &format!("{label}_header"));
        let entered = self.new_block(ctx, &format!("{label}_body"));
        let next = self.new_block(ctx, &format!("{label}_next"));
        let done = self.new_block(ctx, &format!("{label}_done"));
        let shared = match condition {
            LoopCondition::Indices(_, LoopBound::Cursor(cursor)) if cursor.shared() => Some(cursor),
            _ => None,
        };
        let exhausted = shared.map_or(done, |_| self.new_block(ctx, "loop_exhausted"));
        let body_first = matches!(condition, LoopCondition::After(_));
        self.next_iteration(ctx, &update.variables)?;
        self.jump(ctx, if body_first { entered } else { header });
        let enclosing = self.frame.next_iteration.len();
        let variables = || update.variables.iter().map(|variable| variable.id);
        self.frame.next_iteration.extend(variables());
        self.switch_to(header);
        let test = match condition {
            LoopCondition::Before(None | Some(Expr::Bool(true)))
            | LoopCondition::After(Expr::Bool(true)) => None,
            LoopCondition::Before(Some(condition)) | LoopCondition::After(condition) => {
                Some(self.condition(ctx, condition)?)
            }
            LoopCondition::Indices(index, bound) => {
                let (current, limit) = match bound {
                    LoopBound::Cursor(cursor) => {
                        let (position, limit) = cursor.bounds(self, ctx)?;
                        self.store(ctx, index, position);
                        (position, limit)
                    }
                    LoopBound::Dynamic(input) => {
                        let position = self.load(ctx, index)?;
                        let current = self.dynamic_step(ctx, input, position)?;
                        self.store(ctx, index, current);
                        (current, self.number(ctx, f64::INFINITY))
                    }
                    LoopBound::Fixed(limit) => (self.load(ctx, index)?, limit),
                    LoopBound::TypedArray(view, checked_length) => (
                        self.load(ctx, index)?,
                        self.intrinsic(ctx, checked_length, vec![view]),
                    ),
                    LoopBound::Array(array) => {
                        (self.load(ctx, index)?, self.array_length(ctx, array))
                    }
                };
                Some(self.compare(ctx, CompareKind::Lt, current, limit))
            }
        };
        match test {
            Some(test) => self.branch(ctx, test, entered, exhausted),
            None => self.jump(ctx, entered),
        }
        self.switch_to(entered);
        self.frame.next_iteration.truncate(enclosing);
        let output = body(self, ctx, next, done)?;
        self.frame.next_iteration.extend(variables());
        self.jump(ctx, next);
        self.switch_to(next);
        self.next_iteration(ctx, &update.variables)?;
        if let Some(update) = update.expression {
            self.effect(ctx, update)?;
        }
        if let LoopCondition::Indices(index, bound) = condition
            && !matches!(bound, LoopBound::Cursor(_))
        {
            let current = self.load(ctx, index)?;
            let one = self.number(ctx, 1.0);
            let advanced = self.binary(ctx, BinaryKind::Add, current, one);
            self.store(ctx, index, advanced);
        }
        self.jump(ctx, header);
        if let Some(cursor) = shared {
            self.switch_to(exhausted);
            cursor.exhaust(self, ctx);
            self.jump(ctx, done);
        }
        self.switch_to(done);
        Ok(output)
    }

    pub(crate) fn index_loop<T>(
        &mut self,
        ctx: &mut Context,
        label: &str,
        start: Value,
        limit: Value,
        body: impl FnOnce(&mut Self, &mut Context, Value, Ptr<BasicBlock>, Ptr<BasicBlock>) -> Result<T>,
    ) -> Result<T> {
        let index = self.entry_slot(ctx, start.get_type(ctx));
        self.store(ctx, index, start);
        self.repeat(
            ctx,
            label,
            LoopCondition::Indices(index, LoopBound::Fixed(limit)),
            LoopUpdate::default(),
            |b, ctx, next, done| {
                let current = b.load(ctx, index)?;
                body(b, ctx, current, next, done)
            },
        )
    }
}
