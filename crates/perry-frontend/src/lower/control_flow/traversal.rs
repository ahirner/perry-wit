use super::*;
use crate::lower::cursor::insert_before_terminator;

#[derive(Clone, Copy)]
pub(crate) enum Holes {
    Present,
    Dense,
    Skip,
    Preserve(Ptr<BasicBlock>),
}
pub(crate) struct Span {
    pub(crate) start: Value,
    pub(crate) limit: Value,
}
pub(crate) enum Input {
    Array(Value, Holes),
    LiveArray(Value),
    Dynamic(DynamicInput),
    TypedArray(Value, &'static perry_mir::TypedArrayOps),
    String(Value),
    Slice(Value, Span, Holes),
    Cursor(LiveCursor, Option<TypeHandle>),
}
pub(crate) enum ArrayOutput {
    Item(Value),
    Items(Value),
}

impl ArrayOutput {
    pub(crate) fn append_to(self, builder: &mut Cursor, ctx: &mut Context, array: Value) {
        match self {
            Self::Item(value) => {
                builder.emit(ArrayPushOp::new(ctx, array, value), ctx);
            }
            Self::Items(items) => {
                builder.emit(perry_mir::ArrayExtendOp::new(ctx, array, items), ctx);
            }
        }
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(crate) fn iterate<T>(
        &mut self,
        input: Input,
        body: impl FnOnce(&mut Self, Value, Value, Ptr<BasicBlock>, Ptr<BasicBlock>) -> Result<T>,
    ) -> Result<T> {
        let (start, bound) = match &input {
            Input::Slice(_, span, _) => (span.start, LoopBound::Fixed(span.limit)),
            Input::Array(array, _) => (
                self.mir.number(self.ctx, 0.0),
                LoopBound::Fixed(self.mir.array_length(self.ctx, *array)),
            ),
            Input::TypedArray(value, ops) => (
                self.mir.number(self.ctx, 0.0),
                LoopBound::TypedArray(*value, ops.iter_length),
            ),
            Input::Dynamic(input) => (self.mir.number(self.ctx, 0.0), LoopBound::Dynamic(*input)),
            Input::LiveArray(value) => (self.mir.number(self.ctx, 0.0), LoopBound::Array(*value)),
            Input::String(value) => (
                self.mir.number(self.ctx, 0.0),
                LoopBound::Fixed(self.string_length(*value)),
            ),
            Input::Cursor(cursor, _) => {
                (self.mir.number(self.ctx, 0.0), LoopBound::Cursor(*cursor))
            }
        };
        let index = self.mir.entry_slot(self.ctx, start.get_type(self.ctx));
        self.mir.store(self.ctx, index, start);
        let close = match input {
            Input::Dynamic(super::DynamicInput::Runtime(iterator)) => Some((
                iterator,
                self.mir.new_block(self.ctx, "iter_close"),
                self.catch_handler(),
            )),
            _ => None,
        };
        let mut loop_done = None;
        let output = self.repeat(
            "iterate",
            LoopCondition::Indices(index, bound),
            None,
            |b, next, done| {
                loop_done = Some(done);
                let current = b.mir.load(b.ctx, index)?;
                let item = match input {
                    Input::Array(value, holes) | Input::Slice(value, _, holes) => match holes {
                        Holes::Present => b.element_at(value, current)?,
                        Holes::Dense => b.array_value(value, current)?,
                        Holes::Skip | Holes::Preserve(_) => {
                            let present = if b.definitions.plan.flags.sparse_arrays() {
                                b.mir.emit_value(
                                    perry_mir::ArrayPresentOp::new(b.ctx, value, current),
                                    b.ctx,
                                )
                            } else {
                                let length = b.mir.array_length(b.ctx, value);
                                b.mir.compare(b.ctx, CompareKind::Lt, current, length)
                            };
                            let read = b.mir.new_block(b.ctx, "array_read");
                            let missing = match holes {
                                Holes::Preserve(hole) => hole,
                                _ => next,
                            };
                            b.mir.branch(b.ctx, present, read, missing);
                            b.mir.switch_to(read);
                            b.element_at(value, current)?
                        }
                    },
                    Input::TypedArray(value, ops) => b.intrinsic(ops.get, vec![value, current]),
                    Input::Dynamic(input) => b.dynamic_value(input)?,
                    Input::LiveArray(value) => b.array_value(value, current)?,
                    Input::String(value) => {
                        b.intrinsic(Intrinsic::StringIndex, vec![value, current])
                    }
                    Input::Cursor(cursor, item) => (b.advance_cursor(cursor, current, next)?)
                        .materialize(Ok, |fields| b.pair(fields, item))?,
                };
                if let Some((iterator, break_close, rethrow)) = close {
                    let handler = b.mir.handler;
                    b.with_handler(Some(rethrow), None, |b| {
                        b.frame
                            .controls
                            .push(Control::IteratorClose { iterator, handler });
                        body(b, item, current, next, break_close)
                    })
                } else {
                    body(b, item, current, next, done)
                }
            },
        )?;
        if let (Some((iterator, break_close, rethrow)), Some(done)) = (close, loop_done) {
            self.mir.switch_to(break_close);
            self.close_iterator(iterator, false)?;
            self.mir.jump(self.ctx, done);
            let exception = self.catch_exception(rethrow);
            self.close_iterator(iterator, true)?;
            let again = self
                .mir
                .emit_value(RaiseOp::new(self.ctx, exception), self.ctx);
            self.propagate(again);
            self.mir.switch_to(done);
        }
        Ok(output)
    }

    /// Return the first matching result and stop traversal, or return `miss` on exhaustion.
    pub(in crate::lower) fn find_item(
        &mut self,
        input: Input,
        miss: impl FnOnce(&mut Self) -> Result<Value>,
        matches: impl FnOnce(&mut Self, Value, Value) -> Result<Value>,
        found: impl FnOnce(&mut Self, Value, Value) -> Result<Value>,
    ) -> Result<Value> {
        let result = self.iterate(input, |b, item, index, next, _| {
            let matched = matches(b, item, index)?;
            let hit = b.mir.new_block(b.ctx, "search_hit");
            b.mir.branch(b.ctx, matched, hit, next);
            b.mir.switch_to(hit);
            let value = found(b, item, index)?;
            let result = b.mir.result_block(b.ctx, value.get_type(b.ctx));
            b.mir.emit(BrOp::new(b.ctx, result, vec![value]), b.ctx);
            Ok(result)
        })?;
        let fallback = miss(self)?;
        Ok(self.mir.finish_result(self.ctx, result, fallback))
    }

    pub(in crate::lower) fn preserve_holes(&mut self) -> Holes {
        if self.definitions.plan.flags.sparse_arrays() {
            Holes::Preserve(self.mir.new_block(self.ctx, "missing_element"))
        } else {
            Holes::Skip
        }
    }

    pub(crate) fn collect_items(
        &mut self,
        input: Input,
        item: impl FnOnce(&mut Self, Value, Value, Ptr<BasicBlock>) -> Result<ArrayOutput>,
    ) -> Result<Value> {
        let prepare = self.mir.block;
        let missing = match input {
            Input::Array(_, Holes::Preserve(hole)) | Input::Slice(_, _, Holes::Preserve(hole)) => {
                Some(hole)
            }
            _ => None,
        };
        self.iterate(input, |b, value, index, next, _| {
            let output = item(b, value, index, next)?;
            let element = match output {
                ArrayOutput::Item(value) => value.get_type(b.ctx),
                ArrayOutput::Items(array) => b.mir.array_element(b.ctx, array)?,
            };
            let allocation = ArrayNewOp::new(b.ctx, element, vec![]);
            insert_before_terminator(b.ctx, prepare, [allocation.get_operation()])?;
            let result = allocation.get_result(b.ctx);
            if let Some(hole) = missing {
                let present = b.mir.block;
                b.mir.switch_to(hole);
                let position = b.mir.array_length(b.ctx, result);
                b.mir
                    .emit(perry_mir::ArrayHoleOp::new(b.ctx, result, position), b.ctx);
                b.mir.jump(b.ctx, next);
                b.mir.switch_to(present);
            }
            output.append_to(&mut b.mir, b.ctx, result);
            Ok(result)
        })
    }
}
