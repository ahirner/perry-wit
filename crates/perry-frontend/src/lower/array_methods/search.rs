use super::*;

pub(crate) enum Search<'s> {
    Index(&'s Expr, Option<&'s Expr>, Direction),
    Includes(&'s Expr, Option<&'s Expr>),
    Find(&'s Expr, FindResult, Direction),
    Quantifier(&'s Expr, Quantifier),
}

enum Predicate<'s> {
    Equal(Value, bool),
    Callback(crate::lower::callable::Callback<'s>),
}

enum Outcome {
    Index,
    Item,
    Boolean(bool),
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(crate) fn bytes_every(
        &mut self,
        ctx: &mut Context,
        bytes: Value,
        callback: &'s Expr,
    ) -> Result<Value> {
        let callback = self.prepare_callback(ctx, callback)?;
        self.find_item(
            ctx,
            Input::Bytes(bytes),
            |b, ctx| Ok(b.boolean(ctx, true)),
            |b, ctx, item, index| {
                let value =
                    b.array_callback(ctx, callback, &Pair(index, item).callback_args(bytes))?;
                let truthy = b.truthy(ctx, value)?;
                Ok(b.not(ctx, truthy))
            },
            |b, ctx, _, _| Ok(b.boolean(ctx, false)),
        )
    }

    pub(crate) fn array_search(
        &mut self,
        ctx: &mut Context,
        array: Value,
        search: Search<'s>,
    ) -> Result<Value> {
        let array = self.defined(ctx, array)?;
        let element = self.array_element(ctx, array)?;
        let optional = crate::lower::coerce::admitting(ctx, element, perry_mir::Absence::Undefined);
        let (predicate, direction, holes, outcome, from) = match search {
            Search::Index(value, from, _) | Search::Includes(value, from) => {
                let includes = matches!(search, Search::Includes(..));
                let direction = match search {
                    Search::Index(_, _, direction) => direction,
                    _ => Direction::Forward,
                };
                let needle_type = if self.shapes.specialization.sparse_arrays {
                    optional
                } else {
                    element
                };
                let needle = self.expression_with(ctx, value, Some(needle_type))?;
                let needle = self.fit(ctx, needle, needle_type)?;
                let from = from
                    .map(|from| self.number_or(ctx, Some(from), 0.0))
                    .transpose()?;
                (
                    Predicate::Equal(needle, includes),
                    direction,
                    if includes { Holes::Dense } else { Holes::Skip },
                    if includes {
                        Outcome::Boolean(true)
                    } else {
                        Outcome::Index
                    },
                    from,
                )
            }
            Search::Find(callback, result, direction) => (
                Predicate::Callback(self.prepare_callback(ctx, callback)?),
                direction,
                Holes::Visit(optional),
                match result {
                    FindResult::Index => Outcome::Index,
                    FindResult::Value => Outcome::Item,
                },
                None,
            ),
            Search::Quantifier(callback, quantifier) => (
                Predicate::Callback(self.prepare_callback(ctx, callback)?),
                Direction::Forward,
                Holes::Skip,
                Outcome::Boolean(matches!(quantifier, Quantifier::Some)),
                None,
            ),
        };
        let zero = self.number(ctx, 0.0);
        let len = self.array_length(ctx, array);
        let (start, limit) = if let Some(from) = from {
            let from = self.resolve_relative_index(ctx, from, len)?;
            match direction {
                Direction::Forward => (
                    self.intrinsic(ctx, Intrinsic::MathMax, vec![from, zero]),
                    len,
                ),
                Direction::Reverse => {
                    let one = self.number(ctx, 1.0);
                    let count = self.binary(ctx, BinaryKind::Add, from, one);
                    let count = self.intrinsic(ctx, Intrinsic::MathMin, vec![count, len]);
                    (
                        zero,
                        self.intrinsic(ctx, Intrinsic::MathMax, vec![count, zero]),
                    )
                }
            }
        } else {
            (zero, len)
        };
        let miss = match outcome {
            Outcome::Index => self.number(ctx, -1.0),
            Outcome::Item => self.emit_value(UndefinedOp::with_type(ctx, optional), ctx),
            Outcome::Boolean(hit) => self.boolean(ctx, !hit),
        };
        let result_type = miss.get_type(ctx);
        self.find_item(
            ctx,
            Input::Slice(
                array,
                Span {
                    start,
                    limit,
                    direction,
                },
                holes,
            ),
            |_, _| Ok(miss),
            |b, ctx, item, current| {
                let matched = match predicate {
                    Predicate::Equal(needle, same_value_zero) => {
                        if same_value_zero {
                            b.same_value(
                                ctx,
                                item,
                                needle,
                                crate::lower::operators::Equality::SameValueZero,
                            )?
                        } else {
                            let item = b.fit(ctx, item, needle.get_type(ctx))?;
                            b.compare(ctx, CompareKind::Eq, item, needle)
                        }
                    }
                    Predicate::Callback(callback) => {
                        let value = b.array_callback(
                            ctx,
                            callback,
                            &Pair(current, item).callback_args(array),
                        )?;
                        b.truthy(ctx, value)?
                    }
                };
                Ok(if matches!(outcome, Outcome::Boolean(false)) {
                    b.not(ctx, matched)
                } else {
                    matched
                })
            },
            |b, ctx, item, current| {
                let value = match outcome {
                    Outcome::Index => current,
                    Outcome::Item => b.fit(ctx, item, result_type)?,
                    Outcome::Boolean(value) => b.boolean(ctx, value),
                };
                Ok(value)
            },
        )
    }
}
