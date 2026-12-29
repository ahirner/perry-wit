//! Live collection storage: boxes, views, cursors and live iteration.

use super::StorageField as Field;
use super::*;
use crate::lower::control_flow::Holes;

#[derive(Clone, Copy)]
pub(in crate::lower) struct LiveCursor {
    cursor: Value,
    source: Value,
    record: IterableRecord,
}

impl LiveCursor {
    pub(in crate::lower) fn open(
        b: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        value: Value,
        record: IterableRecord,
    ) -> Result<Self> {
        let (source, cursor) = match record {
            IterableRecord::Collection(_) => (value, b.new_collection_cursor(ctx, value)?),
            IterableRecord::Iterator(IteratorView::Array(_)) => {
                (b.storage_field(ctx, value, Field::ArraySource)?, value)
            }
            IterableRecord::Iterator(IteratorView::Collection(_)) => (
                b.storage_field(ctx, value, Field::ViewBox)?,
                b.storage_field(ctx, value, Field::ViewCursor)?,
            ),
        };
        Ok(Self {
            cursor,
            source,
            record,
        })
    }

    pub(in crate::lower) fn bounds(
        self,
        b: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
    ) -> Result<(Value, Value)> {
        let (position, entries) = match self.record.view() {
            IteratorView::Array(_) => (
                b.storage_field(ctx, self.cursor, Field::CursorIndex)?,
                self.source,
            ),
            IteratorView::Collection(view) => (
                b.sync_collection_cursor(ctx, self.source, self.cursor, view.source())?,
                b.storage_field(ctx, self.source, Field::BoxEntries)?,
            ),
        };
        Ok((position, b.array_length(ctx, entries)))
    }

    pub(in crate::lower) fn shared(self) -> bool {
        matches!(self.record, IterableRecord::Iterator(_))
    }

    pub(in crate::lower) fn exhaust(self, b: &mut FunctionBuilder<'_, '_>, ctx: &mut Context) {
        let inf = b.number(ctx, f64::INFINITY);
        b.set_storage_field(ctx, self.cursor, Field::CursorIndex, inf);
        if matches!(self.record.view(), IteratorView::Collection(_)) {
            b.set_storage_field(ctx, self.cursor, Field::CursorSequence, inf);
        }
    }

    pub(in crate::lower) fn advance(
        self,
        b: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        index: Value,
        next: Ptr<BasicBlock>,
    ) -> Result<Yield<Value>> {
        let one = b.number(ctx, 1.0);
        let advanced = b.binary(ctx, BinaryKind::Add, index, one);
        b.set_storage_field(ctx, self.cursor, Field::CursorIndex, advanced);
        let view = match self.record.view() {
            IteratorView::Array(IteratorMethod::Keys) => return Ok(Yield::Item(index)),
            IteratorView::Array(method) => {
                let value = b.array_value(ctx, self.source, index)?;
                return Ok(method.project([index, value]));
            }
            IteratorView::Collection(view) => view,
        };
        let kind = view.source();
        let entries = b.storage_field(ctx, self.source, Field::BoxEntries)?;
        let entry = b.element_at(ctx, entries, index)?;
        let seq = b.storage_field(ctx, entry, Field::Sequence(kind))?;
        let next_seq = b.binary(ctx, BinaryKind::Add, seq, one);
        let epoch = b.storage_field(ctx, self.source, Field::BoxEpoch)?;
        b.set_storage_field(ctx, self.cursor, Field::CursorSequence, next_seq);
        b.set_storage_field(ctx, self.cursor, Field::CursorEpoch, epoch);
        let live = b.storage_field(ctx, entry, Field::Live(kind))?;
        let visit = b.new_block(ctx, "loop_live");
        b.branch(ctx, live, visit, next);
        b.switch_to(visit);
        view.project([Field::Key, Field::MapValue])
            .try_map(|field| b.storage_field(ctx, entry, field))
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn storage_field(
        &mut self,
        ctx: &mut Context,
        record: Value,
        field: Field,
    ) -> Result<Value> {
        let op = FieldGetOp::new(ctx, record, field.name().to_owned()).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }

    pub(super) fn set_storage_field(
        &mut self,
        ctx: &mut Context,
        record: Value,
        field: Field,
        value: Value,
    ) {
        self.emit_unchecked(
            FieldSetOp::new(ctx, record, field.name().to_owned(), value),
            ctx,
        );
    }

    pub(in crate::lower) fn alloc_collection_box(
        &mut self,
        ctx: &mut Context,
        layout: CollectionLayout,
    ) -> Value {
        let entries = self.emit_value(ArrayNewOp::new(ctx, layout.entry.into(), vec![]), ctx);
        let zero = self.number(ctx, 0.0);
        self.emit_value(
            AllocOp::new(ctx, layout.boxed, vec![entries, zero, zero, zero]),
            ctx,
        )
    }

    pub(in crate::lower) fn pair(
        &mut self,
        ctx: &mut Context,
        fields: [Value; 2],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let expected = expected.map(|ty| present_type(ctx, ty));
        let list = expected.and_then(|ty| match perry_mir::typed::<ArrayType>(ctx, ty) {
            Some(array) => Some(array.deref(ctx).element()),
            None => ty.deref(ctx).is::<JsonType>().then_some(ty),
        });
        if let Some(element) = list {
            let items = self.fit_all(ctx, fields, [element; 2])?;
            return Ok(self.emit_value(ArrayNewOp::new(ctx, element, items), ctx));
        }
        let record = expected.and_then(|ty| perry_mir::typed::<RecordType>(ctx, ty));
        let slots = record.and_then(|record| {
            let record = record.deref(ctx);
            Some([record.field("_0")?.1, record.field("_1")?.1])
        });
        let slots = slots.unwrap_or_else(|| fields.map(|field| field.get_type(ctx)));
        let tuple = (self.shapes).positional_record(ctx, RecordKind::Tuple, slots)?;
        let fields = self.fit_all(ctx, fields, slots)?;
        Ok(self.emit_value(AllocOp::new(ctx, tuple, fields), ctx))
    }

    fn fit_all(
        &mut self,
        ctx: &mut Context,
        values: [Value; 2],
        types: [TypeHandle; 2],
    ) -> Result<Vec<Value>> {
        (values.into_iter().zip(types))
            .map(|(value, ty)| self.fit(ctx, value, ty))
            .collect()
    }

    pub(super) fn new_collection_cursor(
        &mut self,
        ctx: &mut Context,
        box_val: Value,
    ) -> Result<Value> {
        let zero = self.number(ctx, 0.0);
        let epoch = self.storage_field(ctx, box_val, Field::BoxEpoch)?;
        let cursor_rec = self.shapes.cursor_tuple_type(ctx)?;
        Ok(self.emit_value(AllocOp::new(ctx, cursor_rec, vec![zero, zero, epoch]), ctx))
    }

    fn sync_collection_cursor(
        &mut self,
        ctx: &mut Context,
        box_val: Value,
        cursor: Value,
        kind: CollectionKind,
    ) -> Result<Value> {
        let idx = self.storage_field(ctx, cursor, Field::CursorIndex)?;
        let inf = self.number(ctx, f64::INFINITY);
        let active = self.compare(ctx, CompareKind::Lt, idx, inf);
        let active_bb = self.new_block(ctx, "sync_cursor_active");
        let resync_bb = self.new_block(ctx, "sync_cursor_resync");
        let done_bb = self.new_block(ctx, "sync_cursor_done");
        self.branch(ctx, active, active_bb, done_bb);

        self.switch_to(active_bb);
        let cur_epoch = self.storage_field(ctx, cursor, Field::CursorEpoch)?;
        let box_epoch = self.storage_field(ctx, box_val, Field::BoxEpoch)?;
        let same_epoch = self.compare(ctx, CompareKind::Eq, cur_epoch, box_epoch);
        self.branch(ctx, same_epoch, done_bb, resync_bb);

        self.switch_to(resync_bb);
        let min_seq = self.storage_field(ctx, cursor, Field::CursorSequence)?;
        let entries = self.storage_field(ctx, box_val, Field::BoxEntries)?;
        let len = self.array_length(ctx, entries);
        let new_idx = self.find_item(
            ctx,
            Input::Array(entries, Holes::Skip),
            |_, _| Ok(len),
            |b, ctx, entry, _| {
                let seq = b.storage_field(ctx, entry, Field::Sequence(kind))?;
                Ok(b.compare(ctx, CompareKind::Ge, seq, min_seq))
            },
            |_, _, _, index| Ok(index),
        )?;
        self.set_storage_field(ctx, cursor, Field::CursorIndex, new_idx);
        self.set_storage_field(ctx, cursor, Field::CursorEpoch, box_epoch);
        self.jump(ctx, done_bb);

        self.switch_to(done_bb);
        self.storage_field(ctx, cursor, Field::CursorIndex)
    }
}
