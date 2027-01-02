//! Live collection storage: boxes, views, cursors and live iteration.

use super::StorageField as Field;
use super::*;
use crate::lower::control_flow::Holes;

impl<'s> FunctionBuilder<'s, '_> {
    pub(in crate::lower) fn open_cursor(
        &mut self,
        value: Value,
        record: IterableRecord,
    ) -> Result<LiveCursor> {
        let (source, cursor) = match record {
            IterableRecord::Collection(_) => (value, self.new_collection_cursor(value)?),
            IterableRecord::Iterator(IteratorView::Array(_)) => {
                (self.storage_field(value, Field::ArraySource)?, value)
            }
            IterableRecord::Iterator(IteratorView::Collection(_)) => (
                self.storage_field(value, Field::ViewBox)?,
                self.storage_field(value, Field::ViewCursor)?,
            ),
        };
        Ok(LiveCursor {
            cursor,
            source,
            record,
        })
    }

    pub(in crate::lower) fn cursor_bounds(&mut self, live: LiveCursor) -> Result<(Value, Value)> {
        let (position, entries) = match live.record.view() {
            IteratorView::Array(_) => (
                self.storage_field(live.cursor, Field::CursorIndex)?,
                live.source,
            ),
            IteratorView::Collection(view) => (
                self.sync_collection_cursor(live.source, live.cursor, view.source())?,
                self.storage_field(live.source, Field::BoxEntries)?,
            ),
        };
        Ok((position, self.mir.array_length(self.ctx, entries)))
    }

    pub(in crate::lower) fn exhaust_cursor(&mut self, live: LiveCursor) {
        let inf = self.mir.number(self.ctx, f64::INFINITY);
        self.set_storage_field(live.cursor, Field::CursorIndex, inf);
        if matches!(live.record.view(), IteratorView::Collection(_)) {
            self.set_storage_field(live.cursor, Field::CursorSequence, inf);
        }
    }

    pub(in crate::lower) fn advance_cursor(
        &mut self,
        live: LiveCursor,
        index: Value,
        next: Ptr<BasicBlock>,
    ) -> Result<Yield<Value>> {
        let one = self.mir.number(self.ctx, 1.0);
        let advanced = self.mir.binary(self.ctx, BinaryKind::Add, index, one);
        self.set_storage_field(live.cursor, Field::CursorIndex, advanced);
        let view = match live.record.view() {
            IteratorView::Array(IteratorMethod::Keys) => return Ok(Yield::Item(index)),
            IteratorView::Array(method) => {
                let value = self.array_value(live.source, index)?;
                return Ok(method.project([index, value]));
            }
            IteratorView::Collection(view) => view,
        };
        let kind = view.source();
        let entries = self.storage_field(live.source, Field::BoxEntries)?;
        let entry = self.element_at(entries, index)?;
        let seq = self.storage_field(entry, Field::Sequence(kind))?;
        let next_seq = self.mir.binary(self.ctx, BinaryKind::Add, seq, one);
        let epoch = self.storage_field(live.source, Field::BoxEpoch)?;
        self.set_storage_field(live.cursor, Field::CursorSequence, next_seq);
        self.set_storage_field(live.cursor, Field::CursorEpoch, epoch);
        let live = self.storage_field(entry, Field::Live(kind))?;
        let visit = self.mir.new_block(self.ctx, "loop_live");
        self.mir.branch(self.ctx, live, visit, next);
        self.mir.switch_to(visit);
        view.project([Field::Key, Field::MapValue])
            .try_map(|field| self.storage_field(entry, field))
    }

    pub(super) fn storage_field(&mut self, record: Value, field: Field) -> Result<Value> {
        let op = FieldGetOp::new(self.ctx, record, field.name().to_owned()).to_diag(self.ctx)?;
        Ok(self.mir.emit_value(op, self.ctx))
    }

    pub(super) fn set_storage_field(&mut self, record: Value, field: Field, value: Value) {
        self.mir.emit_unchecked(
            FieldSetOp::new(self.ctx, record, field.name().to_owned(), value),
            self.ctx,
        );
    }

    pub(in crate::lower) fn alloc_collection_box(&mut self, layout: CollectionLayout) -> Value {
        let entries = self.mir.emit_value(
            ArrayNewOp::new(self.ctx, layout.entry.into(), vec![]),
            self.ctx,
        );
        let zero = self.mir.number(self.ctx, 0.0);
        self.mir.emit_value(
            AllocOp::new(self.ctx, layout.boxed, vec![entries, zero, zero, zero]),
            self.ctx,
        )
    }

    pub(in crate::lower) fn pair(
        &mut self,
        fields: [Value; 2],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let expected = expected.map(|ty| present_type(self.ctx, ty));
        let list = expected.and_then(|ty| match perry_mir::typed::<ArrayType>(self.ctx, ty) {
            Some(array) => Some(array.deref(self.ctx).element()),
            None => ty.deref(self.ctx).is::<JsonType>().then_some(ty),
        });
        if let Some(element) = list {
            let items = self.fit_all(fields, [element; 2])?;
            return Ok(self
                .mir
                .emit_value(ArrayNewOp::new(self.ctx, element, items), self.ctx));
        }
        let record = expected.and_then(|ty| perry_mir::typed::<RecordType>(self.ctx, ty));
        let slots = record.and_then(|record| {
            let record = record.deref(self.ctx);
            Some([record.field("_0")?.ty, record.field("_1")?.ty])
        });
        let slots = slots.unwrap_or_else(|| fields.map(|field| field.get_type(self.ctx)));
        let tuple = (self.shapes).positional_record(self.ctx, RecordKind::Tuple, slots)?;
        let fields = self.fit_all(fields, slots)?;
        Ok(self
            .mir
            .emit_value(AllocOp::new(self.ctx, tuple, fields), self.ctx))
    }

    fn fit_all(&mut self, values: [Value; 2], types: [TypeHandle; 2]) -> Result<Vec<Value>> {
        (values.into_iter().zip(types))
            .map(|(value, ty)| self.fit(value, ty))
            .collect()
    }

    pub(super) fn new_collection_cursor(&mut self, box_val: Value) -> Result<Value> {
        let zero = self.mir.number(self.ctx, 0.0);
        let epoch = self.storage_field(box_val, Field::BoxEpoch)?;
        let cursor_rec = self.shapes.cursor_tuple_type(self.ctx)?;
        Ok(self.mir.emit_value(
            AllocOp::new(self.ctx, cursor_rec, vec![zero, zero, epoch]),
            self.ctx,
        ))
    }

    fn sync_collection_cursor(
        &mut self,
        box_val: Value,
        cursor: Value,
        kind: CollectionKind,
    ) -> Result<Value> {
        let idx = self.storage_field(cursor, Field::CursorIndex)?;
        let inf = self.mir.number(self.ctx, f64::INFINITY);
        let active = self.mir.compare(self.ctx, CompareKind::Lt, idx, inf);
        let active_bb = self.mir.new_block(self.ctx, "sync_cursor_active");
        let resync_bb = self.mir.new_block(self.ctx, "sync_cursor_resync");
        let done_bb = self.mir.new_block(self.ctx, "sync_cursor_done");
        self.mir.branch(self.ctx, active, active_bb, done_bb);

        self.mir.switch_to(active_bb);
        let cur_epoch = self.storage_field(cursor, Field::CursorEpoch)?;
        let box_epoch = self.storage_field(box_val, Field::BoxEpoch)?;
        let same_epoch = self
            .mir
            .compare(self.ctx, CompareKind::Eq, cur_epoch, box_epoch);
        self.mir.branch(self.ctx, same_epoch, done_bb, resync_bb);

        self.mir.switch_to(resync_bb);
        let min_seq = self.storage_field(cursor, Field::CursorSequence)?;
        let entries = self.storage_field(box_val, Field::BoxEntries)?;
        let len = self.mir.array_length(self.ctx, entries);
        let new_idx = self.find_item(
            Input::Array(entries, Holes::Skip),
            |_| Ok(len),
            |b, entry, _| {
                let seq = b.storage_field(entry, Field::Sequence(kind))?;
                Ok(b.mir.compare(b.ctx, CompareKind::Ge, seq, min_seq))
            },
            |_, _, index| Ok(index),
        )?;
        self.set_storage_field(cursor, Field::CursorIndex, new_idx);
        self.set_storage_field(cursor, Field::CursorEpoch, box_epoch);
        self.mir.jump(self.ctx, done_bb);

        self.mir.switch_to(done_bb);
        self.storage_field(cursor, Field::CursorIndex)
    }
}
