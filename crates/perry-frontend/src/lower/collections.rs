//! Lowering for `Map<K, V>`, `Set<T>`, `Record<K, V>`, `Object.*`, `Array.isArray`, and `in`.
//!
//! A `Map` or `Set` is a box record `{ _0: entries, _1: live count, _2: next_seq, _3: epoch }`.
//! Deletes tombstone entries, and live iterators track `(index, min_seq, epoch)` so clears and
//! compactions resynchronize cursor positions against monotonic entry sequence numbers.

use super::*;
use crate::lower::control_flow::Input;
pub(super) use crate::source::CollectionKind;
use perry_mir::RecordKind;
use perry_mir::iteration::Yield;
use shapes::{CollectionLayout, dict_entry_types, iterable_record};

mod keyed;
mod objects;
mod storage;

/// Stable tuple slots shared by collection construction and live iteration.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum StorageField {
    Key,
    MapValue,
    Live(CollectionKind),
    Sequence(CollectionKind),
    BoxEntries,
    BoxEpoch,
    ViewBox,
    ViewCursor,
    ArraySource,
    CursorIndex,
    CursorSequence,
    CursorEpoch,
}

impl StorageField {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Key | Self::BoxEntries | Self::ViewBox | Self::CursorIndex => "_0",
            Self::MapValue
            | Self::Live(CollectionKind::Set)
            | Self::ViewCursor
            | Self::ArraySource
            | Self::CursorSequence => "_1",
            Self::Sequence(CollectionKind::Set)
            | Self::Live(CollectionKind::Map)
            | Self::CursorEpoch => "_2",
            Self::Sequence(CollectionKind::Map) | Self::BoxEpoch => "_3",
        }
    }
}

use perry_mir::iteration::{IterableRecord, IteratorMethod, IteratorView};
impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn iterator_method(&mut self, receiver: Value, view: IteratorView) -> Result<Value> {
        let ty = receiver.get_type(self.ctx);
        let fields = match view {
            IteratorView::Collection(view)
                if iterable_record(self.ctx, ty)
                    == Some(IterableRecord::Collection(view.source())) =>
            {
                vec![receiver, self.new_collection_cursor(receiver)?]
            }
            IteratorView::Array(_)
                if kind(self.ctx, receiver)? == Kind::Array
                    && dict_entry_types(self.ctx, ty).is_none() =>
            {
                vec![self.mir.number(self.ctx, 0.0), receiver]
            }
            _ => {
                let source = self.box_json(receiver)?;
                let descriptor = self.mir.i32(self.ctx, u64::from(view.descriptor()));
                return Ok(self.intrinsic(Intrinsic::JsonIterNew, vec![source, descriptor]));
            }
        };
        let record = self.shapes.iterator_type(self.ctx, ty, view)?;
        Ok(self
            .mir
            .emit_value(AllocOp::new(self.ctx, record, fields), self.ctx))
    }
}
