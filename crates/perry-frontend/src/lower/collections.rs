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

mod keyed;
mod objects;
mod storage;
pub(super) use storage::LiveCursor;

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
#[derive(Clone, Copy)]
pub(super) struct CollectionLayout {
    pub(super) boxed: TypedHandle<RecordType>,
    pub(super) entry: TypedHandle<RecordType>,
    pub(super) fields: Yield<TypeHandle>,
}

pub(super) fn iterable_record(ctx: &Context, ty: TypeHandle) -> Option<IterableRecord> {
    let record = perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))?;
    match record.deref(ctx).kind() {
        RecordKind::Iterable(role) => Some(role),
        _ => None,
    }
}

impl<T> Shapes<'_, T> {
    pub(super) fn collection_box(&self, ctx: &Context, ty: TypeHandle) -> Option<CollectionLayout> {
        let boxed = perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))?;
        let RecordKind::Iterable(IterableRecord::Collection(kind)) = boxed.deref(ctx).kind() else {
            return None;
        };
        let entries = perry_mir::typed::<ArrayType>(ctx, boxed.deref(ctx).field("_0")?.1)?;
        let entry = perry_mir::typed::<RecordType>(ctx, entries.deref(ctx).element())?;
        let key = entry.deref(ctx).field("_0")?.1;
        let fields = match kind {
            CollectionKind::Map => Yield::Pair(key, entry.deref(ctx).field("_1")?.1),
            CollectionKind::Set => Yield::Item(key),
        };
        Some(CollectionLayout {
            boxed,
            entry,
            fields,
        })
    }

    pub(super) fn boxed_collection(
        &self,
        ctx: &Context,
        ty: TypeHandle,
        kind: CollectionKind,
    ) -> Option<CollectionLayout> {
        self.collection_box(ctx, ty)
            .filter(|layout| layout.fields.entry_kind() == kind)
    }
}

pub(super) fn dict_entry_types(
    ctx: &Context,
    ty: TypeHandle,
) -> Option<(TypeHandle, TypeHandle, TypedHandle<RecordType>)> {
    let array = perry_mir::typed::<ArrayType>(ctx, present_type(ctx, ty))?;
    let entry = perry_mir::typed::<RecordType>(ctx, array.deref(ctx).element())?;
    let row = entry.deref(ctx);
    if row.kind() != RecordKind::DictionaryEntry {
        return None;
    }
    Some((row.field("_0")?.1, row.field("_1")?.1, entry))
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn yield_value(&mut self, ctx: &mut Context, item: Yield<Value>) -> Result<Value> {
        item.materialize(Ok, |[key, value]| self.pair(ctx, key, value))
    }

    pub(super) fn iterator_method(
        &mut self,
        ctx: &mut Context,
        receiver: Value,
        view: IteratorView,
    ) -> Result<Value> {
        let ty = receiver.get_type(ctx);
        let fields = match view {
            IteratorView::Collection(view)
                if iterable_record(ctx, ty) == Some(IterableRecord::Collection(view.source())) =>
            {
                vec![receiver, self.new_collection_cursor(ctx, receiver)?]
            }
            IteratorView::Array(_)
                if kind(ctx, receiver)? == Kind::Array && dict_entry_types(ctx, ty).is_none() =>
            {
                vec![self.number(ctx, 0.0), receiver]
            }
            _ => {
                let source = self.box_json(ctx, receiver)?;
                let descriptor = self.i32(ctx, u64::from(view.descriptor()));
                return Ok(self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![source, descriptor]));
            }
        };
        let record = self.shapes.iterator_type(ctx, ty, view)?;
        Ok(self.emit_value(AllocOp::new(ctx, record, fields), ctx))
    }
}
