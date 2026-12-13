//! Lowering for `Map<K, V>`, `Set<T>`, `Record<K, V>`, `Object.*`, `Array.isArray`, and `in`.
//!
//! A `Map` or `Set` is a box record `{ _0: entries, _1: live count, _2: next_seq, _3: epoch }`.
//! Deletes tombstone entries, and live iterators track `(index, min_seq, epoch)` so clears and
//! compactions resynchronize cursor positions against monotonic entry sequence numbers.

use super::*;
use crate::collections::Yield;
use crate::lower::control_flow::Input;
pub(super) use crate::source::CollectionKind;
use perry_mir::RecordKind;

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
            | Self::CursorSequence => "_1",
            Self::Sequence(CollectionKind::Set)
            | Self::Live(CollectionKind::Map)
            | Self::CursorEpoch => "_2",
            Self::Sequence(CollectionKind::Map) | Self::BoxEpoch => "_3",
        }
    }
}

impl CollectionKind {
    /// The collection's box record role.
    pub(super) fn box_kind(self) -> RecordKind {
        match self {
            Self::Map => RecordKind::Map,
            Self::Set => RecordKind::Set,
        }
    }
}

pub(super) use crate::collections::{CollectionViewKind, IteratorMethod};
impl CollectionViewKind {
    pub(super) fn fields(self) -> Yield<StorageField> {
        self.project([StorageField::Key, StorageField::MapValue])
    }
}

#[derive(Clone, Copy)]
pub(super) struct CollectionLayout {
    pub(super) view: CollectionViewKind,
    pub(super) boxed: TypedHandle<RecordType>,
    pub(super) entry: TypedHandle<RecordType>,
    pub(super) fields: [TypeHandle; 2],
}

pub(super) fn array_view(ctx: &Context, ty: TypeHandle) -> Option<IteratorMethod> {
    let record = perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))?;
    IteratorMethod::from_array_name(record.deref(ctx).kind().name())
}

impl<T> Shapes<'_, T> {
    pub(super) fn iterable_record(&self, ctx: &Context, ty: TypeHandle) -> bool {
        array_view(ctx, ty).is_some() || self.collection(ctx, ty).is_some()
    }

    pub(super) fn collection(&self, ctx: &Context, ty: TypeHandle) -> Option<CollectionLayout> {
        let record = perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))?;
        let field =
            |record: TypedHandle<RecordType>, name| record.deref(ctx).field(name).map(|(_, ty)| ty);
        let (view, boxed) = match record.deref(ctx).kind() {
            RecordKind::Map => (CollectionKind::Map.default_view(), record),
            RecordKind::Set => (CollectionKind::Set.default_view(), record),
            kind => (
                CollectionViewKind::from_record(kind)?,
                perry_mir::typed(ctx, field(record, "_0")?)?,
            ),
        };
        let entries = perry_mir::typed::<ArrayType>(ctx, field(boxed, "_0")?)?;
        let entry = perry_mir::typed(ctx, entries.deref(ctx).element())?;
        let key = field(entry, "_0")?;
        let value = match view.source() {
            CollectionKind::Map => field(entry, "_1")?,
            CollectionKind::Set => key,
        };
        Some(CollectionLayout {
            view,
            boxed,
            entry,
            fields: [key, value],
        })
    }

    pub(super) fn collection_box(&self, ctx: &Context, ty: TypeHandle) -> Option<CollectionLayout> {
        self.collection(ctx, ty)
            .filter(|layout| TypeHandle::from(layout.boxed) == present_type(ctx, ty))
    }

    pub(super) fn boxed_collection(
        &self,
        ctx: &Context,
        ty: TypeHandle,
        kind: CollectionKind,
    ) -> Option<CollectionLayout> {
        self.collection_box(ctx, ty)
            .filter(|layout| layout.view.source() == kind)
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

impl Yield<Value> {
    pub(super) fn into_value(self, b: &mut FunctionBuilder, ctx: &mut Context) -> Result<Value> {
        self.materialize(Ok, |[key, value]| b.pair(ctx, key, value))
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn iterator_method(
        &mut self,
        ctx: &mut Context,
        receiver: Value,
        method: IteratorMethod,
    ) -> Result<Value> {
        let ty = receiver.get_type(ctx);
        ensure_unsupported!(
            dict_entry_types(ctx, ty).is_none(),
            "dictionary values have no iterator method"
        );
        if let Some(layout) = self.shapes.collection_box(ctx, ty) {
            let kind = layout.view.source();
            return self.alloc_collection_view(ctx, receiver, layout, method.view(kind));
        }
        let index = self.number(ctx, 0.0);
        let record =
            self.shapes
                .positional_record(ctx, method.array_kind(), [index.get_type(ctx), ty])?;
        Ok(self.emit_value(AllocOp::new(ctx, record, vec![index, receiver]), ctx))
    }
}
