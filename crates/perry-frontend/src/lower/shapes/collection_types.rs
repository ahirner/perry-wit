//! MIR records of `Map`, `Set`, their live views, dictionaries and pairs.
use super::*;
use crate::engine::types::{Collection, Layout, TyKind, TypeListId};
use crate::source::CollectionKind;
use perry_mir::BuiltinHome::{
    FinalizationRegistryPrototype, WeakMapPrototype, WeakRefPrototype, WeakSetPrototype,
};
use perry_mir::iteration::{IterableRecord, IteratorView, Yield};
use perry_mir::present_type;

#[derive(Clone, Copy)]
pub(in crate::lower) struct CollectionLayout {
    pub(in crate::lower) boxed: TypedHandle<RecordType>,
    pub(in crate::lower) entry: TypedHandle<RecordType>,
    pub(in crate::lower) fields: Yield<TypeHandle>,
}

impl CollectionLayout {
    pub(in crate::lower) fn of(ctx: &Context, ty: TypeHandle) -> Option<Self> {
        let boxed = perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))?;
        let collection = boxed.deref(ctx);
        let RecordKind::Iterable(IterableRecord::Collection(kind)) = collection.kind() else {
            return None;
        };
        let entries = perry_mir::typed::<ArrayType>(ctx, collection.field("_0")?.ty)?;
        let entry = perry_mir::typed::<RecordType>(ctx, entries.deref(ctx).element())?;
        let row = entry.deref(ctx);
        let key = row.field("_0")?.ty;
        let fields = match kind {
            CollectionKind::Map => Yield::Pair(key, row.field("_1")?.ty),
            CollectionKind::Set => Yield::Item(key),
        };
        Some(Self {
            boxed,
            entry,
            fields,
        })
    }
}

pub(in crate::lower) fn iterable_record(ctx: &Context, ty: TypeHandle) -> Option<IterableRecord> {
    let record = perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))?;
    match record.deref(ctx).kind() {
        RecordKind::Iterable(role) => Some(role),
        _ => None,
    }
}

pub(in crate::lower) fn dict_entry_types(
    ctx: &Context,
    ty: TypeHandle,
) -> Option<(TypeHandle, TypeHandle, TypedHandle<RecordType>)> {
    let array = perry_mir::typed::<ArrayType>(ctx, present_type(ctx, ty))?;
    let entry = perry_mir::typed::<RecordType>(ctx, array.deref(ctx).element())?;
    let row = entry.deref(ctx);
    if row.kind() != RecordKind::DictionaryEntry {
        return None;
    }
    Some((row.field("_0")?.ty, row.field("_1")?.ty, entry))
}

impl<T> Shapes<'_, T> {
    pub(in crate::lower) fn collection_type(
        &mut self,
        ctx: &Context,
        types: Yield<TypeHandle>,
    ) -> Result<CollectionLayout> {
        let live = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let number = FP64Type::get(ctx).into();
        let entry = match types {
            Yield::Pair(key, value) => {
                self.positional_record(ctx, RecordKind::Tuple, [key, value, live, number])?
            }
            Yield::Item(item) => {
                self.positional_record(ctx, RecordKind::Tuple, [item, live, number])?
            }
        };
        let entries = ArrayType::get(ctx, entry.into()).into();
        let boxed = self.positional_record(
            ctx,
            RecordKind::Iterable(IterableRecord::Collection(types.entry_kind())),
            [entries, number, number, number],
        )?;
        Ok(CollectionLayout {
            boxed,
            entry,
            fields: types,
        })
    }

    /// The `{ _0: index, _1: min_seq, _2: epoch }` cursor of a live iterator.
    pub(crate) fn cursor_tuple_type(&mut self, ctx: &Context) -> Result<TypedHandle<RecordType>> {
        let f64_ty: TypeHandle = FP64Type::get(ctx).into();
        self.positional_record(ctx, RecordKind::Tuple, [f64_ty; 3])
    }

    pub(in crate::lower) fn iterator_type(
        &mut self,
        ctx: &Context,
        source: TypeHandle,
        view: IteratorView,
    ) -> Result<TypedHandle<RecordType>> {
        let fields = match view {
            IteratorView::Array(_) => [FP64Type::get(ctx).into(), source],
            IteratorView::Collection(_) => [source, self.cursor_tuple_type(ctx)?.into()],
        };
        self.positional_record(
            ctx,
            RecordKind::Iterable(IterableRecord::Iterator(view)),
            fields,
        )
    }
}

impl Shapes<'_, Preparing<'_>> {
    pub(super) fn collection_carrier(
        &mut self,
        ctx: &Context,
        class: Collection,
        slots: TypeListId,
        visiting: &mut Vec<Ty>,
    ) -> Result<TypeHandle> {
        let arguments = self.types.source.ty_slice(slots).to_vec();
        let Some(record) = class.record() else {
            return match (class, &arguments[..]) {
                (Collection::Native(WeakMapPrototype | WeakSetPrototype), _) => {
                    Ok(perry_mir::WeakCollectionType::get(ctx).into())
                }
                (Collection::Native(WeakRefPrototype), [_]) => {
                    Ok(perry_mir::WeakRefType::get(ctx).into())
                }
                (Collection::Native(FinalizationRegistryPrototype), [_]) => {
                    Ok(perry_mir::FinalizationRegistryType::get(ctx).into())
                }
                _ if (TyKind::Layout(Layout::Collection { class, slots }))
                    .dynamic_view()
                    .is_some() =>
                {
                    Ok(perry_mir::JsonType::get(ctx).into())
                }
                _ => Err(self.unsupported_collection(ctx, class, arguments.len())),
            };
        };
        let mut carrier =
            |this: &mut Self, ty: Ty| this.project_type(ctx, ty, visiting).map(|b| b.carrier);
        let source = match record.view() {
            IteratorView::Array(_) => {
                let &[element] = &arguments[..] else {
                    perry_wit_diagnostics::bail_internal!(
                        "an array iterator holds one element type"
                    )
                };
                ArrayType::get(ctx, carrier(self, element)?).into()
            }
            IteratorView::Collection(view) => {
                let entry = (view.source().entry(&arguments))
                    .ok_or_else(|| self.unsupported_collection(ctx, class, arguments.len()))?;
                let entries = entry.try_map(|ty| carrier(self, ty))?;
                self.collection_type(ctx, entries)?.boxed.into()
            }
        };
        Ok(match record {
            IterableRecord::Iterator(view) => self.iterator_type(ctx, source, view)?.into(),
            IterableRecord::Collection(_) => source,
        })
    }

    fn unsupported_collection(
        &self,
        ctx: &Context,
        class: Collection,
        arguments: usize,
    ) -> Diagnostic {
        let name = match class {
            Collection::Unknown(name) => name.get(ctx),
            Collection::Native(home) => home.name(),
            Collection::Iterator(view) => view.name(),
            Collection::Iterable => "Iterable",
        };
        let needed = match name {
            "Map" | "Record" if arguments != 2 => "key and value type arguments",
            "Set" | "Array" | "ReadonlyArray" if arguments != 1 => "one element type argument",
            "WitInput" | "PromiseSettledResult" | "WeakRef" | "FinalizationRegistry"
                if arguments != 1 =>
            {
                "one type argument"
            }
            _ if arguments == 0 => return self.unsupported_name(name),
            _ => {
                return diag!(
                    codes::UNSUPPORTED_TYPE,
                    "unresolved generic type {name} is not supported yet"
                );
            }
        };
        diag!(codes::TYPE_MISMATCH, "{name} needs {needed}")
    }
}
