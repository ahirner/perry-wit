//! MIR records of `Map`, `Set`, their live views, dictionaries and pairs.
use super::*;
use crate::lower::collections::{CollectionKind, CollectionLayout};
use perry_mir::iteration::{IterableRecord, IteratorView, Yield};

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
    pub(super) fn builtin_generic(
        &mut self,
        ctx: &Context,
        name: &str,
        args: crate::engine::types::TypeListId,
        visiting: &mut Vec<crate::engine::types::LocId>,
    ) -> Result<Option<TypeHandle>> {
        let arguments = self.types.source.ty_slice(args);
        let mut carrier =
            |this: &mut Self, ty: Ty| this.project_type(ctx, ty, visiting).map(|b| b.carrier);
        if let Some(record) = IterableRecord::from_type_name(name) {
            let source = match record.view() {
                IteratorView::Array(_) => {
                    let &[element] = arguments else {
                        return Ok(None);
                    };
                    ArrayType::get(ctx, carrier(self, element)?).into()
                }
                IteratorView::Collection(view) => {
                    let collection = view.source();
                    let entry = collection.entry(arguments).ok_or_else(|| {
                        let needed = match collection {
                            CollectionKind::Map => "key and value type arguments",
                            CollectionKind::Set => "one element type argument",
                        };
                        diag!(codes::TYPE_MISMATCH, "{name} needs {needed}")
                    })?;
                    let entries = entry.try_map(|ty| carrier(self, ty))?;
                    self.collection_type(ctx, entries)?.boxed.into()
                }
            };
            return Ok(Some(match record {
                IterableRecord::Iterator(view) => self.iterator_type(ctx, source, view)?.into(),
                IterableRecord::Collection(_) => source,
            }));
        }
        Ok(Some(match (name, arguments) {
            ("Iterable", _) => perry_mir::JsonType::get(ctx).into(),
            (name, _) if crate::engine::builtins::GeneratorKind::from_name(name).is_some() => {
                perry_mir::JsonType::get(ctx).into()
            }
            ("ReadableStream", &[arg]) if matches!(self.types.source.kind(arg), TyKind::Named(id) if id.get(ctx) == "Uint8Array") => {
                perry_mir::ReadableType::get(ctx).into()
            }
            ("WitInput", &[arg]) => {
                let view = View {
                    input: true,
                    ..self.types.view
                };
                self.project_view(ctx, arg, visiting, view)?.carrier
            }
            ("PromiseSettledResult", &[_]) => perry_mir::JsonType::get(ctx).into(),
            ("WeakRef", &[_]) => perry_mir::WeakRefType::get(ctx).into(),
            ("ReadonlyArray" | "Array", &[arg]) => ArrayType::get(ctx, carrier(self, arg)?).into(),
            ("Readonly", &[arg]) => carrier(self, arg)?,
            ("Record", &[key, _]) if self.types.source.widened(key) != Ty::STRING => {
                perry_mir::JsonType::get(ctx).into()
            }
            ("Record", &[key, value]) => {
                let key = carrier(self, key)?;
                let value = carrier(self, value)?;
                let entry =
                    self.positional_record(ctx, RecordKind::DictionaryEntry, [key, value])?;
                ArrayType::get(ctx, entry.into()).into()
            }
            ("Record", _) => bail_diag!(
                codes::TYPE_MISMATCH,
                "{name} needs key and value type arguments"
            ),
            ("WitInput" | "PromiseSettledResult" | "WeakRef", _) => {
                bail_diag!(codes::TYPE_MISMATCH, "{name} needs one type argument")
            }
            ("ReadonlyArray" | "Array", _) => bail_diag!(
                codes::TYPE_MISMATCH,
                "{name} needs one element type argument"
            ),
            _ => return Ok(None),
        }))
    }
}
