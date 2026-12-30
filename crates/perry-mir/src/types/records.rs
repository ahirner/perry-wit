use super::{Context, Fields, Identifier, RecordKind, RecordType, Result, TypeHandle, TypedHandle};
use pliron::utils::table::HMap;

/// Nominal identities and canonical structural carriers in one compilation.
#[derive(Default)]
pub struct RecordLayouts {
    records: HMap<(RecordKind, Fields), TypedHandle<RecordType>>,
    next_record: usize,
}

impl RecordLayouts {
    pub fn fresh(
        &mut self,
        ctx: &Context,
        kind: RecordKind,
        fields: Option<Fields>,
    ) -> Result<TypedHandle<RecordType>> {
        loop {
            self.next_record += 1;
            let id = self.next_record;
            let name = Identifier::try_from(format!("shape_{id}"))?;
            let record = RecordType::get_kind(ctx, name.clone(), None, kind)?;
            if record.deref(ctx).fields().is_ok() {
                continue;
            }
            return match fields {
                Some(fields) => RecordType::get_kind(ctx, name, Some(fields), kind),
                None => Ok(record),
            };
        }
    }

    /// Reuse a carrier layout; distinct source identities may have the same representation.
    pub fn structural(
        &mut self,
        ctx: &Context,
        kind: RecordKind,
        mut fields: Vec<(String, TypeHandle)>,
    ) -> Result<TypedHandle<RecordType>> {
        if kind == RecordKind::Object {
            fields.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        let key = (kind, Fields::from(fields));
        if let Some(record) = self.records.get(&key) {
            return Ok(*record);
        }
        let record = self.fresh(ctx, kind, Some(key.1.clone()))?;
        self.records.insert(key, record);
        Ok(record)
    }
}

pub fn collection_type(
    ctx: &Context,
    kind: crate::iteration::CollectionKind,
    types: &crate::RegisterTypes,
) -> Result<TypedHandle<RecordType>> {
    use crate::iteration::{CollectionKind, IterableRecord};
    let row = |role: &str, shape, fields: &[TypeHandle]| {
        let name = Identifier::try_from(format!("perry_{}_{role}", kind.name()))?;
        let fields = fields
            .iter()
            .enumerate()
            .map(|(i, &t)| (format!("_{i}"), t))
            .collect::<Vec<_>>();
        RecordType::get_kind(ctx, name, Some(fields.into()), shape)
    };
    let entry = [types.dynamic, types.dynamic, types.boolean, types.number];
    let offset = usize::from(kind == CollectionKind::Set);
    let value = row("entry", RecordKind::Tuple, &entry[offset..])?;
    let entries = super::ArrayType::get(ctx, value.into()).into();
    row(
        "storage",
        RecordKind::Iterable(IterableRecord::Collection(kind)),
        &[entries, types.number, types.number, types.number],
    )
}
