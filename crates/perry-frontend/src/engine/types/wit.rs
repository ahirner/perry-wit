//! Source-level inference types of resolved WIT values.
use super::*;
use perry_contract::{
    names::canonical_type,
    types::{Contract, Scalar, project},
};
use perry_input::wit::WitValue;

impl TypeTable {
    pub(crate) fn wit_type(&mut self, ctx: &Context, value: WitValue<'_>) -> Ty {
        let value = value.canonical();
        let key = (std::ptr::from_ref(value.resolve), value.ty);
        if let Some(&ty) = self.wit_shapes.get(&key) {
            return ty;
        }
        let contract = project(value.resolve, value.ty, |&ty| {
            self.wit_type(ctx, WitValue { ty, ..value })
        });
        let case = |table: &mut Self, name, ty, payload, value: Option<Ty>| {
            let tag = table.property(name, ty, false);
            match value {
                None => table.object(&[tag], None),
                Some(ty) => {
                    let val = table.property(payload, ty, false);
                    table.object(&[tag, val], None)
                }
            }
        };
        let ty = match contract {
            Contract::Alias(ty) => ty,
            Contract::Scalar(Scalar::Bool) => Ty::BOOLEAN,
            Contract::Scalar(Scalar::F32 | Scalar::F64) => Ty::NUMBER,
            Contract::Scalar(Scalar::Integer(domain)) => Ty::integer_value(domain),
            Contract::String | Contract::Char => Ty::STRING,
            Contract::ErrorContext => Ty::OPEN,
            Contract::Resource { id, .. } => {
                let id = canonical_type(value.resolve, id);
                self.intern_kind(TyKind::WitCarrier(
                    perry_mir::ResourceType::get(ctx, id.index() as u32).into(),
                ))
            }
            Contract::Bytes => {
                self.intern_kind(TyKind::WitCarrier(perry_mir::BytesType::get(ctx).into()))
            }
            Contract::ByteStream => {
                self.intern_kind(TyKind::WitCarrier(perry_mir::ReadableType::get(ctx).into()))
            }
            Contract::Future(item) => {
                let reason = self.named(ctx, "Error");
                self.promise_rejecting(item.unwrap_or(Ty::VOID), reason)
            }
            Contract::List(item) => self.array(item),
            Contract::Option(item) => self.wit_option(item),
            Contract::Tuple(items) => self.tuple(&items),
            Contract::Record(fields) => {
                let props = fields
                    .iter()
                    .map(|(name, ty)| self.wit_field(name, *ty, false))
                    .collect::<Vec<_>>();
                self.object(&props, None)
            }
            Contract::Flags(flags) => {
                let fields: Vec<_> = flags
                    .flags
                    .iter()
                    .map(|flag| self.wit_field(&flag.name, Ty::BOOLEAN, true))
                    .collect();
                self.object(&fields, None)
            }
            Contract::Enum(tags) => {
                let tags: Vec<_> = tags
                    .cases
                    .iter()
                    .map(|case| self.literal(ctx, &case.name))
                    .collect();
                self.union(&tags)
            }
            Contract::Variant(_, cases) => {
                let cases: Vec<_> = cases
                    .into_iter()
                    .map(|(tag, value)| {
                        let tag = self.literal(ctx, tag);
                        case(self, "tag", tag, "val", value)
                    })
                    .collect();
                self.union(&cases)
            }
            Contract::Result { ok, err } => {
                use perry_mir::{RESULT_PAYLOADS, RESULT_TAG};
                let [value, error] = RESULT_PAYLOADS;
                let cases =
                    [(true, value, ok), (false, error, err)].map(|(success, name, payload)| {
                        let tag = self.boolean_literal(success);
                        case(self, RESULT_TAG, tag, name, payload)
                    });
                self.union(&cases)
            }
            Contract::Unsupported(_) => Ty::OPEN,
        };
        self.wit_shapes.insert(key, ty);
        ty
    }
}
