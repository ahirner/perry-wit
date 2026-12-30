//! Source-level inference types of resolved WIT values.
use super::*;
use perry_contract::{
    names::canonical_type,
    types::{Contract, Scalar, project},
};
use perry_input::wit::WitValue;

impl TypeTable {
    pub(crate) fn wit_type(&mut self, ctx: &Context, value: WitValue<'_>) -> Ty {
        self.wit_input(ctx, value, None)
    }

    pub(crate) fn wit_input(
        &mut self,
        ctx: &Context,
        value: WitValue<'_>,
        hint: Option<(&HirType, bool)>,
    ) -> Ty {
        use HirType as H;
        let value = value.canonical();
        let key = (std::ptr::from_ref(value.resolve), value.ty);
        if hint.is_none()
            && let Some(&ty) = self.wit_shapes.get(&key)
        {
            return ty;
        }
        let contract = project(value.resolve, value.ty, |&ty| WitValue { ty, ..value });
        let declaration = hint.map(|(ty, _)| ty);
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
            Contract::Alias(ty) => self.wit_input(ctx, ty, hint),
            Contract::Scalar(Scalar::Bool) => Ty::BOOLEAN,
            Contract::Scalar(Scalar::F32 | Scalar::F64) => Ty::NUMBER,
            Contract::Scalar(Scalar::Integer(domain)) => Ty::integer_value(domain),
            Contract::String | Contract::Char => Ty::STRING,
            Contract::ErrorContext => Ty::OPEN,
            Contract::Resource { id, .. } => {
                let id = canonical_type(value.resolve, id);
                self.intern_kind(TyKind::Native(
                    perry_mir::ResourceType::get(ctx, id.index() as u32).into(),
                ))
            }
            Contract::Bytes => {
                self.intern_kind(TyKind::Native(perry_mir::BytesType::get(ctx).into()))
            }
            Contract::ByteStream => {
                self.intern_kind(TyKind::Native(perry_mir::ReadableType::get(ctx).into()))
            }
            Contract::Future(item) => {
                let reason = self.named(ctx, "Error");
                let inner = item.map(|v| self.wit_type(ctx, v)).unwrap_or(Ty::VOID);
                self.promise_rejecting(inner, reason)
            }
            Contract::List(item) => {
                let child = match declaration {
                    Some(H::Array(inner)) => Some((inner.as_ref(), false)),
                    _ => None,
                };
                let ty = self.wit_input(ctx, item, child);
                self.array(ty)
            }
            Contract::Option(item) => {
                let (payload, declared) = match declaration {
                    Some(H::Union(items)) => {
                        let mut members =
                            items.iter().filter(|ty| !matches!(ty, H::Void | H::Null));
                        let payload = members.next().filter(|_| members.next().is_none());
                        let absent = match (items.contains(&H::Void), items.contains(&H::Null)) {
                            (true, false) => Absence::Undefined,
                            (true, true) => Absence::Both,
                            _ => Absence::Null,
                        };
                        (payload, absent)
                    }
                    Some(H::Void) => (None, Absence::Undefined),
                    _ => (declaration, Absence::Null),
                };
                let item = self.wit_input(ctx, item, payload.map(|ty| (ty, false)));
                self.wit_option(item, hint.is_some_and(|(_, optional)| optional), declared)
            }
            Contract::Tuple(items) => {
                let parts = items
                    .into_iter()
                    .enumerate()
                    .map(|(i, item)| {
                        let child = match declaration {
                            Some(H::Tuple(xs)) => xs.get(i).map(|x| (x, false)),
                            _ => None,
                        };
                        self.wit_input(ctx, item, child)
                    })
                    .collect::<Vec<_>>();
                self.tuple(&parts)
            }
            Contract::Record(fields) => {
                let props = fields
                    .iter()
                    .map(|(name, ty)| {
                        let key = self.wit_key(name);
                        let child = match declaration {
                            Some(H::Object(o)) => o
                                .properties
                                .get(self.name_str(key))
                                .map(|p| (&p.ty, p.optional)),
                            _ => None,
                        };
                        let value = self.wit_input(ctx, *ty, child);
                        super::records::wit_field(key, value, false)
                    })
                    .collect::<Vec<_>>();
                self.object(&props, None)
            }
            Contract::Flags(flags) => {
                let fields: Vec<_> = flags
                    .flags
                    .iter()
                    .map(|flag| {
                        super::records::wit_field(self.wit_key(&flag.name), Ty::BOOLEAN, true)
                    })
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
                        let payload = value.map(|v| self.wit_type(ctx, v));
                        case(self, "tag", tag, "val", payload)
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
                        let payload = payload.map(|v| self.wit_type(ctx, v));
                        case(self, RESULT_TAG, tag, name, payload)
                    });
                self.union(&cases)
            }
            Contract::Unsupported(_) => Ty::OPEN,
        };
        if hint.is_none() {
            self.wit_shapes.insert(key, ty);
        }
        ty
    }
}
