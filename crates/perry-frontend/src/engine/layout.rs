//! Intern the requested MIR types in pliron.
use super::{
    construction::{Constructor, Interner},
    types::{Child, Label, TypeTable},
};
use perry_mir::{
    ArrayType, OptionalType, PromiseType, RecordKind, RecordLayouts, RecordType, SignatureType,
    ValueUnionType, VariantType,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, r#type::TypeHandle};

pub(super) struct Layouts<'a> {
    ctx: &'a Context,
    records: RecordLayouts,
}
impl<'a> Layouts<'a> {
    pub(super) fn new(ctx: &'a Context) -> Self {
        Self {
            ctx,
            records: RecordLayouts::default(),
        }
    }

    fn record(
        &mut self,
        kind: RecordKind,
        fields: Vec<(String, TypeHandle)>,
        forward: Option<TypeHandle>,
    ) -> Result<TypeHandle> {
        if let Some(handle) = forward {
            let record = perry_mir::typed::<RecordType>(self.ctx, handle).expect("reserved record");
            let name = record.deref(self.ctx).name().clone();
            let mut fields = fields;
            fields.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            return RecordType::get(self.ctx, name, Some(fields))
                .map(Into::into)
                .map_err(|e| Diagnostic::internal_from("invalid recursive record", &e));
        }
        self.records
            .structural(self.ctx, kind, fields)
            .map(Into::into)
            .map_err(|e| Diagnostic::internal_from("invalid record layout", &e))
    }
}

impl Interner for Layouts<'_> {
    type Error = Diagnostic;

    fn invalid(&self) -> Diagnostic {
        Diagnostic::internal("inconsistent layout dependencies")
    }

    fn reserve(&mut self, _: &TypeTable, _: Child) -> Result<TypeHandle> {
        self.records
            .fresh(self.ctx, RecordKind::Object, None)
            .map(Into::into)
            .map_err(|e| Diagnostic::internal_from("cannot reserve recursive record", &e))
    }

    fn put(&mut self, _: &TypeTable, c: Constructor) -> Result<TypeHandle> {
        let ctx = self.ctx;
        Ok(match c {
            Constructor::Optional(h, a) => OptionalType::get_with(ctx, h, a).into(),
            Constructor::List(h) => ArrayType::get(ctx, h).into(),
            Constructor::Promise(h) => PromiseType::get(ctx, h).into(),
            Constructor::Object(fields, _, target) => {
                self.record(RecordKind::Object, fields, target)?
            }
            Constructor::Tuple(ts) => {
                let fields = ts
                    .into_iter()
                    .enumerate()
                    .map(|(i, h)| (perry_contract::names::tuple_field(i), h))
                    .collect();
                self.record(RecordKind::Tuple, fields, None)?
            }
            Constructor::Cases(cases) => {
                let labels = match cases.first() {
                    Some((Label::Status(_), _)) => perry_mir::Labels::Status,
                    _ => perry_mir::Labels::Named,
                };
                let variants = cases
                    .into_iter()
                    .map(|(tag, payload)| {
                        let name = match tag {
                            Label::Named(s) => s.get(ctx).clone(),
                            Label::Status(true) => "ok".into(),
                            Label::Status(false) => "err".into(),
                        };
                        (name, payload)
                    })
                    .collect();
                VariantType::get(ctx, labels, variants).into()
            }
            Constructor::Values(ts) => {
                let variants = ts
                    .into_iter()
                    .map(|ty| {
                        let name = perry_mir::value_tag(ctx, ty).ok_or_else(|| {
                            Diagnostic::internal("selected value has no JavaScript tag")
                        })?;
                        Ok((name.to_owned(), Some(ty)))
                    })
                    .collect::<Result<Vec<_>>>()?;
                let sum = VariantType::get(ctx, perry_mir::Labels::Named, variants);
                ValueUnionType::get(ctx, sum.into()).into()
            }
            Constructor::Callable(environment) => {
                let mut fields = vec![("id".into(), SignatureType::Index.canonical(ctx))];
                if environment {
                    fields.push(("env".into(), perry_mir::EnvironmentType::get(ctx).into()));
                }
                self.record(RecordKind::Callable, fields, None)?
            }
        })
    }
}
