//! Pliron interning. One table of forward references per closed batch.
use super::{
    construction::{Constructor, Edge, Interner, Product, Shape, intern},
    types::{Body, Child, Label, Need, Projection, PropertiesId, Ty, TypeListId, TypeTable},
};
use perry_mir::{
    ArrayType, OptionalType, PromiseType, RecordKind, RecordLayouts, RecordType, SignatureType,
    ValueUnionType, VariantType,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, r#type::TypeHandle};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Type(Ty),
    Object(PropertiesId),
    Tuple(TypeListId),
}

#[derive(Clone, Copy)]
enum Visit {
    Active,
    Forward(TypeHandle),
    Done(TypeHandle),
}

pub(super) struct Layouts<'a> {
    ctx: &'a Context,
    known: FxHashMap<Key, TypeHandle>,
    projected: FxHashMap<Child, Visit>,
    records: RecordLayouts,
}

impl<'a> Layouts<'a> {
    pub(super) fn new(ctx: &'a Context) -> Self {
        Self {
            ctx,
            known: FxHashMap::default(),
            projected: FxHashMap::default(),
            records: RecordLayouts::default(),
        }
    }
}
fn memo(s: Shape<'_>) -> Option<Key> {
    match s {
        Shape::Tuple(items) => Some(Key::Tuple(items)),
        Shape::Object(Product::Declared(props)) => Some(Key::Object(props)),
        _ => None,
    }
}

impl Interner for Layouts<'_> {
    type Error = Diagnostic;

    fn get(&mut self, t: &TypeTable, s: Shape<'_>) -> Result<Option<TypeHandle>> {
        match s.projection() {
            Some(g) => self.project(t, g, s).map(Some),
            None => Ok(memo(s).and_then(|k| self.known.get(&k).copied())),
        }
    }

    fn save(&mut self, s: Shape<'_>, h: TypeHandle) {
        if let Some(key) = memo(s) {
            self.known.insert(key, h);
        }
    }

    fn put(&mut self, _: &TypeTable, c: Constructor) -> Result<TypeHandle> {
        let ctx = self.ctx;
        Ok(match c {
            Constructor::Optional(h, a) => OptionalType::get_with(ctx, h, a).into(),
            Constructor::List(h) => ArrayType::get(ctx, h).into(),
            Constructor::Promise(h) => PromiseType::get(ctx, h).into(),
            Constructor::Object(fields, id) => self.record(RecordKind::Object, fields, id)?,
            Constructor::Tuple(ts) => {
                let fields = ts
                    .into_iter()
                    .enumerate()
                    .map(|(i, h)| (i.to_string(), h))
                    .collect();
                self.record(RecordKind::Tuple, fields, None)?
            }
            Constructor::Cases(cases) => {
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
                VariantType::get(ctx, variants).into()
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
                let sum = VariantType::get(ctx, variants);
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

    fn resolve(&mut self, table: &TypeTable, e: Edge<'_>) -> Result<TypeHandle> {
        match e {
            Edge::Type(t) => self.nested(table, t),
            Edge::Alternatives(arms) => self.alternatives(table, arms),
            Edge::Allocation(_, key, b) => match self.projected[&key] {
                Visit::Done(h) | Visit::Forward(h) => Ok(h),
                Visit::Active => match b {
                    Body::List(_) => self.nested(table, key.ty),
                    _ => unreachable!(),
                },
            },
        }
    }
}
impl Layouts<'_> {
    fn nested(&mut self, table: &TypeTable, ty: Ty) -> Result<TypeHandle> {
        let key = Key::Type(ty);
        if let Some(&h) = self.known.get(&key) {
            return Ok(h);
        }
        let h = self.alternatives(table, table.alternatives(&ty))?;
        self.known.insert(key, h);
        Ok(h)
    }

    fn alternatives(&mut self, table: &TypeTable, arms: &[Ty]) -> Result<TypeHandle> {
        let choice = table.decide(arms, Need::Store);
        intern(self, table, Shape::of(&choice.storage))
    }

    fn project(
        &mut self,
        table: &TypeTable,
        graph: &Projection,
        shape: Shape<'_>,
    ) -> Result<TypeHandle> {
        if let Some(Visit::Done(h)) = self.projected.get(&graph.root) {
            return Ok(*h);
        }
        let mut work = vec![(graph.root, shape, false)];
        while let Some((id, node, finish)) = work.pop() {
            if finish {
                let h = node.build(table, Some(id), self)?;
                self.projected.insert(id, Visit::Done(h));
                continue;
            }
            if let Some(status) = self.projected.get_mut(&id) {
                if matches!(status, Visit::Active) && matches!(node, Shape::Object(_)) {
                    let forward = self
                        .records
                        .fresh(self.ctx, RecordKind::Object, None)
                        .map_err(|e| {
                            Diagnostic::internal_from("cannot reserve recursive record", &e)
                        })?;
                    *status = Visit::Forward(forward.into());
                }
                continue;
            }
            self.projected.insert(id, Visit::Active);
            work.push((id, node, true));
            let mut i = 0;
            while let Some(edge) = node.child(table, i) {
                i += 1;
                if let Edge::Allocation(g, child, b) = edge {
                    work.push((child, Shape::body(b, Some(g)), false));
                }
            }
        }
        let Visit::Done(h) = self.projected[&graph.root] else {
            unreachable!()
        };
        Ok(h)
    }

    fn record(
        &mut self,
        kind: RecordKind,
        fields: Vec<(String, TypeHandle)>,
        id: Option<Child>,
    ) -> Result<TypeHandle> {
        if let Some(id) = id
            && let Visit::Forward(handle) = self.projected[&id]
        {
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
