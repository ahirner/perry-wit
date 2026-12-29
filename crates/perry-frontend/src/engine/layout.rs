//! Intern MIR handles for the storage selected by the graph.
use super::types::{
    Aggregate, Body, Cell, Child, Label, Need, Projection, PropertiesId, Record, Storage, Ty,
    TypeListId, TypeTable,
};
use perry_mir::{
    ArrayType, Carrier, OptionalType, PromiseType, RecordKind, RecordLayouts, RecordType,
    SignatureType, ValueUnionType, VariantType,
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
    types: &'a TypeTable,
    known: FxHashMap<Key, TypeHandle>,
    projected: FxHashMap<Child, Visit>,
    records: RecordLayouts,
}

impl<'a> Layouts<'a> {
    pub(super) fn new(ctx: &'a Context, types: &'a TypeTable) -> Self {
        Self {
            ctx,
            types,
            known: FxHashMap::default(),
            projected: FxHashMap::default(),
            records: RecordLayouts::default(),
        }
    }

    pub(super) fn resolve(&mut self, choice: Carrier<Storage>) -> Result<TypeHandle> {
        let ctx = self.ctx;
        let present = match choice.present {
            Storage::Typed(h) => h,
            Storage::Fixed(Aggregate::Array(item)) => {
                ArrayType::get(ctx, self.nested(item)?).into()
            }
            Storage::Promise(value, _) => PromiseType::get(ctx, self.nested(value)?).into(),
            Storage::Fixed(Aggregate::Tuple(items)) => self.named(Key::Tuple(items))?,
            Storage::Fixed(Aggregate::Record(fields)) => self.named(Key::Object(fields))?,
            Storage::Composite(body, None) => self.group(&body, None)?,
            Storage::Composite(body, Some(graph)) => self.project(&graph, &body)?,
        };
        Ok(match choice.absent {
            Some(absence) => OptionalType::get_with(ctx, present, absence).into(),
            None => present,
        })
    }

    fn nested(&mut self, ty: Ty) -> Result<TypeHandle> {
        self.named(Key::Type(ty))
    }

    fn named(&mut self, key: Key) -> Result<TypeHandle> {
        if let Some(&ty) = self.known.get(&key) {
            return Ok(ty);
        }
        let ty = match key {
            Key::Type(t) => self.alternatives(self.types.alternatives(&t))?,
            Key::Tuple(items) => {
                let items = self.types.ty_slice(items);
                let mut fields = Vec::with_capacity(items.len());
                for (i, &item) in items.iter().enumerate() {
                    fields.push((i.to_string(), self.nested(item)?));
                }
                self.record(RecordKind::Tuple, fields)?
            }
            Key::Object(props) => {
                let input = self.types.object_slice(props);
                let mut fields = Vec::with_capacity(input.len());
                for field in input {
                    let ty = self.nested(field.ty)?;
                    fields.push((
                        self.types.name_str(field.name).to_owned(),
                        self.optional(ty, field.optional),
                    ));
                }
                self.record(RecordKind::Object, fields)?
            }
        };
        self.known.insert(key, ty);
        Ok(ty)
    }

    fn alternatives(&mut self, types: &[Ty]) -> Result<TypeHandle> {
        self.resolve(self.types.decide(types, Need::Store).storage)
    }

    fn optional(&self, ty: TypeHandle, optional: bool) -> TypeHandle {
        if optional {
            OptionalType::get(self.ctx, ty).into()
        } else {
            ty
        }
    }

    fn record(
        &mut self,
        kind: RecordKind,
        fields: Vec<(String, TypeHandle)>,
    ) -> Result<TypeHandle> {
        self.records
            .structural(self.ctx, kind, fields)
            .map(Into::into)
            .map_err(|e| Diagnostic::internal_from("invalid record layout", &e))
    }

    fn project(&mut self, graph: &Projection, body: &Body) -> Result<TypeHandle> {
        if let Some(Visit::Done(h)) = self.projected.get(&graph.root) {
            return Ok(*h);
        }
        let mut work = vec![(graph.root, body, false)];
        while let Some((id, node, finish)) = work.pop() {
            if finish {
                let h = self.group(node, Some((graph, id)))?;
                self.projected.insert(id, Visit::Done(h));
                continue;
            }
            if let Some(status) = self.projected.get_mut(&id) {
                if matches!(status, Visit::Active) && matches!(node, Body::Values(..)) {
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
            let mut visit = |cell: &Cell| {
                if let Some((child, body)) = graph.child(cell) {
                    work.push((child, body, false));
                }
            };
            match node {
                Body::List(items) => visit(items),
                Body::Values(_, row) => {
                    for column in &row.fields {
                        visit(&column.data);
                    }
                }
                _ => unreachable!(),
            }
        }
        let Visit::Done(h) = self.projected[&graph.root] else {
            unreachable!()
        };
        Ok(h)
    }

    fn cell(
        &mut self,
        cell: &Cell,
        projection: Option<(&Projection, Child)>,
    ) -> Result<TypeHandle> {
        if let Some((graph, _)) = projection
            && let Some((key, _)) = graph.child(cell)
            && let Visit::Done(h) | Visit::Forward(h) = self.projected[&key]
        {
            return Ok(h);
        }
        self.alternatives(cell.alternatives())
    }

    fn merged(
        &mut self,
        row: &Record,
        projection: Option<(&Projection, Child)>,
    ) -> Result<TypeHandle> {
        let mut fields = Vec::with_capacity(row.fields.len());
        for (i, col) in row.fields.iter().enumerate() {
            let ty = self.cell(&col.data, projection)?;
            fields.push((
                self.types.name_str(col.name()).to_owned(),
                self.optional(ty, row.optional(i)),
            ));
        }
        if let Some((_, key)) = projection
            && let Visit::Forward(handle) = self.projected[&key]
        {
            let record = perry_mir::typed::<RecordType>(self.ctx, handle).expect("reserved record");
            let name = record.deref(self.ctx).name().clone();
            fields.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            return RecordType::get(self.ctx, name, Some(fields))
                .map(Into::into)
                .map_err(|e| Diagnostic::internal_from("invalid recursive record", &e));
        }
        self.record(RecordKind::Object, fields)
    }

    fn group(
        &mut self,
        body: &Body,
        projection: Option<(&Projection, Child)>,
    ) -> Result<TypeHandle> {
        let ctx = self.ctx;
        match body {
            Body::List(items) => Ok(ArrayType::get(ctx, self.cell(items, projection)?).into()),
            Body::Cases(cases) => {
                let mut variants = Vec::with_capacity(cases.len());
                for &(tag, payload) in cases {
                    let name = match tag {
                        Label::Named(s) => s.get(ctx).clone(),
                        Label::Status(true) => "ok".into(),
                        Label::Status(false) => "err".into(),
                    };
                    variants.push((name, payload.map(|p| self.nested(p)).transpose()?));
                }
                Ok(VariantType::get(ctx, variants).into())
            }
            Body::Values(tags, row) => {
                if tags.is_empty() {
                    return self.merged(row, projection);
                }
                let mut variants = Vec::with_capacity(tags.len() + usize::from(row.rows > 0));
                let mut push = |ty| -> Result<()> {
                    let name = perry_mir::value_tag(ctx, ty).ok_or_else(|| {
                        Diagnostic::internal("selected value has no JavaScript tag")
                    })?;
                    variants.push((name.to_owned(), Some(ty)));
                    Ok(())
                };
                for &p in tags {
                    push(self.types.primitive(p))?;
                }
                if row.rows > 0 {
                    push(self.merged(row, projection)?)?;
                }
                let sum = VariantType::get(ctx, variants);
                Ok(ValueUnionType::get(ctx, sum.into()).into())
            }
            Body::Functions { environment, .. } => {
                let mut fields = vec![("id".into(), SignatureType::Index.canonical(ctx))];
                if *environment {
                    fields.push(("env".into(), perry_mir::EnvironmentType::get(ctx).into()));
                }
                self.record(RecordKind::Callable, fields)
            }
        }
    }
}
