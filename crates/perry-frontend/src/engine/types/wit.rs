//! Source-level inference types of resolved WIT values.
use super::*;
use crate::wit::{WitValue, WorldTypes};
use perry_contract::{
    names::{NamedType, canonical_type},
    types::{Contract, Scalar, project},
};
use wit_parser::Type;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(crate) enum WitView {
    Reference,
    Definition,
    Boundary,
    Input,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum WitKey {
    Local(shapes::TypeName),
    Type {
        resolve: *const wit_parser::Resolve,
        ty: Type,
        view: WitView,
    },
}

impl WitView {
    fn reference(value: WitValue<'_>) -> Self {
        match perry_contract::type_kind(value.resolve, value.ty) {
            None | Some(wit_parser::TypeDefKind::Type(_) | wit_parser::TypeDefKind::Future(_)) => {
                Self::Definition
            }
            _ => Self::Reference,
        }
    }
}

impl WitKey {
    fn new(value: WitValue<'_>, view: WitView) -> Self {
        let ty = match (value.ty, view) {
            (Type::Id(id), WitView::Reference) => {
                Type::Id(perry_contract::names::declaration_id(value.resolve, id))
            }
            _ => value.ty,
        };
        Self::Type {
            resolve: value.resolve,
            ty,
            view,
        }
    }
}

impl TypeTable {
    fn runtime_properties(
        &self,
        props: PropertiesId,
        capture_free: &BitSet,
    ) -> impl Iterator<Item = (&str, Ty)> {
        self.object_slice(props)
            .iter()
            .filter(|p| !self.is_zero_sized_func(p.ty, capture_free))
            .map(|p| (self.name_str(p.name), p.ty))
    }

    pub(crate) fn result_payloads(
        &self,
        alternatives: &[PropertiesId],
        capture_free: &BitSet,
    ) -> Option<[Option<Ty>; 2]> {
        use perry_mir::{RESULT_PAYLOADS, RESULT_TAG};
        if alternatives.len() != 2
            && !matches!(alternatives, [props] if self.runtime_properties(*props, capture_free).count() == 1)
        {
            return None;
        }
        let mut payloads = [None; 2];
        for &props in alternatives {
            let mut tagged = false;
            for (name, ty) in self.runtime_properties(props, capture_free) {
                if name == RESULT_TAG && ty == Ty::BOOLEAN {
                    tagged = true;
                } else {
                    let slot = RESULT_PAYLOADS.iter().position(|&field| field == name)?;
                    if payloads[slot].replace(ty).is_some() {
                        return None;
                    }
                }
            }
            if !tagged {
                return None;
            }
        }
        Some(payloads)
    }

    pub(crate) fn variant_case(
        &self,
        props: PropertiesId,
        capture_free: &BitSet,
    ) -> Option<VariantCase> {
        let mut tag = None;
        let mut payload = None;
        for (name, ty) in self.runtime_properties(props, capture_free) {
            match (name, self.kind(ty)) {
                ("tag", TyKind::Literal(name)) => tag = Some(name),
                ("val", _) => payload = Some(ty),
                _ => return None,
            }
        }
        Some((tag?, payload))
    }

    pub(crate) fn result_record(&mut self, payloads: [Option<Ty>; 2]) -> Ty {
        let mut fields = vec![self.property(perry_mir::RESULT_TAG, Ty::BOOLEAN, false)];
        for (name, payload) in perry_mir::RESULT_PAYLOADS.into_iter().zip(payloads) {
            if let Some(ty) = payload {
                fields.push(self.property(name, ty, true));
            }
        }
        self.object(&fields, None)
    }

    pub(crate) fn outbound_bytes(&mut self, ctx: &Context) -> Ty {
        let bytes = self.intern_kind(TyKind::WitCarrier(perry_mir::BytesType::get(ctx).into()));
        self.wit_input(ctx, bytes)
    }

    pub(crate) fn wit_input(&mut self, ctx: &Context, ty: Ty) -> Ty {
        let (present, absent) = self.strip_nullish(ty);
        match self.kind(present) {
            TyKind::Promise(inner, _) => {
                let inner = self.wit_input(ctx, inner);
                let promise = self.promise(inner);
                self.with_absences(promise, absent)
            }
            TyKind::Named(_)
            | TyKind::Generic { .. }
            | TyKind::Object { .. }
            | TyKind::Array(_)
            | TyKind::Tuple(_)
            | TyKind::Variant(_)
            | TyKind::Union(_)
            | TyKind::WitCarrier(_)
            | TyKind::ClassInst(_)
            | TyKind::At(_) => {
                let input = self.generic(shapes::TypeName::new(ctx, "WitInput".into()), &[present]);
                self.with_absences(input, absent)
            }
            _ => ty,
        }
    }

    pub(crate) fn wit_input_parts(&mut self, ctx: &Context, shape: Ty) -> Ty {
        if matches!(self.kind(shape), TyKind::Named(name) if name.get(ctx) == "Uint8Array") {
            return self.union(&[Ty::STRING, shape]);
        }
        self.map_children(shape, |types, part| types.wit_input(ctx, part))
    }

    /// Bind nominal declarations before projecting futures whose payloads can name them.
    pub(in crate::engine) fn bind_imports(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
    ) {
        let regex = shapes::TypeName::new(ctx, "RegExp".into());
        if decls.unshadowed(regex) {
            let ty = self.regex(perry_mir::RegexShape {
                global: None,
                captures: None,
            });
            self.wit_shapes.insert(WitKey::Local(regex), ty);
        }
        let mut definitions = Vec::new();
        for (name, value) in decls.imported_types() {
            if WitView::reference(value) == WitView::Reference {
                let ty = self.intern_kind(TyKind::Named(name));
                self.wit_shapes
                    .insert(WitKey::new(value, WitView::Reference), ty);
            } else if perry_contract::is_future(value.resolve, value.ty) {
                definitions.push((name, value));
            }
        }
        for (name, value) in definitions {
            let ty = self.wit_type(ctx, value, WitView::Definition);
            self.wit_shapes.insert(WitKey::Local(name), ty);
        }
    }

    pub(crate) fn wit_type(&mut self, ctx: &Context, value: WitValue<'_>, view: WitView) -> Ty {
        let view = match view {
            WitView::Reference => WitView::reference(value),
            view => view,
        };
        let key = WitKey::new(value, view);
        if let Some(&ty) = self.wit_shapes.get(&key) {
            return ty;
        }
        if view == WitView::Input {
            let source = self.wit_type(ctx, value, WitView::Boundary);
            let ty = self.wit_input(ctx, source);
            self.wit_shapes.insert(key, ty);
            return ty;
        }
        let named = |table: &mut Self, id| {
            let name = NamedType::get(value.resolve, id)?.qualified();
            Some(table.named(ctx, &name))
        };
        if view == WitView::Reference
            && let Type::Id(id) = value.ty
            && let Some(ty) = named(self, id)
        {
            self.wit_shapes.insert(key, ty);
            return ty;
        }
        let child_view = if view == WitView::Definition {
            WitView::Reference
        } else {
            view
        };
        let definition = if view == WitView::Definition {
            value.canonical().ty
        } else {
            value.ty
        };
        let contract = project(value.resolve, definition, |&ty| {
            self.wit_type(ctx, WitValue { ty, ..value }, child_view)
        });
        let ty = match contract {
            Contract::Alias(ty) => ty,
            Contract::Scalar(Scalar::Bool) => Ty::BOOLEAN,
            Contract::Scalar(Scalar::F32 | Scalar::F64) => Ty::NUMBER,
            Contract::Scalar(Scalar::Integer(domain)) => Ty::integer_value(domain),
            Contract::String | Contract::Char => Ty::STRING,
            Contract::ErrorContext => Ty::OPEN,
            Contract::Resource { id, .. } => {
                let id = canonical_type(value.resolve, id);
                if view == WitView::Boundary {
                    self.intern_kind(TyKind::WitCarrier(
                        perry_mir::ResourceType::get(ctx, id.index() as u32).into(),
                    ))
                } else {
                    named(self, id).unwrap_or(Ty::OPEN)
                }
            }
            Contract::Bytes if view == WitView::Boundary => {
                self.intern_kind(TyKind::WitCarrier(perry_mir::BytesType::get(ctx).into()))
            }
            Contract::ByteStream if view == WitView::Boundary => {
                self.intern_kind(TyKind::WitCarrier(perry_mir::ReadableType::get(ctx).into()))
            }
            Contract::Bytes => self.named(ctx, "Uint8Array"),
            Contract::ByteStream => {
                let bytes = self.named(ctx, "Uint8Array");
                self.generic(
                    shapes::TypeName::new(ctx, "ReadableStream".into()),
                    &[bytes],
                )
            }
            Contract::Future(item) => {
                let value = item.unwrap_or(Ty::VOID);
                if matches!(view, WitView::Reference | WitView::Definition) {
                    // Lifting a closed Canonical ABI future rejects it with a native Error.
                    let reason = self.named(ctx, "Error");
                    self.promise_rejecting(value, reason)
                } else {
                    self.promise(value)
                }
            }
            Contract::List(item) => self.array(item),
            Contract::Option(item) => self.with_absences(item, crate::Absence::Null),
            Contract::Tuple(items) => self.tuple(&items),
            Contract::Record(fields) => {
                let props = fields
                    .iter()
                    .map(|(name, ty)| self.property(name, *ty, false))
                    .collect::<Vec<_>>();
                self.object(&props, None)
            }
            Contract::Flags(flags) => {
                let fields: Vec<_> = flags
                    .flags
                    .iter()
                    .map(|flag| {
                        self.property(
                            &perry_contract::names::to_camel_case(&flag.name),
                            Ty::BOOLEAN,
                            true,
                        )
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
            Contract::Variant(_, cases) if view == WitView::Boundary => {
                let cases: Vec<_> = cases
                    .into_iter()
                    .map(|(tag, payload)| (shapes::TypeName::new(ctx, tag.into()), payload))
                    .collect();
                let cases = self.cases.intern(cases.as_slice());
                self.intern_kind(TyKind::Variant(cases))
            }
            Contract::Variant(_, cases) => {
                let cases: Vec<_> = cases
                    .into_iter()
                    .map(|(tag, value)| self.variant_record(ctx, tag, value))
                    .collect();
                self.union(&cases)
            }
            Contract::Result { ok, err } if view == WitView::Boundary => {
                self.result_record([ok, err])
            }
            Contract::Result { ok, err } => {
                use perry_mir::{RESULT_PAYLOADS, RESULT_TAG};
                let [value, error] = RESULT_PAYLOADS;
                let cases = [(value, ok), (error, err)].map(|(name, payload)| {
                    self.tagged_record([RESULT_TAG, name], Ty::BOOLEAN, payload)
                });
                self.union(&cases)
            }
            Contract::Unsupported(_) => Ty::OPEN,
        };
        self.wit_shapes.insert(key, ty);
        ty
    }

    /// The declared type of an import's parameter. A resource method takes a WIT result as a
    /// variant.
    pub(crate) fn import_parameter(
        &mut self,
        ctx: &Context,
        value: WitValue<'_>,
        kind: crate::wit::ImportKind,
    ) -> Ty {
        let result = value
            .result()
            .filter(|_| kind != crate::wit::ImportKind::Function);
        let Some(result) = result else {
            return self.wit_type(ctx, value, WitView::Reference);
        };
        let cases = [("ok", result.ok), ("err", result.err)].map(|(tag, payload)| {
            let payload = payload.map(|value| self.wit_type(ctx, value, WitView::Reference));
            self.variant_record(ctx, tag, payload)
        });
        self.union(&cases)
    }

    fn variant_record(&mut self, ctx: &Context, tag: &str, payload: Option<Ty>) -> Ty {
        let tag = self.literal(ctx, tag);
        self.tagged_record(
            [perry_mir::VARIANT_TAG, perry_mir::VARIANT_PAYLOAD],
            tag,
            payload,
        )
    }

    fn tagged_record(&mut self, [tag, value]: [&str; 2], case: Ty, payload: Option<Ty>) -> Ty {
        let tag = self.property(tag, case, false);
        let value = payload.map(|ty| self.property(value, ty, false));
        let fields: Vec<_> = std::iter::once(tag).chain(value).collect();
        self.object(&fields, None)
    }

    pub(crate) fn intern_imports(&mut self, ctx: &Context, world: &WorldTypes<'_>) {
        for signature in world.signatures() {
            let Some(params) = &signature.abi_params else {
                continue;
            };
            for &value in params {
                self.wit_type(ctx, value, WitView::Input);
            }
            for &value in params.iter().chain(&signature.result) {
                self.wit_type(ctx, value, WitView::Boundary);
                let payloads = value
                    .result()
                    .map_or([None; 2], |result| [result.ok, result.err]);
                for payload in payloads.into_iter().flatten() {
                    self.wit_type(ctx, payload, WitView::Boundary);
                }
            }
        }
    }

    pub(crate) fn boundary_type(
        &self,
        value: WitValue<'_>,
        view: WitView,
    ) -> perry_wit_diagnostics::Result<Ty> {
        self.wit_shapes
            .get(&WitKey::new(value, view))
            .copied()
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing WIT import type"))
    }
}
