//! Source-level inference types of resolved WIT values.
use super::*;
use crate::wit::{WitValue, WorldTypes};
use perry_contract::{
    names::canonical_type,
    types::{Contract, Scalar, project},
};
use perry_mir::BuiltinHome;
use wit_parser::Type;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(crate) enum WitView {
    Reference,
    Boundary,
    Input,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct WitKey {
    resolve: *const wit_parser::Resolve,
    ty: Type,
    view: WitView,
}

impl WitKey {
    fn new(value: WitValue<'_>, view: WitView) -> Self {
        let ty = match (value.ty, view) {
            (Type::Id(id), WitView::Reference) => {
                Type::Id(perry_contract::names::declaration_id(value.resolve, id))
            }
            _ => value.ty,
        };
        Self {
            resolve: value.resolve,
            ty,
            view,
        }
    }
}

/// The type that the host takes in place of `ty`: also `undefined` for `null`, and also text
/// for bytes.
pub(in crate::engine) fn host_input<C: TypeContext + ?Sized>(
    types: &mut C,
    ctx: &Context,
    ty: Ty,
    slot: &mut impl FnMut(&mut C, Ty) -> Ty,
) -> Ty {
    match types.types().form(ty) {
        TyKind::Native(BuiltinHome::Uint8ArrayPrototype) => types.types().union(&[Ty::STRING, ty]),
        TyKind::WitCarrier(handle) if handle.deref(ctx).is::<perry_mir::BytesType>() => {
            types.types().host_bytes(ctx)
        }
        TyKind::Layout(Layout::Promise(value, _)) => {
            let value = slot(types, value);
            types.types().promise(value)
        }
        // A stream takes the chunks that the host reads from it.
        TyKind::Layout(Layout::Collection {
            class: Collection::Native(BuiltinHome::ReadableStreamPrototype),
            ..
        }) => ty,
        _ => {
            let input = types.map_children(ty, slot);
            let absent = types.types().strip_nullish(input).1;
            let null = absent.filter(|states| states.admits(perry_mir::Absent::Null));
            types
                .types()
                .with_absences(input, null.map(|_| Absence::Undefined))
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

    pub(in crate::engine) fn host_bytes(&mut self, ctx: &Context) -> Ty {
        self.intern_kind(TyKind::WitCarrier(
            perry_mir::ByteInputType::get(ctx).into(),
        ))
    }

    /// Whether `ty` holds text and bytes. WIT has one type for both, a list of bytes.
    pub(in crate::engine) fn is_text_or_bytes(&self, ty: Ty) -> bool {
        let present = (self.alternatives(ty).iter()).filter(|arm| arm.absence().is_none());
        let bytes = |&arm| self.form(arm) == TyKind::Native(BuiltinHome::Uint8ArrayPrototype);
        matches!(present.collect::<Vec<_>>()[..], [&a, &b] if (a == Ty::STRING && bytes(&b)) || (b == Ty::STRING && bytes(&a)))
    }

    pub(crate) fn wit_type(&mut self, ctx: &Context, value: WitValue<'_>, view: WitView) -> Ty {
        let key = WitKey::new(value, view);
        if let Some(&ty) = self.wit_shapes.get(&key) {
            return ty;
        }
        if view == WitView::Input {
            let source = self.wit_type(ctx, value, WitView::Boundary);
            let ty = self.boundary_input(ctx, source);
            self.wit_shapes.insert(key, ty);
            return ty;
        }
        let contract = project(value.resolve, value.ty, |&ty| {
            self.wit_type(ctx, WitValue { ty, ..value }, view)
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
                self.intern_kind(TyKind::WitCarrier(
                    perry_mir::ResourceType::get(ctx, id.index() as u32).into(),
                ))
            }
            Contract::Bytes if view == WitView::Boundary => {
                self.intern_kind(TyKind::WitCarrier(perry_mir::BytesType::get(ctx).into()))
            }
            Contract::ByteStream if view == WitView::Boundary => {
                self.intern_kind(TyKind::WitCarrier(perry_mir::ReadableType::get(ctx).into()))
            }
            Contract::Bytes => self.native(BuiltinHome::Uint8ArrayPrototype),
            Contract::ByteStream => {
                let bytes = self.native(BuiltinHome::Uint8ArrayPrototype);
                let stream = Collection::Native(BuiltinHome::ReadableStreamPrototype);
                self.collection(stream, &[bytes])
            }
            Contract::Future(item) => {
                let value = item.unwrap_or(Ty::VOID);
                if view == WitView::Reference {
                    // Lifting a closed Canonical ABI future rejects it with a native Error.
                    let reason = self.native(BuiltinHome::ErrorPrototype);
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

    fn boundary_input(&mut self, ctx: &Context, ty: Ty) -> Ty {
        host_input(self, ctx, ty, &mut |types, slot| {
            types.boundary_input(ctx, slot)
        })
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
