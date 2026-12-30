//! Immutable type IDs, alternative sets and projections.
mod choice;
mod context;
pub(crate) use context::{Fields, Filter};
mod idx;
mod literals;
mod records;
pub(crate) use records::{Cell, Child, Columns, Record};
mod representation;
pub(crate) use choice::{Body, Checked, Need, Recipes, Site, Storage};
pub(crate) use representation::{Label, same};
mod unions;
mod values;
use perry_mir::join::Monotone;
mod wit;
use crate::{Absence, TypeName};
#[cfg(any(test, verus_keep_ghost))]
pub(crate) use choice::{Access, Decision};
pub(crate) use idx::*;
use perry_hir::types::Type as HirType;
use pliron::context::Context;
use std::collections::HashMap;
pub(crate) use unions::extend as extend_types;

pub(crate) struct TypeTable {
    pub(crate) buffer: Ty,
    pub(crate) views: TypeListId,
    registers: perry_mir::RegisterTypes,
    entries: Interned<Ty, TyKind>,
    members: Interned<TypeListId, Box<[Ty]>>,
    properties: Interned<PropertiesId, Box<[ObjectProp]>>,
    names: Interned<NameId, Box<str>>,
    scratch: Vec<Ty>,
    wit_shapes: HashMap<(*const wit_parser::Resolve, wit_parser::Type), Ty>,
}

impl Ty {
    fn absence_in(self, states: Absence) -> Option<Absence> {
        match self {
            Self::NULL => Some(Absence::Null),
            Self::VOID => Some(Absence::Undefined),
            _ => None,
        }
        .filter(|s| s.is_subset_of(states))
    }

    pub(crate) fn excluding(
        excluded: Absence,
        removed: &mut Option<Absence>,
    ) -> impl FnMut(&Ty) -> bool {
        move |member| match member.absence_in(excluded) {
            Some(state) => {
                removed.advance(Some(state));
                false
            }
            _ => true,
        }
    }
}

impl TypeTable {
    #[cfg(test)]
    pub(crate) fn fixture() -> Self {
        thread_local! { static CTX:Context=Context::new(); }
        CTX.with(Self::new)
    }

    pub(crate) fn new(ctx: &Context) -> Self {
        let mut entries = Interned::default();
        for kind in INITIAL_KINDS {
            entries.insert(kind);
        }
        let buffer = entries.insert(TyKind::Native(perry_mir::ByteBufferType::get(ctx).into()));
        let mut members = Interned::default();
        let views = members.insert(
            perry_input::VIEWS
                .iter()
                .map(|(t, _)| entries.insert(TyKind::Native(t.canonical(ctx))))
                .collect::<Box<[Ty]>>(),
        );
        Self {
            views,
            buffer,
            registers: perry_mir::RegisterTypes::new(ctx),
            entries,
            members,
            properties: Interned::default(),
            names: Interned::default(),
            scratch: Vec::new(),
            wit_shapes: HashMap::new(),
        }
    }

    pub(crate) fn kind(&self, ty: Ty) -> TyKind {
        self.entries[ty]
    }
    pub(crate) fn object_slice(&self, id: PropertiesId) -> &[ObjectProp] {
        &self.properties[id]
    }

    pub(crate) fn name_str(&self, id: NameId) -> &str {
        &self.names[id]
    }

    pub(crate) fn intern_name(&mut self, name: &str) -> NameId {
        self.names.intern(name)
    }

    fn intern_kind(&mut self, kind: TyKind) -> Ty {
        self.entries.insert(kind)
    }

    pub(crate) fn named(&mut self, ctx: &Context, name: &str) -> Ty {
        self.intern_kind(TyKind::Named(TypeName::new(ctx, name.into())))
    }
    pub(crate) fn regex(&mut self, shape: perry_mir::RegexShape) -> Ty {
        self.intern_kind(TyKind::Regex(shape))
    }
    pub(crate) fn array(&mut self, element: Ty) -> Ty {
        self.intern_kind(TyKind::Fixed(Aggregate::Array(element)))
    }
    pub(crate) fn collection(
        &mut self,
        ctx: &Context,
        kind: perry_mir::iteration::CollectionKind,
    ) -> perry_wit_diagnostics::Result<Ty> {
        let handle = perry_mir::collection_type(ctx, kind, self.registers()).map_err(|error| {
            perry_wit_diagnostics::Diagnostic::internal_from("invalid collection layout", &error)
        })?;
        Ok(self.intern_kind(TyKind::Native(handle.into())))
    }

    pub(crate) fn service(&mut self, ctx: &Context, op: perry_mir::Intrinsic) -> Option<Ty> {
        use perry_mir::SignatureType as T;
        Some(match op.result_kinds() {
            [] => Ty::VOID,
            [T::String] => Ty::STRING,
            [T::BigInt] => Ty::BIGINT,
            [T::Bool] => Ty::BOOLEAN,
            [T::Json | T::JsonArray] => Ty::DYNAMIC,
            [T::Number] => Ty::NUMBER,
            [t] => self.intern_kind(TyKind::Native(t.canonical(ctx))),
            _ => return None,
        })
    }

    pub(crate) fn headers(&mut self, ctx: &pliron::context::Context) -> Ty {
        self.intern_kind(TyKind::Native(perry_mir::HeadersType::get(ctx).into()))
    }
    pub(crate) fn list_literal(&mut self) -> Ty {
        self.intern_kind(TyKind::ListLiteral)
    }
    pub(crate) fn record_literal(&mut self, fields: &[ObjectProp]) -> Ty {
        let keys = self.intern_properties(fields);
        self.intern_kind(TyKind::RecordLiteral(keys))
    }
    pub(crate) fn instance(&mut self, class: u32, fields: &[ObjectProp]) -> Ty {
        let keys = self.intern_properties(fields);
        self.intern_kind(TyKind::Instance(class, keys))
    }

    pub(crate) fn promise(&mut self, inner: Ty) -> Ty {
        self.promise_rejecting(inner, Ty::BOXED_REASON)
    }
    pub(in crate::engine) fn promise_rejecting(&mut self, inner: Ty, reason: Ty) -> Ty {
        if inner == Ty::BOTTOM {
            return Ty::BOTTOM;
        }
        let reason = if reason == Ty::DYNAMIC {
            Ty::BOXED_REASON
        } else {
            reason
        };
        self.intern_kind(TyKind::Promise(inner, reason))
    }
    pub(crate) fn func(&mut self, identity: FuncIdentity) -> Ty {
        self.intern_kind(TyKind::Func(identity))
    }
    pub(crate) fn class_constructor(&mut self, id: perry_input::ClassId) -> Ty {
        self.intern_kind(TyKind::ClassConstructor(id))
    }

    pub(crate) fn type_list(&mut self, items: &[Ty]) -> TypeListId {
        self.members.intern(items)
    }

    pub(crate) fn tuple(&mut self, items: &[Ty]) -> Ty {
        let span = self.type_list(items);
        self.intern_kind(TyKind::Fixed(Aggregate::Tuple(span)))
    }
    pub(crate) fn generic(&mut self, base: TypeName, args: &[Ty]) -> Ty {
        let args = self.type_list(args);
        self.intern_kind(TyKind::Generic { base, args })
    }

    pub(crate) fn property(&mut self, name: &str, ty: Ty, optional: bool) -> ObjectProp {
        ObjectProp {
            name: self.intern_name(name),
            ty,
            optional,
            readonly: false,
        }
    }

    pub(crate) fn closed_record(&self, ty: Ty) -> Option<PropertiesId> {
        match self.kind(ty) {
            TyKind::Fixed(Aggregate::Record(props)) => Some(props),
            _ => None,
        }
    }

    pub(crate) fn intern_properties(&mut self, props: &[ObjectProp]) -> PropertiesId {
        self.properties.intern(props)
    }

    pub(crate) fn record_type(&mut self, props: PropertiesId) -> Ty {
        self.intern_kind(TyKind::Fixed(Aggregate::Record(props)))
    }

    pub(crate) fn object(&mut self, props: &[ObjectProp], index: Option<Ty>) -> Ty {
        let props = self.intern_properties(props);
        self.intern_kind(match index {
            Some(index) => TyKind::Indexed { props, index },
            None => TyKind::Fixed(Aggregate::Record(props)),
        })
    }
}

pub(in crate::engine) fn numeric_name(name: &str) -> bool {
    name.parse::<f64>().is_ok()
}

impl TypeTable {
    pub(crate) fn numeric(&self, name: NameId) -> bool {
        numeric_name(self.name_str(name))
    }

    pub(crate) fn ty_slice(&self, span: TypeListId) -> &[Ty] {
        &self.members[span]
    }

    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        self.partition_absences(ty, Absence::Both)
    }

    pub(crate) fn exclude_absences(&mut self, ty: Ty, excluded: Absence) -> Ty {
        self.partition_absences(ty, excluded).0
    }

    fn partition_absences(&mut self, ty: Ty, excluded: Absence) -> (Ty, Option<Absence>) {
        let TyKind::Union(span) = self.kind(ty) else {
            return match ty.absence_in(excluded) {
                Some(state) => (Ty::NEVER, Some(state)),
                None => (ty, None),
            };
        };
        let mut removed = None;
        let mut kept = std::mem::take(&mut self.scratch);
        kept.clear();
        kept.extend(
            self.ty_slice(span)
                .iter()
                .copied()
                .filter(Ty::excluding(excluded, &mut removed)),
        );
        let result = if removed.is_some() {
            self.intern_alternatives(&kept)
        } else {
            ty
        };
        self.scratch = kept;
        (result, removed)
    }

    pub(crate) fn intern_hir(&mut self, ctx: &Context, ty: &HirType, explicit: bool) -> Ty {
        match ty {
            HirType::Unknown if explicit => Ty::DYNAMIC,
            HirType::Any | HirType::Unknown => Ty::OPEN,
            HirType::Never => Ty::NEVER,
            HirType::Void => Ty::VOID,
            HirType::Null => Ty::NULL,
            HirType::Boolean => Ty::BOOLEAN,
            HirType::Number => Ty::NUMBER,
            HirType::Int32 => Ty::INT32,
            HirType::BigInt => Ty::BIGINT,
            HirType::String => Ty::STRING,
            HirType::Symbol => Ty::SYMBOL,
            HirType::TypeVar(name) => {
                self.intern_kind(TyKind::TypeVar(TypeName::new(ctx, name.clone())))
            }
            HirType::StringLiteral(value) => self.literal(ctx, value),
            HirType::Named(name) => self.named(ctx, name),
            HirType::Function(signature) => {
                let params: Vec<_> = signature
                    .params
                    .iter()
                    .map(|(name, ty, optional)| {
                        let ty = self.intern_hir(ctx, ty, explicit);
                        self.property(name, ty, *optional)
                    })
                    .collect();
                let params = self.intern_properties(&params);
                let result = self.intern_hir(ctx, &signature.return_type, explicit);
                self.intern_kind(TyKind::Signature {
                    params,
                    result,
                    is_async: signature.is_async,
                    is_generator: signature.is_generator,
                })
            }
            HirType::Array(i) => {
                let t = self.intern_hir(ctx, i, explicit);
                self.array(t)
            }
            HirType::Promise(i) => {
                let t = self.intern_hir(ctx, i, explicit);
                self.promise(t)
            }
            HirType::Tuple(v) => {
                let items: Vec<Ty> = v
                    .iter()
                    .map(|i| self.intern_hir(ctx, i, explicit))
                    .collect();
                self.tuple(&items)
            }
            HirType::Union(v) => {
                let items: Vec<Ty> = v
                    .iter()
                    .map(|m| self.intern_hir(ctx, m, explicit))
                    .collect();
                self.union(&items)
            }
            HirType::Generic { base, type_args } => {
                let base_id = TypeName::new(ctx, base.clone());
                let args: Vec<Ty> = type_args
                    .iter()
                    .map(|a| self.intern_hir(ctx, a, explicit))
                    .collect();
                self.generic(base_id, &args)
            }
            HirType::Object(obj) => {
                let keys: Vec<&String> = match &obj.property_order {
                    Some(order) => order.iter().collect(),
                    None => {
                        let mut k: Vec<&String> = obj.properties.keys().collect();
                        k.sort_unstable();
                        k
                    }
                };
                let props: Vec<ObjectProp> = keys
                    .into_iter()
                    .filter_map(|name| {
                        let info = obj.properties.get(name)?;
                        Some(ObjectProp {
                            name: self.intern_name(name),
                            ty: self.intern_hir(ctx, &info.ty, explicit),
                            optional: info.optional,
                            readonly: info.readonly,
                        })
                    })
                    .collect();
                let index = obj
                    .index_signature
                    .as_deref()
                    .map(|i| self.intern_hir(ctx, i, explicit));
                self.object(&props, index)
            }
        }
    }
}

#[test]
fn scalar_bounds_preserve_bits_and_context() {
    use perry_mir::domain::Values;
    let ctx = Context::new();
    let mut types = TypeTable::new(&ctx);
    let yes = types.boolean_literal(true);
    let no = types.boolean_literal(false);
    assert!(matches!(
        types.decide(&[yes], Need::Store).storage,
        perry_mir::Carrier {
            present: Storage::Typed(h),
            absent: None
        } if h==perry_mir::SignatureType::Bool.canonical(&ctx)
    ));
    let alternatives = types.union(&[yes, no]);
    assert_eq!(types.values(alternatives), types.values(Ty::BOOLEAN));
    assert_eq!(types.union(&[no, yes, no]), alternatives);
    assert_ne!(types.values(yes), types.values(Ty::BOOLEAN));
    assert_eq!(
        types.decide(&[yes], Need::Guest(Ty::BOOLEAN)).access,
        Access::Direct
    );
    assert!(!types.covers(yes, &[no]));
    let t = types.property("tag", yes, false);
    let f = types.property("tag", no, false);
    let add = types.property("add", Ty::NUMBER, false);
    let left = types.object(&[t, add], None);
    let right = types.object(&[f], None);
    let union = types.union(&[right, left]);
    assert_eq!(
        types.literal_context(union, &[(t.name, no)]),
        types.closed_record(right)
    );
    assert_eq!(
        types.literal_context(union, &[(t.name, no), (add.name, Ty::BOTTOM)]),
        None
    );
    for hole in [Ty::NEVER, Ty::BOTTOM] {
        assert_eq!(types.literal_context(union, &[(t.name, hole)]), None);
        assert_eq!(
            types.literal_context(union, &[(t.name, hole), (add.name, hole)]),
            types.closed_record(left)
        );
    }
    let one = types.number_literal(1.0);
    for (n, bound) in [
        (2., Ty::INT32),
        (0., Ty::INT32),
        (-0., Ty::NUMBER),
        (0.5, Ty::NUMBER),
        (f64::from(i32::MIN), Ty::INT32),
        (f64::from(i32::MIN) - 1., Ty::NUMBER),
        (f64::from(i32::MAX), Ty::INT32),
        (f64::from(i32::MAX) + 1., Ty::NUMBER),
        (f64::NAN, Ty::NUMBER),
        (f64::INFINITY, Ty::NUMBER),
    ] {
        let value = types.number_literal(n);
        assert_eq!(types.union(&[value, value]), value);
        let combined = types.union(&[one, value]);
        assert_eq!(types.values(combined), types.values(bound), "{n:?}");
        assert_eq!(
            types.values(value).extend(types.values(one), false),
            types.values(bound)
        );
        assert_eq!(types.union(&[value, one, Ty::NEVER, value]), combined);
        let integer = types.union(&[Ty::INT32, value]);
        assert_eq!(types.values(integer), types.values(bound));
        let fits = bound == Ty::INT32;
        let Storage::Typed(handle) = types.decide(&[one, value], Need::Store).storage.present
        else {
            panic!()
        };
        if fits {
            let integer = perry_mir::integer_domain(&ctx, handle).unwrap();
            assert!(integer.signed() && integer.bits() == 32);
        } else {
            assert_eq!(handle, perry_mir::SignatureType::Number.canonical(&ctx));
        }
        assert_eq!(types.covers(Ty::INT32, &[value]), fits);
        assert_ne!(types.values(bound), types.values(value));
        let access = |ty| types.decide(&[value], Need::Guest(ty)).access;
        assert_eq!(
            access(Ty::INT32),
            if fits {
                Access::Direct
            } else {
                Access::Guard(Ty::INT32)
            }
        );
        assert_eq!(access(Ty::NUMBER), Access::Direct);
        assert_eq!(
            types.decide(&[value], Need::Wit(Ty::INT32)).access,
            Access::Validate(Ty::INT32)
        );
    }
    assert!(types.covers(Ty::NUMBER, &[Ty::INT32]));
    let nested = types.union(&[one, Ty::NULL]);
    let nullable = types.union(&[Ty::INT32, Ty::NULL]);
    let combined = types.union(&[nested, Ty::INT32]);
    assert_eq!(types.values(combined), types.values(nullable));
    let dynamic = types.union(&[nested, Ty::DYNAMIC]);
    assert_eq!(types.values(dynamic), types.values(Ty::DYNAMIC));
    let open = types.union(&[Ty::DYNAMIC, Ty::OPEN]);
    assert_eq!(types.values(open), Values::UNKNOWN);
    let child = types.tuple(&[Ty::NULL, Ty::NULL]);
    let parent = types.tuple(&[child, child]);
    let (a, b) = (types.values(child), types.values(parent));
    let widened = a.extend(b, true);
    assert_eq!(widened, Values::UNKNOWN);
    assert_ne!(b.extend(a, false), Values::UNKNOWN);
    assert!(!widened.is_subset_of(a));
    assert!(matches!(types.decide(&[Ty::OPEN], Need::Guest(child)),
        Decision {storage:perry_mir::Carrier{present:Storage::Typed(h),..}, access:Access::Guard(t)} if t==child && h==perry_mir::SignatureType::Json.canonical(&ctx)));
    let pair = types.union(&[one, yes]);
    assert_eq!(
        types.decide(&[no], Need::Guest(pair)).access,
        Access::Guard(pair)
    );
    let members = types.union(&[child, parent]);
    assert_eq!(types.union(&[members, parent]), members);
    assert_eq!(types.union(&[child, members]), members);
}

#[test]
fn unmatched_parameters_never_consume_a_result() {
    let mut types = TypeTable::fixture();
    let mut signature = |params: &[Ty], result| {
        let params = params
            .iter()
            .map(|&ty| types.property("x", ty, false))
            .collect::<Vec<_>>();
        TyKind::Signature {
            params: types.intern_properties(&params),
            result,
            is_async: false,
            is_generator: false,
        }
    };
    let long = signature(&[Ty::NUMBER, Ty::BOOLEAN], Ty::STRING);
    let short = signature(&[Ty::INT32], Ty::VOID);
    let slots = |signature| match signature {
        TyKind::Signature { params, result, .. } => (types.object_slice(params), result),
        _ => unreachable!(),
    };
    let (a, ar) = slots(long);
    let (b, br) = slots(short);
    assert_eq!(a.len(), 2);
    assert_eq!(b.len(), 1);
    assert!(
        a.iter()
            .zip(b)
            .map(|(x, y)| (x.ty, y.ty))
            .chain([(ar, br)])
            .eq([(Ty::NUMBER, Ty::INT32), (Ty::STRING, Ty::VOID)])
    );
    assert!(
        b.iter()
            .zip(a)
            .map(|(_, x)| x.ty)
            .chain([ar])
            .eq([Ty::NUMBER, Ty::STRING])
    );
}

#[test]
fn closed_results_require_a_discriminant_and_total_payloads() {
    use representation::Label;
    use wit_parser::{Resolve, Type, TypeDefKind};
    let mut resolve = Resolve::default();
    resolve
        .push_str(
            "reply.wit",
            "package example:reply; world api { export read: func() -> result<f64, string>; }",
        )
        .unwrap();
    let (result, _) = resolve
        .types
        .iter()
        .find(|(_, d)| matches!(d.kind, TypeDefKind::Result(_)))
        .unwrap();
    let ctx = Context::new();
    let mut t = TypeTable::new(&ctx);
    let ty = t.wit_type(
        &ctx,
        perry_input::wit::WitValue {
            resolve: &resolve,
            ty: Type::Id(result),
        },
    );
    let perry_mir::Carrier {
        present: Storage::Composite(body),
        absent: None,
    } = t.decide(t.alternatives(&ty), Need::Store).storage
    else {
        panic!()
    };
    let Body::Cases(cases) = &*body else { panic!() };
    assert!(cases.contains(&(Label::Status(false), Some(Ty::STRING))));
    assert!(cases.contains(&(Label::Status(true), Some(Ty::NUMBER))));

    let mut layout =
        crate::engine::construction::Pool::new(crate::engine::layout::Layouts::new(&ctx));
    let result = layout
        .intern(
            &t,
            &Recipes::default(),
            &t.decide(t.alternatives(&ty), Need::Store).storage,
        )
        .unwrap();
    let branches = perry_mir::variant_layout(&ctx, result).unwrap();
    assert_eq!(
        branches.cases(),
        [
            (
                "err".to_owned(),
                Some(perry_mir::SignatureType::String.canonical(&ctx))
            ),
            (
                "ok".to_owned(),
                Some(perry_mir::SignatureType::Number.canonical(&ctx))
            ),
        ]
    );
    let yes = t.boolean_literal(true);
    let no = t.boolean_literal(false);
    let ok = t.property("ok", yes, false);
    let err = t.property("ok", no, false);
    let value = t.property("value", Ty::NUMBER, false);
    let error = t.property("error", Ty::STRING, false);
    let failure = t.object(&[err, error], None);
    let optional = t.property("value", Ty::NUMBER, true);
    let broad = t.property("ok", Ty::BOOLEAN, false);
    for fields in [[ok, optional], [broad, value], [ok, error], [err, value]] {
        let row = t.object(&fields, None);
        assert!(matches!(
            t.decide(&[row, failure], Need::Store).storage,
            perry_mir::Carrier{present:Storage::Composite(body),absent:None} if matches!(&*body, Body::Values(c,_) if c.is_empty())
        ));
    }
}

#[test]
fn record_pairs_match_names_and_keep_unmatched_fields_separate_from_indexes() {
    let ctx = Context::new();
    let mut types = TypeTable::new(&ctx);
    let id = types.property("id", Ty::NUMBER, false);
    let label = types.property("label", Ty::STRING, true);
    let extra = types.property("extra", Ty::BOOLEAN, false);
    let left = types.object(&[id, label], None);
    let right = types.object(&[label, id], None);
    let more = types.object(&[label, extra], None);
    let joined = types.union(&[left, more, Ty::INT32, Ty::NUMBER]);
    let mut layout =
        crate::engine::construction::Pool::new(crate::engine::layout::Layouts::new(&ctx));
    let combined = layout
        .intern(
            &types,
            &Recipes::default(),
            &types
                .decide(types.alternatives(&joined), Need::Store)
                .storage,
        )
        .unwrap();
    combined.deref(&ctx).verify(&ctx).unwrap();
    let sum = perry_mir::variant_layout(&ctx, combined).unwrap();
    let [(num, Some(number)), (obj, Some(record))] = sum.cases() else {
        panic!()
    };
    assert_eq!((num.as_str(), obj.as_str()), ("number", "object"));
    assert_eq!(*number, perry_mir::SignatureType::Number.canonical(&ctx));
    let row = perry_mir::typed::<perry_mir::RecordType>(&ctx, *record).unwrap();
    let record = row.deref(&ctx);
    let fields = record.fields().unwrap();
    assert_eq!(
        fields
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["extra", "id", "label"]
    );
    assert!(
        fields
            .iter()
            .all(|(_, h)| perry_mir::absence(&ctx, *h) == Some(Absence::Undefined))
    );
    let merged = |types: &mut TypeTable, a, b| {
        let joined = types.union(&[a, b]);
        let perry_mir::Carrier {
            present: Storage::Composite(body),
            absent: None,
        } = types
            .decide(types.alternatives(&joined), Need::Store)
            .storage
        else {
            panic!("expected closed record storage")
        };
        let Body::Values(cases, plan) = &*body else {
            panic!()
        };
        assert!(cases.is_empty());
        let fields = plan
            .fields
            .iter()
            .enumerate()
            .map(|(i, f)| ObjectProp {
                name: f.name(),
                optional: plan.optional(i),
                readonly: f.readonly,
                ty: types.intern_alternatives(f.cell().alternatives()),
            })
            .collect::<Vec<_>>();
        types.intern_properties(&fields)
    };
    assert_eq!(
        merged(&mut types, left, right),
        types.closed_record(left).unwrap()
    );
    let missing_label = types.property("label", Ty::NULL, true);
    let missing_id = types.property("id", Ty::NULL, false);
    let a = types.object(&[id, missing_label], None);
    let b = types.object(&[label, missing_id], None);
    for (first, second) in [(a, b), (b, a)] {
        let props = merged(&mut types, first, second);
        let fields = types.object_slice(props);
        for expected in [label, id] {
            let actual = fields.iter().find(|f| f.name == expected.name).unwrap();
            assert_eq!(actual.optional, expected.optional);
            let cases = types.alternatives(&actual.ty);
            assert!(
                cases.contains(&expected.ty),
                "lost present field {expected:?} in {cases:?}"
            );
            assert!(cases.contains(&Ty::NULL), "lost absent field in {cases:?}");
        }
    }

    let more = types.object(&[extra, label, id], None);
    let combined = merged(&mut types, left, more);
    assert!(
        types
            .find_field(&mut Fields::new(), combined, 0, extra.name, Filter::Any)
            .unwrap()
            .optional
    );
    assert_ne!(combined, types.closed_record(left).unwrap());
    let mut required = label;
    required.optional = false;
    required.readonly = true;
    let required = types.object(&[required, id], None);
    let combined = merged(&mut types, left, required);
    let common = types
        .find_field(&mut Fields::new(), combined, 0, label.name, Filter::Any)
        .unwrap();
    assert!(common.optional && common.readonly);
    assert_ne!(types.closed_record(left), types.closed_record(required));

    let a = types.object(&[id, label], Some(Ty::INT32));
    let b = types.object(&[extra, id], Some(Ty::DYNAMIC));
    let TyKind::Indexed {
        props: left,
        index: a_index,
    } = types.kind(a)
    else {
        panic!()
    };
    let TyKind::Indexed {
        props: right,
        index: b_index,
    } = types.kind(b)
    else {
        panic!()
    };
    let mut projected = types.object_slice(left).to_vec();
    let mut pairs = Vec::new();
    for (i, prop) in projected.iter_mut().enumerate() {
        if let Some(target) = types.find_field(&mut Fields::new(), right, i, prop.name, Filter::Any)
        {
            pairs.push((prop.ty, target.ty));
            prop.ty = target.ty;
        }
    }
    pairs.push((a_index, b_index));
    assert_eq!(pairs, [(Ty::NUMBER, Ty::NUMBER), (Ty::INT32, Ty::DYNAMIC)]);
    assert_eq!(
        types.object(&projected, Some(b_index)),
        types.object(&[id, label], Some(Ty::DYNAMIC))
    );
}
