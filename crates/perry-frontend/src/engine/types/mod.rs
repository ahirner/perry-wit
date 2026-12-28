//! Immutable type IDs, alternative sets and projections.
mod choice;
pub(super) mod context;
mod fields;
mod functions;
mod idx;
mod literals;
mod records;
pub(crate) use records::Record;
mod representation;
pub(crate) use choice::{Access, Body, Decision, Need, Storage};
mod unions;
mod values;
use perry_mir::join::Monotone;
mod wit;
use super::BitSet;
use crate::{Absence, TypeName};
pub(crate) use idx::*;
pub(crate) use literals::comparison;
use perry_hir::types::Type as HirType;
use pliron::context::Context;
use std::collections::HashMap;
use unions::insert_type;
pub(crate) use wit::WitView;

#[derive(Default)]
pub(crate) struct TypeTable {
    entries: Interned<Ty, TyKind>,
    members: Interned<TypeListId, Box<[Ty]>>,
    properties: Interned<PropertiesId, Box<[ObjectProp]>>,
    cases: Interned<CasesId, Box<[VariantCase]>>,
    names: Interned<NameId, Box<str>>,
    scratch: Vec<Ty>,
    wit_shapes: HashMap<wit::WitKey, Ty>,
}

/// An interned list remains immutable while the table grows.
#[derive(Clone, Copy)]
pub(crate) struct TypeItem(TypeListId, usize);

impl std::ops::Index<TypeItem> for TypeTable {
    type Output = Ty;
    fn index(&self, TypeItem(list, i): TypeItem) -> &Ty {
        &self.members[list][i]
    }
}

impl Ty {
    fn absence_in(self, states: Absence) -> Option<Absence> {
        self.absence().filter(|s| s.is_subset_of(states))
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
    pub(crate) fn new() -> Self {
        let mut table = Self::default();
        for kind in INITIAL_KINDS {
            table.intern_kind(kind);
        }
        table
    }

    pub(crate) fn kind(&self, ty: Ty) -> TyKind {
        self.entries[ty]
    }
    pub(crate) fn items(
        &self,
        list: TypeListId,
    ) -> impl ExactSizeIterator<Item = TypeItem> + Clone + use<> {
        (0..self.members[list].len()).map(move |i| TypeItem(list, i))
    }
    pub(crate) fn tuple_slice(&self, ty: Ty) -> &[Ty] {
        match self.kind(ty) {
            TyKind::Tuple(span) => self.ty_slice(span),
            _ => &[],
        }
    }
    pub(crate) fn variant_cases(&self, id: CasesId) -> &[VariantCase] {
        &self.cases[id]
    }
    pub(crate) fn object_slice(&self, id: PropertiesId) -> &[ObjectProp] {
        &self.properties[id]
    }

    pub(crate) fn named_field(
        &self,
        props: PropertiesId,
        position: usize,
        name: &str,
    ) -> Option<(usize, &ObjectProp)> {
        let id = match self.object_slice(props).get(position) {
            Some(field) if self.name_str(field.name) == name => field.name,
            _ => self.names.id(name)?,
        };
        self.matching_field(props, position, id)
    }

    pub(crate) fn matching_field(
        &self,
        props: PropertiesId,
        position: usize,
        name: NameId,
    ) -> Option<(usize, &ObjectProp)> {
        let fields = self.object_slice(props);
        let at = records::field_index(fields, position, name)?;
        Some((at, &fields[at]))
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
    pub(crate) fn caught_value(&mut self, reason: Ty) -> Ty {
        self.intern_kind(TyKind::Caught(reason))
    }

    pub(crate) fn caught_reason(&self, ty: Ty) -> Option<Ty> {
        match self.kind(ty) {
            TyKind::Caught(reason) => Some(reason),
            _ => None,
        }
    }

    pub(crate) fn regex(&mut self, shape: perry_mir::RegexShape) -> Ty {
        self.intern_kind(TyKind::Regex(shape))
    }
    pub(crate) fn array(&mut self, element: Ty) -> Ty {
        self.intern_kind(TyKind::Array(element))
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

    pub(crate) fn class_inst(&mut self, inst: ClassInstId) -> Ty {
        self.intern_kind(TyKind::ClassInst(inst))
    }

    pub(crate) fn type_list(&mut self, items: &[Ty]) -> TypeListId {
        self.members.intern(items)
    }

    pub(crate) fn tuple(&mut self, items: &[Ty]) -> Ty {
        let span = self.type_list(items);
        self.intern_kind(TyKind::Tuple(span))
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
            TyKind::Object { props, index: None } => Some(props),
            _ => None,
        }
    }

    pub(crate) fn intern_properties(&mut self, props: &[ObjectProp]) -> PropertiesId {
        self.properties.intern(props)
    }

    pub(crate) fn record_type(&mut self, props: PropertiesId) -> Ty {
        self.intern_kind(TyKind::Object { props, index: None })
    }

    pub(crate) fn object(&mut self, props: &[ObjectProp], index: Option<Ty>) -> Ty {
        let props = self.intern_properties(props);
        self.intern_kind(TyKind::Object { props, index })
    }

    /// The element type of an array, or the union of the elements of a tuple.
    pub(crate) fn listed(&mut self, ty: Ty) -> Option<Ty> {
        match self.kind(ty) {
            TyKind::Array(element) => Some(element),
            TyKind::Tuple(span) => Some(self.union_span(span)),
            _ => None,
        }
    }
}

pub(in crate::engine) fn numeric_name(name: &str) -> bool {
    name.parse::<f64>().is_ok()
}

impl TypeTable {
    /// Whether the annotation `ty` fixes the layout of what it binds. Values decide the layout
    /// under an open annotation, such as `any`, `object` or `{}`, and one that admits a function.
    pub(crate) fn intern_symbol(&mut self, ctx: &Context, name: TypeName) -> NameId {
        self.intern_name(name.get(ctx))
    }

    pub(crate) fn bytes(&self, name: NameId) -> &[u8] {
        self.name_str(name).as_bytes()
    }
    pub(crate) fn numeric(&self, name: NameId) -> bool {
        numeric_name(self.name_str(name))
    }

    pub(crate) fn ty_slice(&self, span: TypeListId) -> &[Ty] {
        &self.members[span]
    }

    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        self.partition_absences(ty, Absence::Both)
    }

    pub(crate) fn with_absences(&mut self, ty: Ty, states: impl Into<Option<Absence>>) -> Ty {
        match states.into() {
            None => ty,
            _ if ty == Ty::BOTTOM => ty,
            Some(Absence::Undefined) => self.union(&[ty, Ty::VOID]),
            Some(Absence::Null) => self.union(&[ty, Ty::NULL]),
            Some(Absence::Both) => self.union(&[ty, Ty::VOID, Ty::NULL]),
        }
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

    pub(crate) fn is_promise_ty(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::Union(span) => self.ty_slice(span).iter().any(|&m| self.is_promise_ty(m)),
            kind => kind.is_promise(),
        }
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
            HirType::Named(name) => {
                let id = TypeName::new(ctx, name.clone());
                self.wit_shapes
                    .get(&wit::WitKey::Local(id))
                    .copied()
                    .unwrap_or_else(|| self.intern_kind(TyKind::Named(id)))
            }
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
    let free = &BitSet::default();
    let mut types = TypeTable::new();
    let yes = types.boolean_literal(true);
    let no = types.boolean_literal(false);
    assert!(matches!(
        types.decide(&[yes], Need::Store, free).storage,
        Storage::Present(Body::One(Ty::BOOLEAN), None)
    ));
    let alternatives = types.join(yes, no);
    assert_eq!(types.values(alternatives), types.values(Ty::BOOLEAN));
    assert_eq!(types.union(&[no, yes, no]), alternatives);
    assert_ne!(types.values(yes), types.values(Ty::BOOLEAN));
    assert_eq!(
        types.decide(&[yes], Need::Guest(Ty::BOOLEAN), free).access,
        Access::Direct
    );
    assert!(!types.covers_alternatives(yes, no));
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
        assert_eq!(types.join(value, value), value);
        let combined = types.join(one, value);
        assert_eq!(types.values(combined), types.values(bound), "{n:?}");
        assert_eq!(
            types.values(value).extend(types.values(one), false),
            types.values(bound)
        );
        assert_eq!(types.union(&[value, one, Ty::NEVER, value]), combined);
        let integer = types.join(Ty::INT32, value);
        assert_eq!(types.values(integer), types.values(bound));
        let fits = bound == Ty::INT32;
        assert_eq!(types.covers_alternatives(Ty::INT32, value), fits);
        assert_ne!(types.values(bound), types.values(value));
        let access = |ty| types.decide(&[value], Need::Guest(ty), free).access;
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
            types.decide(&[value], Need::Wit(Ty::INT32), free).access,
            Access::Validate(Ty::INT32)
        );
    }
    assert!(types.covers_alternatives(Ty::NUMBER, Ty::INT32));
    let nested = types.union(&[one, Ty::NULL]);
    let nullable = types.union(&[Ty::INT32, Ty::NULL]);
    let combined = types.join(nested, Ty::INT32);
    assert_eq!(types.values(combined), types.values(nullable));
    let dynamic = types.join(nested, Ty::DYNAMIC);
    assert_eq!(types.values(dynamic), types.values(Ty::DYNAMIC));
    let open = types.join(Ty::DYNAMIC, Ty::OPEN);
    assert_eq!(types.values(open), Values::UNKNOWN);
    let child = types.tuple(&[Ty::NULL, Ty::NULL]);
    let parent = types.tuple(&[child, child]);
    let (a, b) = (types.values(child), types.values(parent));
    let widened = a.extend(b, true);
    assert_eq!(widened, Values::UNKNOWN);
    assert_ne!(b.extend(a, false), Values::UNKNOWN);
    assert!(!widened.is_subset_of(a));
    assert!(
        matches!(types.decide(&[Ty::OPEN], Need::Guest(child), free),
        Decision {storage:Storage::General, access:Access::Guard(t)} if t==child)
    );
    let pair = types.union(&[one, yes]);
    assert_eq!(
        types.decide(&[no], Need::Guest(pair), free).access,
        Access::Guard(pair)
    );
    let members = types.join(child, parent);
    assert_eq!(types.join(members, parent), members);
    assert_eq!(types.join(child, members), members);
}

#[test]
fn unmatched_parameters_never_consume_a_result() {
    let mut types = TypeTable::new();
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
    let mut t = TypeTable::new();
    let ty = t.wit_type(
        &Context::new(),
        perry_input::wit::WitValue {
            resolve: &resolve,
            ty: Type::Id(result),
        },
        WitView::Definition,
    );
    let free = &BitSet::default();
    let Storage::Present(Body::Cases(cases), None) =
        t.decide(t.alternatives(&ty), Need::Store, free).storage
    else {
        panic!()
    };
    assert!(cases.contains(&(Label::Status(false), Some(Ty::STRING))));
    assert!(cases.contains(&(Label::Status(true), Some(Ty::NUMBER))));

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
            t.decide(&[row, failure], Need::Store, free).storage,
            Storage::Present(Body::Record(_), None)
        ));
    }
}

#[test]
fn record_pairs_match_names_and_keep_unmatched_fields_separate_from_indexes() {
    let mut types = TypeTable::new();
    let id = types.property("id", Ty::NUMBER, false);
    let label = types.property("label", Ty::STRING, true);
    let extra = types.property("extra", Ty::BOOLEAN, false);
    let left = types.object(&[id, label], None);
    let right = types.object(&[label, id], None);
    let merged = |types: &mut TypeTable, a, b| {
        let joined = types.join(a, b);
        let Storage::Present(Body::Record(plan), None) = types
            .decide(types.alternatives(&joined), Need::Store, &BitSet::default())
            .storage
        else {
            panic!("expected closed record storage")
        };
        let fields = plan
            .fields
            .iter()
            .enumerate()
            .map(|(i, f)| ObjectProp {
                name: f.name,
                optional: plan.optional(i),
                readonly: f.readonly,
                ty: types.intern_alternatives(&f.alternatives),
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
            .matching_field(combined, 0, extra.name)
            .unwrap()
            .1
            .optional
    );
    assert_ne!(combined, types.closed_record(left).unwrap());
    let mut required = label;
    required.optional = false;
    required.readonly = true;
    let required = types.object(&[required, id], None);
    let combined = merged(&mut types, left, required);
    let common = types.matching_field(combined, 0, label.name).unwrap().1;
    assert!(common.optional && common.readonly);
    assert_ne!(types.closed_record(left), types.closed_record(required));

    let a = types.object(&[id, label], Some(Ty::INT32));
    let b = types.object(&[extra, id], Some(Ty::DYNAMIC));
    let TyKind::Object {
        props: left,
        index: Some(a_index),
    } = types.kind(a)
    else {
        panic!()
    };
    let TyKind::Object {
        props: right,
        index: Some(b_index),
    } = types.kind(b)
    else {
        panic!()
    };
    let mut projected = types.object_slice(left).to_vec();
    let mut pairs = Vec::new();
    for (i, prop) in projected.iter_mut().enumerate() {
        if let Some((_, target)) = types.matching_field(right, i, prop.name) {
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
