//! Interned solver types, canonical unions, and monotone joins.
mod algebra;
mod fields;
mod functions;
mod idx;
mod joins;
mod literals;
mod objects;
mod records;
mod slots;
pub(super) use slots::placed;
mod unions;
pub(in crate::engine) use objects::Access;
use perry_mir::join::Monotone;
mod rewrite;
pub(super) use rewrite::{ChildPairs, TypeContext};
mod wit;
use super::BitSet;
use crate::{Absence, shapes};
pub(crate) use idx::*;
pub(crate) use literals::comparison;
use perry_hir::types::Type as HirType;
use pliron::context::Context;
use std::cell::Cell;
use std::collections::HashMap;
use unions::insert_type;
pub(crate) use wit::WitView;

struct TypeInfo {
    kind: TyKind,
    /// The type that replaced this one when the objects it names became one.
    current: Cell<Ty>,
    this: Ty,
    seen: Cell<u32>,
    open: bool,
    partial: bool,
    has_type_parameter: bool,
    names_object: bool,
}

#[derive(Default)]
pub(crate) struct TypeTable {
    entries: IdxVec<Ty, TypeInfo>,
    kind_index: HashMap<TyKind, Ty>,
    objects: objects::Objects,
    members: Interned<TypeListId, Box<[Ty]>>,
    properties: Interned<PropertiesId, Box<[ObjectProp]>>,
    cases: Interned<CasesId, Box<[VariantCase]>>,
    names: Interned<NameId, Box<str>>,
    scratch: Vec<Ty>,
    pub(crate) applications: HashMap<shapes::generics::InstanceKey, shapes::generics::Application>,
    wit_shapes: HashMap<wit::WitKey, Ty>,
}

/// An interned list remains immutable while the table grows.
#[derive(Clone, Copy)]
pub(super) struct TypeItem(TypeListId, usize);

impl std::ops::Index<TypeItem> for TypeTable {
    type Output = Ty;
    fn index(&self, TypeItem(list, i): TypeItem) -> &Ty {
        &self.members[list][i]
    }
}

impl Ty {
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
        let mut table = Self {
            kind_index: HashMap::with_capacity(64),
            ..Self::default()
        };
        for kind in INITIAL_KINDS {
            table.intern_kind(kind);
        }
        table
    }

    fn intern_kind(&mut self, kind: TyKind) -> Ty {
        if let Some(&ty) = self.kind_index.get(&kind) {
            return ty;
        }
        let mut open = matches!(kind, TyKind::Bottom | TyKind::Open | TyKind::TypeVar(_));
        let mut partial = matches!(kind, TyKind::Open | TyKind::TypeVar(_));
        let mut names_object = matches!(kind, TyKind::At(_));
        let mut has_type_parameter = matches!(kind, TyKind::TypeVar(_));
        for child in self.children(kind) {
            let info = &self.entries[child];
            has_type_parameter |= info.has_type_parameter;
            if !matches!(kind, TyKind::Signature { .. } | TyKind::Caught(_)) {
                open |= info.open;
                partial |= info.partial;
            }
            names_object |= info.names_object && matches!(kind, TyKind::Union(_));
        }
        let ty = self.entries.next_id();
        self.entries.push(TypeInfo {
            kind,
            current: Cell::new(ty),
            this: ty,
            seen: Cell::default(),
            open,
            partial,
            has_type_parameter,
            names_object,
        });
        self.kind_index.insert(kind, ty);
        if let TyKind::Union(members) = kind
            && names_object
        {
            for &member in &self.members[members] {
                if let TyKind::At(object) = self.entries[member].kind {
                    self.objects.hold(object, ty);
                }
            }
        }
        ty
    }

    pub(crate) fn ids(&self) -> impl Iterator<Item = Ty> + use<> {
        self.entries.ids()
    }

    /// The type that names the same objects now.
    pub(crate) fn canonical(&self, mut ty: Ty) -> Ty {
        loop {
            let next = self.entries[ty].current.get();
            if next == ty {
                return ty;
            }
            let after = self.entries[next].current.get();
            self.entries[ty].current.set(after);
            ty = after;
        }
    }

    /// The form of a type. An object is its location.
    pub(crate) fn form(&self, ty: Ty) -> TyKind {
        self.entries[self.canonical(ty)].kind
    }

    fn choices(&self, ty: Ty) -> (&Ty, TyKind) {
        let info = &self.entries[self.canonical(ty)];
        if info.names_object && matches!(info.kind, TyKind::Union(_)) {
            self.objects.observe(info.this, &info.seen);
        }
        (&info.this, info.kind)
    }

    /// The form of a type, with the current layout of an object.
    pub(crate) fn kind(&self, ty: Ty) -> TyKind {
        match self.choices(ty) {
            (&this, TyKind::At(object)) => {
                self.objects.observe(this, &self.entries[this].seen);
                self.objects.layout(object)
            }
            (_, kind) => kind,
        }
    }
    pub(super) fn items(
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

    pub(crate) fn named(&mut self, ctx: &Context, name: &str) -> Ty {
        self.intern_kind(TyKind::Named(shapes::TypeName::new(ctx, name.into())))
    }

    /// An instance of the built-in class with the prototype `home`.
    pub(crate) fn native(&mut self, home: perry_mir::BuiltinHome) -> Ty {
        self.intern_kind(match home {
            perry_mir::BuiltinHome::RegExpPrototype => TyKind::Regex(Default::default()),
            home => TyKind::Native(home),
        })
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
    pub(crate) fn func(&mut self, identity: FuncIdentity) -> Ty {
        self.intern_kind(TyKind::Func(identity))
    }
    pub(crate) fn class_constructor(&mut self, id: crate::source::ClassId) -> Ty {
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
    pub(crate) fn generic(&mut self, base: shapes::TypeName, args: &[Ty]) -> Ty {
        let args = self.type_list(args);
        self.generic_with_args(base, args)
    }

    pub(super) fn generic_with_args(&mut self, base: shapes::TypeName, args: TypeListId) -> Ty {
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

    /// The slot of an optional field stores `undefined` without its type naming it.
    pub(crate) fn intern_properties(&mut self, props: &[ObjectProp]) -> PropertiesId {
        let mut props = props.to_vec();
        for field in props.iter_mut().filter(|field| field.optional) {
            let present = self
                .partition_absences(field.ty, perry_mir::Absence::Undefined)
                .0;
            if present != Ty::NEVER {
                field.ty = present;
            }
        }
        self.properties.intern(&props)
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
        self.kind(ty).lists().then(|| self.element(ty))
    }
}

pub(in crate::engine) fn numeric_name(name: &str) -> bool {
    name.parse::<f64>().is_ok()
}

impl TypeTable {
    /// Whether the annotation `ty` fixes the layout of what it binds. Values decide the layout
    /// under an open annotation, such as `any`, `object` or `{}`, and one that admits a function.
    pub(crate) fn fixes_layout(&self, ty: Ty) -> bool {
        !self.is_open(ty) && !self.annotates_function(ty)
    }

    pub(in crate::engine) fn literal_context(&self, ty: Ty) -> Option<Ty> {
        self.fixes_layout(ty).then_some(ty)
    }

    pub(crate) fn may_reference(&self, ty: Ty) -> bool {
        self.contents(ty).reference
    }

    pub(crate) fn intern_symbol(&mut self, ctx: &Context, name: shapes::TypeName) -> NameId {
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

    pub(crate) fn integer_domain(&self, ty: Ty) -> Option<perry_mir::Integer> {
        match self.kind(ty) {
            TyKind::Integer(domain) => Some(domain),
            _ => None,
        }
    }

    fn normalize_atom(&self, ty: Ty) -> Ty {
        if ty == Ty::INT32
            || self
                .integer_domain(ty)
                .is_some_and(|domain| domain.bits() < 64)
        {
            Ty::NUMBER
        } else {
            self.widened(ty)
        }
    }

    pub(crate) fn normalize_for_storage(&mut self, ty: Ty) -> Ty {
        let TyKind::Union(span) = self.kind(ty) else {
            return self.normalize_atom(ty);
        };
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        for &m in self.ty_slice(span) {
            insert_type(&mut flat, self.normalize_atom(m));
        }
        let res = unions::intern(self, &flat);
        self.scratch = flat;
        res
    }

    pub(crate) fn may_be_undefined(&self, ty: Ty) -> bool {
        self.may_be_absent(ty, Absence::Undefined)
    }

    pub(in crate::engine) fn may_be_absent(&self, ty: Ty, states: Absence) -> bool {
        self.alternatives(ty).iter().any(|&member| {
            matches!(
                self.kind(member),
                TyKind::Dynamic
                    | TyKind::Open
                    | TyKind::Bottom
                    | TyKind::Caught(_)
                    | TyKind::BoxedReason
                    | TyKind::TypeVar(_)
                    | TyKind::WitCarrier(_)
            ) || member.absence_in(states).is_some()
        })
    }

    pub(crate) fn with_absences(&mut self, ty: Ty, states: impl Into<Option<Absence>>) -> Ty {
        fields::with_absences(self, ty, states.into())
    }

    pub(crate) fn exclude_absences(&mut self, ty: Ty, excluded: Absence) -> Ty {
        self.partition_absences(ty, excluded).0
    }

    pub(crate) fn children(&self, kind: TyKind) -> impl Iterator<Item = Ty> {
        let (items, properties, last) = kind.components(self);
        let cases = match kind {
            TyKind::Variant(id) => self.variant_cases(id),
            _ => &[],
        };
        items
            .iter()
            .copied()
            .chain(properties.iter().map(|p| p.ty))
            .chain(cases.iter().filter_map(|(_, ty)| *ty))
            .chain(last)
    }

    fn stores_children(kind: TyKind) -> bool {
        !matches!(
            kind,
            TyKind::Signature { .. } | TyKind::Variant(_) | TyKind::Caught(_)
        )
    }

    pub(crate) fn is_open(&self, ty: Ty) -> bool {
        self.entries[self.canonical(ty)].open
    }

    pub(in crate::engine) fn is_partial(&self, ty: Ty) -> bool {
        self.entries[self.canonical(ty)].partial
    }

    pub(crate) fn is_json_encodable_union(&self, ty: Ty) -> bool {
        let TyKind::Union(_) = self.kind(ty) else {
            return false;
        };
        let mut present = (self.alternatives(ty).iter()).filter(|ty| ty.absence().is_none());
        present.nth(1).is_some()
            && !self.holds(ty, &mut |types, ty| match types.kind(ty) {
                TyKind::Object { props, index } => {
                    types.object_slice(props).is_empty() && index.is_none()
                }
                TyKind::Null
                | TyKind::Void
                | TyKind::Boolean
                | TyKind::Number
                | TyKind::Int32
                | TyKind::String
                | TyKind::Dynamic
                | TyKind::Literal(_)
                | TyKind::Array(_)
                | TyKind::Tuple(_)
                | TyKind::Union(_) => false,
                _ => true,
            })
    }

    /// Whether inference can still refine a slot of `ty` that holds nothing yet.
    pub(crate) fn is_unsettled(&self, ty: Ty) -> bool {
        self.holds(ty, &mut |types, ty| types.is_open(ty))
    }

    pub(crate) fn is_promise_ty(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::Union(span) => self.ty_slice(span).iter().any(|&m| self.is_promise_ty(m)),
            kind => kind.is_promise(),
        }
    }

    /// An explicit type argument. Its `any` holds any value.
    pub(crate) fn type_argument(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        ty: &HirType,
    ) -> Ty {
        let ty = self.intern_hir(ctx, decls, ty, true);
        self.dynamic_any(ty)
    }

    pub(crate) fn intern_hir(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        ty: &HirType,
        explicit: bool,
    ) -> Ty {
        if let Some(ty) = Ty::primitive(ty) {
            return ty;
        }
        match ty {
            HirType::Unknown if explicit => Ty::DYNAMIC,
            HirType::TypeVar(name) => {
                self.intern_kind(TyKind::TypeVar(shapes::TypeName::new(ctx, name.clone())))
            }
            HirType::StringLiteral(value) => self.literal(ctx, value),
            HirType::Named(name) => {
                let id = shapes::TypeName::new(ctx, name.clone());
                if let Some(home) = perry_mir::BuiltinHome::class(name)
                    && decls.unshadowed(id)
                {
                    return self.native(home);
                }
                if let Some(domain) = decls.integer_spec(ctx, id) {
                    return self.intern_kind(TyKind::Integer(domain));
                }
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
                        let ty = self.intern_hir(ctx, decls, ty, explicit);
                        self.property(name, ty, *optional)
                    })
                    .collect();
                let params = self.intern_properties(&params);
                let result = self.intern_hir(ctx, decls, &signature.return_type, explicit);
                self.intern_kind(TyKind::Signature {
                    params,
                    result,
                    is_async: signature.is_async,
                    is_generator: signature.is_generator,
                })
            }
            HirType::Array(i) => {
                let t = self.intern_hir(ctx, decls, i, explicit);
                self.array(t)
            }
            HirType::Promise(i) => {
                let t = self.intern_hir(ctx, decls, i, explicit);
                self.promise(t)
            }
            HirType::Tuple(v) => {
                let items: Vec<Ty> = v
                    .iter()
                    .map(|i| self.intern_hir(ctx, decls, i, explicit))
                    .collect();
                self.tuple(&items)
            }
            HirType::Union(v) => {
                let items: Vec<Ty> = v
                    .iter()
                    .map(|m| self.intern_hir(ctx, decls, m, explicit))
                    .collect();
                self.union(&items)
            }
            HirType::Generic { base, type_args } => {
                let base_id = shapes::TypeName::new(ctx, base.clone());
                let args: Vec<Ty> = type_args
                    .iter()
                    .map(|a| self.intern_hir(ctx, decls, a, explicit))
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
                            ty: self.intern_hir(ctx, decls, &info.ty, explicit),
                            optional: info.optional,
                            readonly: info.readonly,
                        })
                    })
                    .collect();
                let index = obj
                    .index_signature
                    .as_deref()
                    .map(|i| self.intern_hir(ctx, decls, i, explicit));
                self.object(&props, index)
            }
            _ => Ty::OPEN,
        }
    }

    pub(crate) fn substitute(&mut self, ty: Ty, bindings: &[(shapes::TypeName, Ty)]) -> Ty {
        if bindings.is_empty() {
            return ty;
        }
        self.substitute_with(ty, |_, name| {
            bindings.iter().find(|(p, _)| *p == name).map(|&(_, ty)| ty)
        })
    }
    pub(super) fn substitute_with(
        &mut self,
        ty: Ty,
        binding: impl Fn(&Self, shapes::TypeName) -> Option<Ty>,
    ) -> Ty {
        self.rewrite(ty, &mut |types, ty| match types.kind(ty) {
            TyKind::TypeVar(name) | TyKind::Named(name) => binding(types, name),
            _ => None,
        })
    }

    pub(super) fn rewrite(
        &mut self,
        ty: Ty,
        replace: &mut impl FnMut(&mut TypeTable, Ty) -> Option<Ty>,
    ) -> Ty {
        if let Some(bound) = replace(self, ty) {
            return bound;
        }
        self.map_children(ty, |table, child| table.rewrite(child, replace))
    }

    /// Whether the description `haystack` names `needle`, outside the layouts of objects.
    pub(crate) fn contains_ty(&self, haystack: Ty, needle: Ty) -> bool {
        let needle = self.canonical(needle);
        self.reaches(haystack, Self::form, &mut |_, ty| ty == needle)
    }
}

pub(crate) fn func_tag(ident: FuncIdentity) -> String {
    match ident.capture_owner {
        CaptureOwner::None => format!("fn_{}", ident.template.index()),
        CaptureOwner::Instance(owner) => format!("fn_{}_{}", ident.template.index(), owner.index()),
        CaptureOwner::Template(owner, None) => {
            format!("fn_{}_t{}", ident.template.index(), owner.index())
        }
        CaptureOwner::Template(owner, Some(receiver)) => {
            let (kind, id) = match receiver {
                Receiver::Class(id) => ("c", id.index()),
                Receiver::Object(ty) => ("o", ty.index()),
            };
            format!(
                "fn_{}_t{}_{kind}{id}",
                ident.template.index(),
                owner.index()
            )
        }
    }
}

#[test]
fn scalar_bounds_preserve_bits_and_context() {
    let ctx = Context::new();
    let world = crate::wit::WorldTypes::default();
    let declarations =
        shapes::Declarations::new(&ctx, &[], &[], &[], &[], &world, &Default::default()).unwrap();
    let mut types = TypeTable::new();
    let yes = types.boolean_literal(true);
    let no = types.boolean_literal(false);
    assert_eq!(
        types.normalize_for_storage(yes),
        Ty::BOOLEAN,
        "unwidened boolean literal"
    );
    assert_eq!(
        types.join(yes, no),
        Ty::BOOLEAN,
        "lost the false alternative"
    );
    assert_eq!(types.union(&[no, yes, no]), Ty::BOOLEAN);
    assert!(!types.accepts(Ty::BOOLEAN, yes));
    assert!(types.accepts_result(&ctx, &declarations, Ty::BOOLEAN, yes));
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
        assert_eq!(types.join(one, value), bound, "{n:?}");
        assert_eq!(types.union(&[value, one, Ty::NEVER, value]), bound);
        assert_eq!(types.join(Ty::INT32, value), bound);
        let fits = bound == Ty::INT32;
        assert_eq!(types.covers_alternatives(Ty::INT32, value), fits);
        assert!(!types.accepts(bound, value));
        let mut accepts = |ty| types.accepts_result(&ctx, &declarations, ty, value);
        assert_eq!(accepts(Ty::INT32), fits);
        assert!(accepts(Ty::NUMBER));
    }
    assert!(types.covers_alternatives(Ty::NUMBER, Ty::INT32));
    let nested = types.union(&[one, Ty::NULL]);
    let nullable = types.union(&[Ty::INT32, Ty::NULL]);
    assert_eq!(types.join(nested, Ty::INT32), nullable);
    assert_eq!(types.join(nested, Ty::DYNAMIC), Ty::DYNAMIC);
    assert_eq!(types.join(Ty::DYNAMIC, Ty::OPEN), Ty::OPEN);
}
