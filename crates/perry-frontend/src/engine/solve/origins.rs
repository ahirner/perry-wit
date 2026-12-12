//! Reference facts live on value locations. Layout representatives never enter a set of objects.
use super::*;
use crate::engine::types::{ExprIdx, NameId, OriginId};
use indexmap::IndexSet;

mod apply;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Value {
    pub(super) ty: Ty,
    pub(super) refs: Refs,
}

impl Value {
    pub(super) fn pending(ty: Ty) -> Self {
        Self {
            ty,
            refs: Refs::Pending,
        }
    }

    pub(super) fn scalar(ty: Ty) -> Self {
        Self {
            ty,
            refs: Refs::EMPTY,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Refs {
    #[default]
    Pending,
    Known(Members),
    Open(Members),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Members {
    Empty,
    One(OriginId),
    Set(u32),
}

impl Refs {
    pub(super) const EMPTY: Self = Self::Known(Members::Empty);
    pub(super) const UNKNOWN: Self = Self::Open(Members::Empty);

    pub(super) fn one(id: OriginId) -> Self {
        Self::Known(Members::One(id))
    }

    pub(super) fn is_open(self) -> bool {
        matches!(self, Self::Open(_))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Selector {
    Field(NameId),
    Item(usize),
    Element,
    Index,
    Fulfilled,
    Rejected,
    Capture(LocalIdx),
    Environment(TemplateId),
    This,
    Any,
}

impl Selector {
    fn overlaps(self, other: Self) -> bool {
        use Selector::*;
        self == other
            || matches!(
                (self, other),
                (Any, _)
                    | (_, Any)
                    | (Item(_), Element)
                    | (Element, Item(_))
                    | (Field(_), Index)
                    | (Index, Field(_))
            )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Port {
    Parameter(usize),
    Receiver,
    Environment(TemplateId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Operation {
    Expression(ExprIdx),
    Generated(Option<ExprIdx>, Runtime),
    Frame,
    Rest,
    Promise,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Edge {
    caller: InstanceId,
    operation: Operation,
    role: usize,
    target: InstanceId,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Site {
    owner: InstanceId,
    operation: Operation,
    context: [Option<u32>; 2],
}

impl Site {
    fn new(owner: InstanceId, operation: Operation) -> Self {
        Self {
            owner,
            operation,
            context: [None; 2],
        }
    }

    fn import(self, edge: u32) -> Self {
        Self {
            context: [Some(edge), self.context[0]],
            ..self
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Origin {
    Input(InstanceId, Port),
    Alloc(Site),
    Load(Site, Selector),
}

struct Object {
    name: Origin,
    slots: Vec<(Selector, LocId)>,
}

#[derive(Default)]
pub(super) struct Origins {
    ids: HashMap<Origin, OriginId>,
    objects: IdxVec<OriginId, Object>,
    sets: IndexSet<Box<[OriginId]>>,
    effects: HashMap<InstanceId, Vec<(OriginId, Selector, LocId)>>,
    edges: IndexSet<Edge>,
    bases: HashMap<OriginId, LocId>,
    images: HashMap<(u32, OriginId), LocId>,
}

impl Origins {
    pub(super) fn sizes(&self) -> [usize; 7] {
        [
            self.ids.len(),
            self.sets.len(),
            self.objects.iter().map(|o| o.slots.len()).sum(),
            self.effects.values().map(Vec::len).sum(),
            self.edges.len(),
            self.bases.len(),
            self.images.len(),
        ]
    }

    fn intern(&mut self, name: Origin) -> OriginId {
        *self.ids.entry(name).or_insert_with(|| {
            self.objects.push(Object {
                name,
                slots: Vec::new(),
            })
        })
    }

    fn input(&mut self, owner: InstanceId, port: Port) -> Refs {
        Refs::one(self.intern(Origin::Input(owner, port)))
    }

    fn outward(&self, base: OriginId) -> Option<InstanceId> {
        match self.objects[base].name {
            Origin::Input(owner, _) => Some(owner),
            Origin::Load(site, _) => {
                Some(site.context[0].map_or(site.owner, |edge| self.edges[edge as usize].caller))
            }
            Origin::Alloc(_) => None,
        }
    }

    pub(super) fn members<'a>(&'a self, refs: &'a Refs) -> &'a [OriginId] {
        let (Refs::Known(members) | Refs::Open(members)) = refs else {
            return &[];
        };
        match members {
            Members::Empty => &[],
            Members::One(id) => std::slice::from_ref(id),
            Members::Set(index) => &self.sets[*index as usize],
        }
    }

    pub(super) fn join(&mut self, a: Refs, b: Refs) -> Refs {
        if a == b || b == Refs::Pending || (b == Refs::EMPTY && a != Refs::Pending) {
            return a;
        }
        if matches!(a, Refs::Pending | Refs::EMPTY) {
            return b;
        }
        let (left, right) = (self.members(&a), self.members(&b));
        let members = if left.is_empty() || right.is_empty() || left == right {
            let refs = if left.is_empty() { b } else { a };
            match refs {
                Refs::Known(m) | Refs::Open(m) => m,
                Refs::Pending => unreachable!(),
            }
        } else {
            let mut merged = Vec::with_capacity(left.len() + right.len());
            merged.extend_from_slice(left);
            merged.extend_from_slice(right);
            merged.sort_unstable();
            merged.dedup();
            let index = self
                .sets
                .get_index_of(merged.as_slice())
                .unwrap_or_else(|| self.sets.insert_full(merged.into_boxed_slice()).0);
            Members::Set(index as u32)
        };
        if a.is_open() || b.is_open() {
            Refs::Open(members)
        } else {
            Refs::Known(members)
        }
    }
}

impl Facts {
    /// Read a completed projection without creating facts. A free input has no
    /// checking evidence here, except for the unique module frame.
    pub(super) fn written_elements(
        &self,
        types: &mut TypeTable,
        init: InstanceId,
        refs: Refs,
    ) -> Option<Ty> {
        let origins = &self.origins;
        let mut element = Ty::BOTTOM;
        if refs.is_open() {
            return None;
        }
        for &origin in origins.members(&refs) {
            let objects = match origins.objects[origin].name {
                Origin::Alloc(_) => Refs::one(origin),
                Origin::Load(_, key) => {
                    let bases = self.values[origins.bases[&origin]].refs;
                    let Refs::Known(Members::One(base)) = bases else {
                        return None;
                    };
                    if !matches!(
                        origins.objects[base].name,
                        Origin::Input(_, Port::Environment(TemplateId::INIT))
                    ) {
                        return None;
                    }
                    let frame = origins
                        .ids
                        .get(&Origin::Alloc(Site::new(init, Operation::Frame)))?;
                    let (_, slot) = origins.objects[*frame]
                        .slots
                        .iter()
                        .find(|(k, _)| *k == key)?;
                    self.values[*slot].refs
                }
                Origin::Input(..) => return None,
            };
            if objects.is_open() || origins.members(&objects).is_empty() {
                return None;
            }
            for &object in origins.members(&objects) {
                if !matches!(origins.objects[object].name, Origin::Alloc(_)) {
                    return None;
                }
                for &(key, slot) in &origins.objects[object].slots {
                    if key.overlaps(Selector::Element) {
                        element = types.join(element, self.values[slot].ty);
                    }
                }
            }
        }
        (element != Ty::BOTTOM).then_some(element)
    }

    fn slot(&mut self, base: OriginId, key: Selector) -> LocId {
        if let Some(&(_, loc)) = self.origins.objects[base]
            .slots
            .iter()
            .find(|(k, _)| *k == key)
        {
            return loc;
        }
        let loc = self.alloc(Ty::BOTTOM);
        self.origins.objects[base].slots.push((key, loc));
        loc
    }

    pub(super) fn write_refs(&mut self, loc: LocId, refs: Refs) -> bool {
        debug_assert_eq!(loc, self.resolve(loc).0);
        let old = self.values[loc].refs;
        let next = self.origins.join(old, refs);
        if old == next {
            return false;
        }
        self.values[loc].refs = next;
        self.mark(Fact::Storage(loc));
        true
    }

    pub(super) fn store(
        &mut self,
        types: &mut TypeTable,
        bases: Refs,
        key: Selector,
        value: Value,
    ) {
        if value.ty == Ty::BOTTOM && value.refs == Refs::Pending {
            return;
        }
        for i in 0..self.origins.members(&bases).len() {
            let base = self.origins.members(&bases)[i];
            let slot = self.slot(base, key);
            let first = self.values[slot] == Value::pending(Ty::BOTTOM);
            self.write(types, slot, value.ty);
            self.write_refs(slot, value.refs);
            if first {
                self.mark(Fact::Origin(base));
                if let Some(owner) = self.origins.outward(base) {
                    self.origins
                        .effects
                        .entry(owner)
                        .or_default()
                        .push((base, key, slot));
                    self.mark(Fact::Effects(owner));
                }
            }
        }
    }

    fn load(
        &mut self,
        subscriptions: &mut Subscriptions,
        reader: InstanceId,
        site: Site,
        bases: Refs,
        key: Selector,
    ) -> Refs {
        let mut result = if bases.is_open() {
            Refs::UNKNOWN
        } else {
            Refs::Pending
        };
        let mut pending = Refs::Pending;
        for i in 0..self.origins.members(&bases).len() {
            let base = self.origins.members(&bases)[i];
            if self.origins.outward(base).is_some() {
                pending = self.origins.join(pending, Refs::one(base));
            }
            self.slot(base, key);
            subscriptions.read(reader, Fact::Origin(base));
            for j in 0..self.origins.objects[base].slots.len() {
                let (stored, loc) = self.origins.objects[base].slots[j];
                if key.overlaps(stored) {
                    subscriptions.read(reader, Fact::Storage(loc));
                    result = self.origins.join(result, self.values[loc].refs);
                }
            }
        }
        if pending != Refs::Pending {
            let load = self.origins.intern(Origin::Load(site, key));
            let loc = if let Some(&loc) = self.origins.bases.get(&load) {
                loc
            } else {
                let loc = self.alloc(Ty::BOTTOM);
                self.origins.bases.insert(load, loc);
                loc
            };
            self.write_refs(loc, pending);
            result = self.origins.join(result, Refs::one(load));
        }
        result
    }
}

impl TypeTable {
    pub(super) fn may_reference(&self, ty: Ty) -> bool {
        self.alternatives(&ty).iter().any(|&item| {
            !matches!(
                self.kind(item),
                TyKind::Void
                    | TyKind::Null
                    | TyKind::Never
                    | TyKind::Boolean
                    | TyKind::BooleanLiteral(_)
                    | TyKind::Number
                    | TyKind::NumberLiteral(_)
                    | TyKind::Int32
                    | TyKind::Integer(_)
                    | TyKind::BigInt
                    | TyKind::String
                    | TyKind::Literal(_)
                    | TyKind::Symbol
            )
        })
    }
}

impl<'h> Solver<'h, '_> {
    /// Operands are the evaluated values of this invocation of evaluate_body.
    /// No lookup re-evaluates an expression or infers identity from its type.
    pub(super) fn operand(&self, expr: &Expr) -> Value {
        self.index
            .expressions
            .index(expr)
            .and_then(|id| self.operands.get(&id))
            .copied()
            .unwrap_or(Value::pending(Ty::BOTTOM))
    }

    pub(super) fn project(
        &mut self,
        owner: InstanceId,
        expr: &Expr,
        bases: Refs,
        key: Selector,
    ) -> Refs {
        let Some(index) = self.index.expressions.index(expr) else {
            return Refs::UNKNOWN;
        };
        self.load(Site::new(owner, Operation::Expression(index)), bases, key)
    }

    fn load(&mut self, site: Site, bases: Refs, key: Selector) -> Refs {
        self.facts
            .load(&mut self.subscriptions, site.owner, site, bases, key)
    }

    fn environment(&mut self, inst: InstanceId, owner: TemplateId) -> Refs {
        if self.instances[inst].template == owner {
            Refs::one(
                self.facts
                    .origins
                    .intern(Origin::Alloc(Site::new(inst, Operation::Frame))),
            )
        } else {
            self.facts.origins.input(inst, Port::Environment(owner))
        }
    }

    fn closure_refs(&mut self, site: Site) -> Refs {
        let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
        let Operation::Expression(expr) = site.operation else {
            unreachable!()
        };
        if let Some(SiteResolution::Closure(identity) | SiteResolution::Boxed { identity, .. }) =
            self.inst_sites[site.owner]
                .get(expr)
                .and_then(|e| e.resolution)
        {
            let view = self.index.view(identity.template);
            for &id in view.captures {
                let Some(local) = self.index.local_idx(id) else {
                    continue;
                };
                let owner = self.index.locals.rows[local].owner;
                if owner != TemplateId::INIT {
                    let refs = self.environment(site.owner, owner);
                    self.facts.store(
                        self.types,
                        base,
                        Selector::Environment(owner),
                        Value {
                            ty: Ty::DYNAMIC,
                            refs,
                        },
                    );
                }
            }
            if view.captures_this {
                let refs = self.receiver_refs(site);
                self.facts.store(
                    self.types,
                    base,
                    Selector::This,
                    Value {
                        ty: Ty::DYNAMIC,
                        refs,
                    },
                );
            }
        }
        base
    }

    fn receiver_refs(&mut self, site: Site) -> Refs {
        self.facts.origins.input(site.owner, Port::Receiver)
    }

    pub(super) fn seed_inputs(&mut self, inst: InstanceId) {
        let view = self.index.view(self.instances[inst].template);
        let mut position = 0;
        for param in view.source_params() {
            if Some(param.id) == view.argc {
                continue;
            }
            let port = Port::Parameter(position);
            position += 1;
            let Some(local) = self.index.local_idx(param.id) else {
                continue;
            };
            let Some(loc) = self.local_location(inst, local) else {
                continue;
            };
            let ty = self.facts[loc];
            if ty != Ty::BOTTOM && self.types.may_reference(ty) {
                let refs = self.facts.origins.input(inst, port);
                self.bind_value(inst, local, Value { ty, refs });
            }
        }
    }

    pub(super) fn store_initial_field(&mut self, owner: InstanceId, name: &str, value: Value) {
        let key = Selector::Field(self.types.intern_name(name));
        let base = self.facts.origins.input(owner, Port::Receiver);
        self.facts.store(self.types, base, key, value);
    }

    pub(super) fn bind_value(&mut self, inst: InstanceId, local: LocalIdx, value: Value) {
        let info = self.index.locals.rows[local];
        if info.flags.contains(LocalFlags::CAPTURED) || info.owner != self.instances[inst].template
        {
            let base = self.environment(inst, info.owner);
            self.facts
                .store(self.types, base, Selector::Capture(local), value);
        }
        if info.owner == self.instances[inst].template
            && let Some(loc) = self.local_location(inst, local)
        {
            self.facts.write_refs(loc, value.refs);
        }
    }

    fn local_refs(&mut self, site: Site, id: LocalId) -> Refs {
        let Some(local) = self.index.local_idx(id) else {
            return Refs::UNKNOWN;
        };
        let info = self.index.locals.rows[local];
        if info.flags.contains(LocalFlags::CAPTURED)
            || info.owner != self.instances[site.owner].template
        {
            let base = self.environment(site.owner, info.owner);
            return self.load(site, base, Selector::Capture(local));
        }
        let Some(loc) = self.local_location(site.owner, local) else {
            return Refs::UNKNOWN;
        };
        self.subscriptions.read(site.owner, Fact::Storage(loc));
        self.facts.values[loc].refs
    }

    fn selector(&mut self, receiver: Ty, key: hir_compat::MemberKey<'_>) -> Selector {
        let ty = self.types.strip_nullish(receiver).0;
        let kind = self.types.kind(ty);
        if matches!(
            kind,
            TyKind::Object { index: Some(_), .. }
                | TyKind::Cell {
                    kind: CellKind::Dict,
                    ..
                }
        ) {
            return Selector::Index;
        }
        let name = match key {
            hir_compat::MemberKey::Computed(Expr::String(name), _) => name.as_str(),
            hir_compat::MemberKey::Named(name, _) => name,
            hir_compat::MemberKey::Computed(expr, _) => {
                if let Some(i) = hir_compat::tuple_position(expr) {
                    return match kind {
                        TyKind::Tuple(_) => Selector::Item(i),
                        TyKind::Array(_) | TyKind::Cell { .. } => Selector::Element,
                        _ => Selector::Field(self.types.intern_name(&i.to_string())),
                    };
                }
                if self.is_index(self.operand(expr).ty)
                    && matches!(
                        kind,
                        TyKind::Tuple(_) | TyKind::Array(_) | TyKind::Cell { .. }
                    )
                {
                    return Selector::Element;
                }
                return Selector::Any;
            }
        };
        if let Ok(i) = name.parse::<u32>()
            && i < u32::MAX
            && i.to_string() == name
        {
            match kind {
                TyKind::Tuple(_) => return Selector::Item(i as usize),
                TyKind::Array(_) | TyKind::Cell { .. } => return Selector::Element,
                _ => {}
            }
        }
        Selector::Field(self.types.intern_name(name))
    }

    fn stored_items(&mut self, base: Refs, items: &[Expr], tuple: bool) {
        for (i, item) in items.iter().enumerate() {
            let key = if tuple {
                Selector::Item(i)
            } else {
                Selector::Element
            };
            self.facts.store(self.types, base, key, self.operand(item));
        }
    }

    fn copy_fields(&mut self, site: Site, to: Refs, from: Value, exclude: &[String]) {
        let Some(props) = self.object_props_of(from.ty) else {
            let refs = self.facts.load(
                &mut self.subscriptions,
                site.owner,
                site,
                from.refs,
                Selector::Any,
            );
            self.facts.store(
                self.types,
                to,
                Selector::Any,
                Value {
                    ty: Ty::DYNAMIC,
                    refs,
                },
            );
            return;
        };
        for prop in props {
            if exclude.iter().any(|k| k == self.types.name_str(prop.name)) {
                continue;
            }
            let key = Selector::Field(prop.name);
            let refs = self
                .facts
                .load(&mut self.subscriptions, site.owner, site, from.refs, key);
            self.facts
                .store(self.types, to, key, Value { ty: prop.ty, refs });
        }
    }

    pub(super) fn complete_value(&mut self, owner: InstanceId, expr: &'h Expr, ty: Ty) -> Value {
        let Some(index) = self.index.expressions.index(expr) else {
            return Value::pending(ty);
        };
        let site = Site::new(owner, Operation::Expression(index));
        let applied = self.apply_site(site, index, expr);
        let refs = match applied {
            Some(_) if ty != Ty::BOTTOM && !self.types.may_reference(ty) => Refs::EMPTY,
            Some(refs) => refs,
            None => self.expression_refs(site, expr, ty),
        };
        if self.types.has_tracked_array(ty) {
            for i in 0..self.facts.origins.members(&refs).len() {
                let origin = self.facts.origins.members(&refs)[i];
                if let Some(layout) = self.allocation_layout(origin) {
                    self.require_layout(ty, layout);
                }
            }
        }
        let value = Value { ty, refs };
        self.operands.insert(index, value);
        value
    }

    /// Every rebasing of an allocation uses the same emitted instruction.
    fn allocation_layout(&self, id: OriginId) -> Option<Ty> {
        let Origin::Alloc(site) = self.facts.origins.objects[id].name else {
            return None;
        };
        let Operation::Expression(index) = site.operation else {
            return None;
        };
        match self.inst_sites[site.owner].get(index)?.resolution? {
            SiteResolution::TypedArray(ty) => Some(ty),
            _ => None,
        }
    }

    fn expression_refs(&mut self, site: Site, expr: &'h Expr, ty: Ty) -> Refs {
        let reader = site.owner;
        if let Some((object, key, value)) = hir_compat::member_assignment(expr) {
            let base = self.operand(object);
            let key = self.selector(base.ty, key);
            let stored = self.operand(value);
            self.facts.store(self.types, base.refs, key, stored);
            return stored.refs;
        }
        if let Expr::LocalSet(id, rhs) = expr
            && let Some(local) = self.index.local_idx(*id)
        {
            let value = self.operand(rhs);
            self.bind_value(reader, local, value);
            return value.refs;
        }
        match expr {
            Expr::ArrayPush {
                array_id, value, ..
            }
            | Expr::ArrayPushSpread {
                array_id,
                source: value,
            } => {
                let base = self.local_refs(site, *array_id);
                let mut value = self.operand(value);
                if matches!(expr, Expr::ArrayPushSpread { .. }) {
                    value.refs = self.load(site, value.refs, Selector::Element);
                    value.ty = self.types.listed(value.ty).unwrap_or(Ty::BOTTOM);
                }
                self.facts.store(self.types, base, Selector::Element, value);
            }
            Expr::PropertyUpdate {
                object, property, ..
            } => {
                let key = Selector::Field(self.types.intern_name(property));
                self.facts.store(
                    self.types,
                    self.operand(object).refs,
                    key,
                    Value::scalar(Ty::NUMBER),
                );
            }
            Expr::IndexUpdate { object, index, .. } => {
                let base = self.operand(object);
                let key = self.selector(base.ty, hir_compat::MemberKey::Computed(index, 0));
                self.facts
                    .store(self.types, base.refs, key, Value::scalar(Ty::NUMBER));
            }
            Expr::Delete(target) => {
                if let Some((object, key)) = hir_compat::member(target) {
                    let base = self.operand(object);
                    let key = self.selector(base.ty, key);
                    self.facts
                        .store(self.types, base.refs, key, Value::scalar(Ty::VOID));
                }
            }
            _ => {}
        }
        if let Expr::Await(inner, _) = expr {
            let from = self.operand(inner);
            if self.types.is_promise_ty(from.ty) {
                let reason = self.load(site, from.refs, Selector::Rejected);
                self.raised.refs = self.facts.origins.join(self.raised.refs, reason);
            }
        }
        if ty == Ty::BOTTOM {
            return Refs::Pending;
        }
        if !self.types.may_reference(ty) {
            return Refs::EMPTY;
        }
        if let Some(record) = self.index.locals.expression(expr) {
            use hir_compat::RecordExpr::*;
            return match record {
                Value(value) | Payload(_, value) | RequireObject(value) => self.operand(value).refs,
                RestAppend(array, item) => {
                    let base = self.operand(array).refs;
                    self.facts
                        .store(self.types, base, Selector::Element, self.operand(item));
                    base
                }
                _ => Refs::EMPTY,
            };
        }
        if let Some(SiteResolution::Static(method)) = self.index.expressions.declared(expr)
            && let Some((args, _)) = hir_compat::call_arguments(expr)
        {
            use crate::source::StaticMethod;
            let source = args
                .first()
                .map_or_else(|| Value::scalar(Ty::VOID), |e| self.operand(e));
            if matches!(method, StaticMethod::Resolve) && self.types.is_promise_ty(source.ty) {
                return source.refs;
            }
            let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
            match method {
                StaticMethod::Resolve => {
                    self.facts
                        .store(self.types, base, Selector::Fulfilled, source)
                }
                StaticMethod::Reject => {
                    self.facts
                        .store(self.types, base, Selector::Rejected, source)
                }
                _ => {}
            }
            return base;
        }
        if let Expr::Call { callee, args, .. } = expr
            && let Some(hir_compat::RuntimeCall::CopyArraySlots(first, rest)) =
                hir_compat::runtime_call(callee, args)
        {
            let dest = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
            for item in std::iter::once(first).chain(rest) {
                let source = self.operand(item);
                let refs = self.load(site, source.refs, Selector::Element);
                let ty = self.types.listed(source.ty).unwrap_or(Ty::BOTTOM);
                self.facts
                    .store(self.types, dest, Selector::Element, Value { ty, refs });
            }
            return dest;
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            let base = self.operand(object);
            let key = self.selector(base.ty, key);
            return self
                .facts
                .load(&mut self.subscriptions, reader, site, base.refs, key);
        }
        if let Some(fields) =
            hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        {
            let refs = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
            for (name, value) in fields {
                let key = Selector::Field(self.types.intern_name(name));
                self.facts.store(self.types, refs, key, self.operand(value));
            }
            return refs;
        }
        match expr {
            Expr::LocalGet(id) => self.local_refs(site, *id),
            Expr::This => self.receiver_refs(site),
            Expr::Conditional {
                then_expr: a,
                else_expr: b,
                ..
            }
            | Expr::Logical {
                left: a, right: b, ..
            } => self
                .facts
                .origins
                .join(self.operand(a).refs, self.operand(b).refs),
            Expr::ScopedTemp { body, .. }
            | Expr::ObjectSeal(body)
            | Expr::ObjectFreeze(body)
            | Expr::ObjectPreventExtensions(body) => self.operand(body).refs,
            Expr::Sequence(parts) => {
                if let Some(items) = hir_compat::const_tuple(parts) {
                    let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                    self.stored_items(base, items, true);
                    base
                } else {
                    parts
                        .last()
                        .map_or(Refs::EMPTY, |last| self.operand(last).refs)
                }
            }
            Expr::Array(items, _) => {
                let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                self.stored_items(base, items, matches!(self.types.kind(ty), TyKind::Tuple(_)));
                base
            }
            Expr::ArraySpread(items) => {
                use perry_hir::ir::ArrayElement;
                let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                for item in items {
                    let value = match item {
                        ArrayElement::Expr(e) => self.operand(e),
                        ArrayElement::Hole => Value {
                            ty: Ty::VOID,
                            refs: Refs::EMPTY,
                        },
                        ArrayElement::Spread(e) => {
                            let from = self.operand(e);
                            let refs = self.facts.load(
                                &mut self.subscriptions,
                                reader,
                                site,
                                from.refs,
                                Selector::Element,
                            );
                            let element = self.types.listed(from.ty).unwrap_or(Ty::BOTTOM);
                            Value { ty: element, refs }
                        }
                    };
                    self.facts.store(self.types, base, Selector::Element, value);
                }
                base
            }
            Expr::ObjectSpread { parts } => {
                let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                for part in parts {
                    let value = self.operand(part.value());
                    if let Some(name) = hir_compat::static_property(part) {
                        let key = Selector::Field(self.types.intern_name(name));
                        self.facts.store(self.types, base, key, value);
                    } else if part.defines_key() {
                        self.facts.store(self.types, base, Selector::Any, value);
                    } else {
                        self.copy_fields(site, base, value, &[]);
                    }
                }
                base
            }
            Expr::ObjectRest {
                object,
                exclude_keys,
                ..
            } => {
                let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                self.copy_fields(site, base, self.operand(object), exclude_keys);
                base
            }
            Expr::Await(inner, _) => {
                let promise = self.operand(inner);
                if self.types.is_promise_ty(promise.ty) {
                    self.facts.load(
                        &mut self.subscriptions,
                        reader,
                        site,
                        promise.refs,
                        Selector::Fulfilled,
                    )
                } else {
                    promise.refs
                }
            }
            Expr::Closure { .. } => self.closure_refs(site),
            Expr::New { .. } | Expr::MapNew => {
                Refs::one(self.facts.origins.intern(Origin::Alloc(site)))
            }
            _ => Refs::UNKNOWN,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inspect(source: &str, check: impl FnOnce(&mut Solver<'_, '_>, InstanceId)) {
        let ctx = Context::new();
        let world = crate::wit::WorldTypes::default();
        let files = Default::default();
        let loaded = crate::modules::load(source, "origins.ts", &files, world.foreign()).unwrap();
        let (mut source, exports) = hir_compat::lower(loaded, "origins.ts", None).unwrap();
        let mut types = TypeTable::new();
        let decls = Declarations::new(
            &ctx,
            &source.declarations.interfaces,
            &source.declarations.type_aliases,
            &source.declarations.imports,
            &source.bodies.classes,
            &world,
            &source.locations,
        )
        .unwrap();
        types.bind_imports(&decls);
        let mut index = ModuleIndex::build(
            &ctx,
            &source.bodies,
            &source.declarations,
            &source.locations,
            &decls,
            &mut types,
        );
        let locations = std::mem::take(&mut index.location_types);
        let resources = std::mem::take(&mut source.resources);
        let mut solver = Solver::new(&ctx, &source, &index, locations, &decls, &mut types);
        let (init, _) = solver.seed_roots(exports, resources).unwrap();
        solver.run_worklist().unwrap();
        while solver.settle_empty_storage() {
            solver.run_worklist().unwrap();
        }
        solver.verify_fixed_point().unwrap();
        check(&mut solver, init);
    }

    fn binding(solver: &Solver<'_, '_>, owner: InstanceId, name: &str) -> Value {
        let body = solver.index.view(solver.instances[owner].template).body;
        let id = body
            .iter()
            .find_map(|stmt| match stmt {
                Stmt::Let {
                    id, name: actual, ..
                } if actual == name => Some(*id),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing binding {name}"));
        let local = solver.index.local_idx(id).unwrap();
        solver.facts.values[solver.local_location(owner, local).unwrap()]
    }

    #[test]
    fn projections_retain_the_stored_objects_across_replacement() {
        inspect(
            r#"
const a: number[] = [1], b: number[] = [2]
const rows: Array<[number[], number[]]> = []
rows[0] = [a, b]
const first = rows[0][0]
const second = rows[0][1]
const box = {list: a}
const old = box.list
box.list = b
const current = box.list
console.log(first, second, old, current)
"#,
            |s, owner| {
                let a = binding(s, owner, "a").refs;
                let b = binding(s, owner, "b").refs;
                assert!(matches!(a, Refs::Known(Members::One(_))));
                assert_ne!(a, b);
                assert_eq!(binding(s, owner, "first").refs, a);
                assert_eq!(binding(s, owner, "second").refs, b);
                let old = binding(s, owner, "old").refs;
                assert!(
                    s.facts
                        .origins
                        .members(&old)
                        .contains(&s.facts.origins.members(&a)[0])
                );
                let both = s.facts.origins.join(a, b);
                assert_eq!(binding(s, owner, "current").refs, both);
                assert_eq!(s.facts.origins.join(b, a), both);
                assert_eq!(s.facts.origins.join(both, a), both);
                let open = s.facts.origins.join(Refs::UNKNOWN, both);
                assert!(open.is_open());
                assert_eq!(
                    s.facts.origins.members(&open),
                    s.facts.origins.members(&both)
                );
            },
        );
    }

    #[test]
    fn discarded_calls_rebase_writes_and_returns_together() {
        inspect(
            r#"
function put(rows: Array<[number[], string]>, a: number[]) { rows.push([a,"x"]); }
function first(x: number[], y: number[], flag: boolean) {
  (flag ? x : y).push(5);
  return x;
}
function twins(n: number, out: number[][]) {
  const z = [n];
  out.push(z);
  return {x:z, y:z, w:[n]};
}
const a = [1], b = [2];
const left: Array<[number[], string]> = [], right: Array<[number[], string]> = [];
put(left, a); put(right,b);
const l = left[0][0], r = right[0][0];
const x = first(a, b, true), same = first(a, a, false);
const out: number[][] = [], more: number[][] = [];
const one = twins(1, out), two = twins(2, more);
const ox = one.x, oy = one.y, ow = one.w, tx = two.x, ty = two.y;
const saved = out[0], savedAgain = more[0];
console.log(x, same, l, r, ox, oy, ow, tx, ty, saved, savedAgain);
"#,
            |s, owner| {
                let refs = |name| binding(s, owner, name).refs;
                for name in ["a", "b", "ox", "ow", "tx"] {
                    assert!(
                        matches!(refs(name), Refs::Known(Members::One(_))),
                        "{name}: {:?}",
                        refs(name)
                    );
                }
                assert_ne!(refs("a"), refs("b"));
                for name in ["l", "x", "same"] {
                    assert_eq!(refs(name), refs("a"), "{name}");
                }
                assert_eq!(refs("r"), refs("b"));
                assert_eq!(refs("ox"), refs("oy"));
                assert_ne!(refs("ox"), refs("ow"));
                assert_ne!(refs("ox"), refs("tx"));
                assert_eq!(refs("tx"), refs("ty"));
                assert_eq!(refs("saved"), refs("ox"));
                assert_eq!(refs("savedAgain"), refs("tx"));
            },
        );
    }

    #[test]
    fn lexical_bindings_and_recursion_keep_their_callers() {
        inspect(
            r#"
const a = [1], b = [2];
let shared = a;
function publish(v: number[]) { shared = v; }
function makePair(v: number[]) {
  let saved = v;
  const read = () => saved;
  const write = (value: number[]) => { saved = value };
  return {read, write};
}
function pass(x: number[], n: number): number[] {
  return n > 0 ? pass(x, n-1) : x;
}
function make(n: number): {list:number[]} {
  return n > 0 ? make(n - 1) : {list:[n]};
}
const pair = makePair(a), other = makePair(b);
const x = pass(a, 2), y = pass(b, 1);
const l = make(3).list, r = make(2).list;
pair.write(b); publish(b);
const left = pair.read(), right = other.read(), global = shared;
console.log(x, y, l, r, left, right, global);
"#,
            |s, owner| {
                let refs = |name| binding(s, owner, name).refs;
                let (a, b) = (refs("a"), refs("b"));
                assert_eq!(refs("x"), a);
                assert_eq!(refs("y"), b);
                let graph = &s.facts.origins;
                let (l, r) = (refs("l"), refs("r"));
                assert_eq!(graph.members(&l).len(), 2);
                assert_eq!(graph.members(&r).len(), 2);
                assert!(
                    graph
                        .members(&l)
                        .iter()
                        .all(|id| !graph.members(&r).contains(id))
                );
                assert_eq!(refs("right"), b);
                let (global, left) = (refs("global"), refs("left"));
                let both = s.facts.origins.join(a, b);
                assert_eq!(left, both);
                assert_eq!(global, both);
            },
        );
    }

    #[test]
    fn cyclic_projected_reads_reach_past_the_context_bound() {
        inspect(
            r#"
interface Link { list: number[], next?: Link }
function walk(p: Link, n: number): number[] {
  if (n > 0 && p.next) return walk(p.next, n-1);
  return p.list;
}
const a = [1], b = [2], c = [3], d = [4];
const x: Link = {list:a}, y: Link = {list:b}, z: Link = {list:c}, w: Link = {list:d};
x.next = y; y.next = z; z.next = w; w.next = x;
const selected = walk(x, 3);
console.log(selected);
"#,
            |s, owner| {
                let mut expected = Refs::EMPTY;
                for name in ["a", "b", "c", "d"] {
                    expected = s.facts.origins.join(expected, binding(s, owner, name).refs);
                }
                assert_eq!(s.facts.origins.members(&expected).len(), 4);
                assert_eq!(binding(s, owner, "selected").refs, expected);
            },
        );
    }

    #[test]
    fn completion_channels_and_argument_packing_preserve_nested_refs() {
        inspect(
            r#"
const a = [1], b = [2];
function first(...items: number[][]) { return items[0] }
function defaulted(list: number[] = a) { return list }
function put(out: number[][], item: number[]) { out[0] = item; throw item }
const rest = first(...[a]), fallback = defaulted();
const out: number[][] = [];
try { put(out, b) } catch (e) { console.log(e) }
const saved = out[0], copy = out.slice(), item = copy[0];
async function wrap(list: number[]) { return list }
const promised = wrap(a);
const settled = Promise.resolve(b).then(x => x);
const created = new Promise<number[]>(resolve => resolve(a));
console.log(rest, fallback, saved, item, promised, settled, created);
"#,
            |s, owner| {
                let refs = |name| binding(s, owner, name).refs;
                let (a, b) = (refs("a"), refs("b"));
                assert_eq!(refs("rest"), a);
                assert_eq!(refs("fallback"), a);
                assert_eq!(refs("saved"), b);
                assert_ne!(refs("copy"), refs("out"));
                assert_eq!(refs("item"), b);
                for (name, expected) in [("promised", a), ("settled", b), ("created", a)] {
                    let Refs::Known(Members::One(id)) = refs(name) else {
                        panic!("{name} {:?}", refs(name))
                    };
                    let loc = s.facts.origins.objects[id]
                        .slots
                        .iter()
                        .find(|(k, _)| *k == Selector::Fulfilled)
                        .unwrap_or_else(|| panic!("{name}"))
                        .1;
                    assert_eq!(s.facts.values[loc].refs, expected, "{name}");
                }
            },
        );
    }

    #[test]
    fn one_signature_serves_both_alias_patterns_in_either_order() {
        for calls in [
            "const x=pick({x:a,y:a}), y=pick({x:a,y:b});",
            "const y=pick({x:a,y:b}), x=pick({x:a,y:a});",
        ] {
            let code = format!(
                r#"
function pick<T>(v: T) {{ return v.x }}
const a: number[] = [1], b: number[] = [2];
{calls}
const wide: (number | undefined)[] = y;
wide[0] = undefined;
console.log(x,y,b);
"#
            );
            inspect(&code, |s, owner| {
                let picks = s
                    .instances
                    .iter()
                    .filter(|inst| s.index.view(inst.template).name == "pick")
                    .count();
                assert_eq!(picks, 1);
                let a = binding(s, owner, "a");
                let b = binding(s, owner, "b");
                assert_ne!(a.refs, b.refs);
                assert_eq!(binding(s, owner, "x").refs, a.refs);
                assert_eq!(binding(s, owner, "y").refs, a.refs);
                let root = |v: Value| s.facts.resolve(s.types.array_storage_loc(v.ty).unwrap()).0;
                assert_eq!(root(a), root(b));
                let payload = |v: Value| {
                    let Refs::Known(Members::One(id)) = v.refs else {
                        panic!()
                    };
                    let (_, loc) = s.facts.origins.objects[id]
                        .slots
                        .iter()
                        .find(|(k, _)| *k == Selector::Element)
                        .unwrap();
                    s.facts.values[*loc].ty
                };
                assert!(s.types.may_be_undefined(payload(a)));
                assert!(!s.types.may_be_undefined(payload(b)));
            });
        }
    }

    #[test]
    fn an_open_argument_takes_its_first_element_from_an_effect() {
        for declarations in [
            "const a = [], b: number[][] = [];",
            "const b: number[][] = [], a = [];",
        ] {
            let code = format!(
                r#"
function fill(out, v) {{ out.push(v); }}
{declarations}
const x = [1], y = [2];
fill(a,x); fill(b,y);
const first = a[0], second = b[0];
console.log(first,second);
"#
            );
            inspect(&code, |s, owner| {
                let read = |name| binding(s, owner, name);
                assert_eq!(read("first").refs, read("x").refs);
                assert_eq!(read("second").refs, read("y").refs);
                let layout = s.types.array_storage_loc(read("a").ty).unwrap();
                assert!(s.types.array_storage_loc(s.facts[layout]).is_some());
            });
        }
    }
}
