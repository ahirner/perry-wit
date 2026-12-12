//! Reference facts live on value locations. Layout representatives never enter a set of objects.
use super::*;
use crate::engine::types::{ExprIdx, NameId, OriginId};
use indexmap::IndexSet;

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
pub(super) struct Site {
    pub(super) owner: InstanceId,
    pub(super) expr: ExprIdx,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Origin {
    Alloc(Site),
}

#[derive(Default)]
struct Object {
    slots: Vec<(Selector, LocId)>,
}

#[derive(Default)]
pub(super) struct Origins {
    ids: HashMap<Origin, OriginId>,
    objects: IdxVec<OriginId, Object>,
    sets: IndexSet<Box<[OriginId]>>,
}

impl Origins {
    pub(super) fn sizes(&self) -> (usize, usize, usize) {
        (
            self.ids.len(),
            self.sets.len(),
            self.objects.iter().map(|o| o.slots.len()).sum(),
        )
    }

    pub(super) fn intern(&mut self, name: Origin) -> OriginId {
        *self
            .ids
            .entry(name)
            .or_insert_with(|| self.objects.push(Object::default()))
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
            }
        }
    }

    pub(super) fn load(
        &mut self,
        subscriptions: &mut Subscriptions,
        reader: InstanceId,
        bases: Refs,
        key: Selector,
    ) -> Refs {
        let mut result = if bases.is_open() {
            Refs::UNKNOWN
        } else {
            Refs::Pending
        };
        for i in 0..self.origins.members(&bases).len() {
            let base = self.origins.members(&bases)[i];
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

    pub(super) fn bind_value(&mut self, inst: InstanceId, local: LocalIdx, value: Value) {
        if let Some(loc) = self.local_location(inst, local) {
            self.facts.write_refs(loc, value.refs);
        }
        if let Some(loc) = self.collapsed_locals[local] {
            self.facts.write_refs(loc, value.refs);
        }
    }

    fn local_refs(&mut self, reader: InstanceId, id: LocalId) -> Refs {
        let Some(loc) = self
            .index
            .local_idx(id)
            .and_then(|local| self.local_location(reader, local))
        else {
            return Refs::UNKNOWN;
        };
        self.subscriptions.read(reader, Fact::Storage(loc));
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

    fn copy_fields(&mut self, reader: InstanceId, to: Refs, from: Value, exclude: &[String]) {
        let Some(props) = self.object_props_of(from.ty) else {
            let refs = self
                .facts
                .load(&mut self.subscriptions, reader, from.refs, Selector::Any);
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
                .load(&mut self.subscriptions, reader, from.refs, key);
            self.facts
                .store(self.types, to, key, Value { ty: prop.ty, refs });
        }
    }

    pub(super) fn complete_value(&mut self, owner: InstanceId, expr: &'h Expr, ty: Ty) -> Value {
        let Some(index) = self.index.expressions.index(expr) else {
            return Value::pending(ty);
        };
        let site = Site { owner, expr: index };
        let refs = self.expression_refs(site, expr, ty);
        let value = Value { ty, refs };
        self.operands.insert(index, value);
        value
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
        if let Some((object, key)) = hir_compat::member(expr) {
            let base = self.operand(object);
            let key = self.selector(base.ty, key);
            return self
                .facts
                .load(&mut self.subscriptions, reader, base.refs, key);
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
            Expr::LocalGet(id) => self.local_refs(reader, *id),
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
                        self.copy_fields(reader, base, value, &[]);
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
                self.copy_fields(reader, base, self.operand(object), exclude_keys);
                base
            }
            Expr::Await(inner, _) => {
                let promise = self.operand(inner);
                if self.types.is_promise_ty(promise.ty) {
                    self.facts.load(
                        &mut self.subscriptions,
                        reader,
                        promise.refs,
                        Selector::Fulfilled,
                    )
                } else {
                    promise.refs
                }
            }
            Expr::New { .. } | Expr::Closure { .. } | Expr::MapNew => {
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
}
