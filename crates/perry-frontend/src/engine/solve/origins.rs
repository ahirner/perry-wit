//! A value carries aliases or a scalar dependency. Layout representatives never identify objects.
use super::*;
use crate::engine::types::{
    EdgeId, ExprIdx, Interned, NameId, OriginId, OriginSetId, OriginUnion, OriginWord, ProjectionId,
};
use rustc_hash::{FxBuildHasher, FxHashMap};

type OriginSets = Interned<OriginSetId, Box<[OriginWord]>, FxBuildHasher>;

mod apply;
mod exposure;
mod values;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Value {
    pub(super) ty: Ty,
    pub(super) origin: Provenance,
}

impl Value {
    pub(super) fn pending(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::Pending,
        }
    }

    pub(super) fn dynamic(origin: Provenance) -> Self {
        Self {
            ty: Ty::DYNAMIC,
            origin,
        }
    }

    pub(super) fn scalar(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::EMPTY,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Provenance {
    #[default]
    Pending,
    Known(Members),
    Open(Members),
    /// A direct constructor stores this unmodified input.
    Parameter(u32),
    /// A scalar depends on a field without aliasing the receiver.
    Field(Members, NameId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Members {
    Empty,
    One(OriginId),
    Set(OriginSetId),
}

impl Members {
    fn words(self, sets: &OriginSets) -> impl Iterator<Item = OriginWord> {
        let (one, rest): (_, &[_]) = match self {
            Self::Empty => (None, &[]),
            Self::One(id) => (Some(OriginWord::one(id)), &[]),
            Self::Set(key) => (None, &sets[key]),
        };
        one.into_iter().chain(rest.iter().copied())
    }
}

impl Provenance {
    fn field(base: Self, name: NameId) -> Self {
        match base {
            Self::Pending => Self::Pending,
            Self::Known(members) if members != Members::Empty => Self::Field(members, name),
            _ => Self::EMPTY,
        }
    }

    fn members(self) -> Members {
        match self {
            Self::Pending | Self::Parameter(_) | Self::Field(..) => Members::Empty,
            Self::Known(members) | Self::Open(members) => members,
        }
    }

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
pub(super) enum Probe {
    Field(NameId),
    Iterator,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Selector {
    Field(NameId),
    Symbol(Option<NameId>),
    /// Only the caller can establish whether a symbolic input has this property.
    Lookup(Probe),
    Methods,
    Item(usize),
    Element,
    Index,
    Iterated,
    Sent,
    Step,
    CollectionKey,
    CollectionValue,
    Fulfilled,
    Rejected,
    Capture(LocalIdx),
    Environment(TemplateId),
    This,
    BoundTarget,
    Prefix,
    Any,
}

impl Selector {
    pub(super) const COLLECTION: [Self; 2] = [Self::CollectionKey, Self::CollectionValue];

    fn overlaps(self, other: Self) -> bool {
        use Selector::*;
        self == other
            || matches!(
                (self, other),
                (Any, Field(_) | Symbol(_) | Item(_) | Element | Index)
                    | (Field(_) | Symbol(_) | Item(_) | Element | Index, Any)
                    | (Symbol(None), Symbol(_))
                    | (Symbol(_), Symbol(None))
                    | (Item(_), Element)
                    | (Element, Item(_))
                    | (Field(_), Index)
                    | (Index, Field(_))
            )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ArgumentPack {
    All,
    Rest(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Port {
    Parameter(u32),
    Pack(ArgumentPack),
    Receiver,
    Environment(TemplateId),
    Global,
    Function(Code),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Code {
    Arm(BoxedId),
    Step,
    Bound,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Operation {
    Expression(ExprIdx),
    Pair(ExprIdx),
    Results(ExprIdx),
    Settler(BoxedId),
    Bound(ExprIdx),
    Binding(LocalIdx),
    Generated(Option<ExprIdx>, Runtime),
    Recursive,
    Frame,
    Step(ExprIdx),
    Pack(ArgumentPack),
    Builtin(Home, Option<ExprIdx>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Edge {
    caller: InstanceId,
    operation: Operation,
    role: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Site {
    owner: InstanceId,
    operation: Operation,
    context: Option<(EdgeId, Option<EdgeId>)>,
}

impl Site {
    fn new(owner: InstanceId, operation: Operation) -> Self {
        Self {
            owner,
            operation,
            context: None,
        }
    }

    fn import(self, edge: EdgeId) -> Self {
        Self {
            context: Some((edge, self.context.map(|(parent, _)| parent))),
            ..self
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Origin<B = Provenance> {
    Input(InstanceId, Port),
    Alloc(Site),
    Load(Site, Selector, B),
}

#[derive(Clone, Copy)]
enum Target {
    Named(OriginId),
    Residual(InstanceId),
}

#[derive(Clone, Copy)]
struct Projection {
    key: Selector,
    slot: LocId,
    next: Option<ProjectionId>,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Scope {
    outputs: Option<OriginId>,
    residual: Option<ProjectionId>,
    escapes_inputs: bool,
}

#[derive(Clone, Copy)]
enum Visibility {
    Private,
    Output(Option<OriginId>),
    Exposed(Option<OriginId>),
}

impl Visibility {
    fn next(self) -> Option<OriginId> {
        match self {
            Self::Private => None,
            Self::Output(next) | Self::Exposed(next) => next,
        }
    }

    fn exposed(self) -> bool {
        matches!(self, Self::Exposed(_))
    }
}

struct Object {
    name: Origin,
    visibility: Visibility,
    slots: Option<ProjectionId>,
}

#[derive(Default)]
pub(super) struct Origins {
    pub(super) module: Option<InstanceId>,
    index: FxHashMap<Origin<()>, OriginId>,
    objects: IdxVec<OriginId, Object>,
    slots: IdxVec<ProjectionId, Projection>,
    pub(super) scopes: IdxVec<InstanceId, Scope>,
    sets: OriginSets,
    scratch: OriginUnion,
    edges: Interned<EdgeId, Edge, FxBuildHasher>,
    images: FxHashMap<(EdgeId, OriginId), LocId>,
}

impl Origins {
    pub(super) fn sizes(&self) -> [usize; 5] {
        [
            self.objects.len(),
            self.sets.len(),
            self.slots.len(),
            self.edges.len(),
            self.images.len(),
        ]
    }

    fn owner(&self, name: Origin) -> InstanceId {
        match name {
            Origin::Input(owner, _) | Origin::Load(Site { owner, .. }, ..) => owner,
            Origin::Alloc(site) => site
                .context
                .map_or(site.owner, |(edge, _)| self.edges[edge].caller),
        }
    }

    fn entries(&self, mut head: Option<ProjectionId>) -> impl Iterator<Item = Projection> + '_ {
        std::iter::from_fn(move || {
            let item = self.slots[head?];
            head = item.next;
            Some(item)
        })
    }

    fn lookup(&self, base: OriginId, key: Selector) -> Option<LocId> {
        self.entries(self.objects[base].slots)
            .find(|row| row.key == key)
            .map(|row| row.slot)
    }

    fn residuals(&self, owner: InstanceId, key: Selector) -> impl Iterator<Item = LocId> + '_ {
        self.entries(self.scopes[owner].residual)
            .filter_map(move |row| key.overlaps(row.key).then_some(row.slot))
    }

    fn ids(&self, origin: Provenance) -> impl Iterator<Item = OriginId> {
        origin.members().words(&self.sets).flat_map(OriginWord::ids)
    }

    pub(super) fn join(&mut self, a: Provenance, b: Provenance) -> Provenance {
        match (a, b) {
            (_, Provenance::Pending) => a,
            (Provenance::Pending, _) => b,
            _ if a == b => a,
            (Provenance::Field(left, x), Provenance::Field(right, y)) if x == y => {
                Provenance::field(
                    self.union(&[Provenance::Known(left), Provenance::Known(right)]),
                    x,
                )
            }
            _ => self.union(&[a, b]),
        }
    }

    /// Intern only the final set, even when a projection reads many overlapping slots.
    fn union(&mut self, sources: &[Provenance]) -> Provenance {
        let mut inputs = sources
            .iter()
            .copied()
            .filter(|&r| r != Provenance::Pending);
        let Some(first) = inputs.next() else {
            return Provenance::Pending;
        };
        let mut open = first.is_open();
        let mut members = first.members();
        let mut merging = false;
        for source in inputs {
            open |= source.is_open();
            let next = source.members();
            if next == Members::Empty || next == members {
                continue;
            }
            if members == Members::Empty {
                members = next;
                continue;
            }
            if !merging {
                self.scratch.extend(members.words(&self.sets));
                merging = true;
            }
            self.scratch.extend(next.words(&self.sets));
        }
        if merging {
            members = Members::Set(self.sets.intern(self.scratch.finish()));
        }
        if open {
            Provenance::Open(members)
        } else {
            Provenance::Known(members)
        }
    }
}

impl Facts {
    fn intern(&mut self, name: Origin) -> OriginId {
        let key = match name {
            Origin::Input(owner, port) => Origin::Input(owner, port),
            Origin::Alloc(site) => Origin::Alloc(site),
            Origin::Load(site, selector, _) => Origin::Load(site, selector, ()),
        };
        if let Some(&id) = self.origins.index.get(&key) {
            if let (Origin::Load(site, selector, old), Origin::Load(_, _, added)) =
                (self.origins.objects[id].name, name)
            {
                let bases = self.origins.join(old, added);
                if bases != old {
                    self.origins.objects[id].name = Origin::Load(site, selector, bases);
                    self.mark(Fact::Origin(id));
                }
            }
            return id;
        }
        let id = self.origins.objects.push(Object {
            name,
            visibility: Visibility::Private,
            slots: None,
        });
        self.origins.index.insert(key, id);
        id
    }

    fn allocation(&mut self, site: Site) -> Provenance {
        Provenance::one(self.intern(Origin::Alloc(site)))
    }

    fn builtin(&mut self, owner: InstanceId, index: ExprIdx, home: Home) -> Provenance {
        self.allocation(Site::new(owner, Operation::Builtin(home, Some(index))))
    }

    fn input(&mut self, owner: InstanceId, port: Port) -> Provenance {
        Provenance::one(self.intern(Origin::Input(owner, port)))
    }

    /// Read a completed projection without creating facts. A free input has no
    /// checking evidence here, except for the unique module frame.
    pub(super) fn written_elements(&self, types: &mut TypeTable, origin: Provenance) -> Option<Ty> {
        let origins = &self.origins;
        let mut element = Ty::BOTTOM;
        if origin.is_open() {
            return None;
        }
        for origin in origins.ids(origin) {
            let objects = match origins.objects[origin].name {
                Origin::Alloc(_) => Provenance::one(origin),
                Origin::Load(_, key, bases) => {
                    let Provenance::Known(Members::One(base)) = bases else {
                        return None;
                    };
                    if !matches!(
                        origins.objects[base].name,
                        Origin::Input(_, Port::Environment(TemplateId::INIT))
                    ) {
                        return None;
                    }
                    let frame = origins
                        .index
                        .get(&Origin::Alloc(Site::new(origins.module?, Operation::Frame)))?;
                    self.values[origins.lookup(*frame, key)?].origin
                }
                Origin::Input(..) => return None,
            };
            if objects.is_open() || objects.members() == Members::Empty {
                return None;
            }
            for object in origins.ids(objects) {
                if !matches!(origins.objects[object].name, Origin::Alloc(_)) {
                    return None;
                }
                let storage = &origins.objects[object];
                if storage.visibility.exposed() {
                    let owner = origins.owner(storage.name);
                    for slot in origins.residuals(owner, Selector::Element) {
                        element = types.join(element, self.values[slot].ty);
                    }
                }
                for Projection { key, slot, .. } in origins.entries(storage.slots) {
                    if key.overlaps(Selector::Element) {
                        element = types.join(element, self.values[slot].ty);
                    }
                }
            }
        }
        (element != Ty::BOTTOM).then_some(element)
    }

    fn slot(&mut self, target: Target, key: Selector) -> LocId {
        let next = match target {
            Target::Named(id) => self.origins.objects[id].slots,
            Target::Residual(owner) => self.origins.scopes[owner].residual,
        };
        if let Some(row) = self.origins.entries(next).find(|r| r.key == key) {
            return row.slot;
        }
        let slot = self.alloc(Ty::BOTTOM);
        let head = Some(self.origins.slots.push(Projection { key, slot, next }));
        match target {
            Target::Named(id) => {
                self.origins.objects[id].slots = head;
                self.mark(Fact::Origin(id));
                if next.is_none() {
                    self.publish(id);
                }
            }
            Target::Residual(owner) => {
                self.origins.scopes[owner].residual = head;
                self.mark(Fact::Effects(owner));
            }
        }
        slot
    }

    fn publish(&mut self, id: OriginId) {
        let object = &self.origins.objects[id];
        // Allocations travel with the return, throw or store that reaches them.
        if !matches!(object.name, Origin::Alloc(_))
            && matches!(object.visibility, Visibility::Private)
        {
            let owner = self.origins.owner(object.name);
            let next = self.origins.scopes[owner].outputs.replace(id);
            self.origins.objects[id].visibility = Visibility::Output(next);
            self.mark(Fact::Effects(owner));
        }
    }

    pub(super) fn write_origin(&mut self, loc: LocId, origin: Provenance) {
        debug_assert_eq!(loc, self.resolve(loc).0);
        let old = self.values[loc].origin;
        let next = self.origins.join(old, origin);
        if old != next {
            self.values[loc].origin = next;
            self.mark(Fact::Storage(loc));
        }
    }

    fn write_slot(&mut self, types: &mut TypeTable, slot: LocId, value: Value) -> bool {
        let old = self.values[slot];
        self.write(types, slot, value.ty);
        self.write_origin(slot, value.origin);
        old != self.values[slot]
    }

    fn projections<'a>(
        &'a self,
        subscriptions: &'a mut Subscriptions,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
    ) -> impl Iterator<Item = (Selector, Value)> + 'a {
        subscriptions.read(reader, Fact::Origin(base));
        self.origins
            .entries(self.origins.objects[base].slots)
            .filter(move |row| key.overlaps(row.key))
            .map(move |row| {
                subscriptions.read(reader, Fact::Storage(row.slot));
                (row.key, self.values[row.slot])
            })
    }

    fn load(
        &mut self,
        subscriptions: &mut Subscriptions,
        site: Site,
        bases: Provenance,
        key: Selector,
    ) -> Provenance {
        let reader = site.owner;
        let mut sources = Vec::new();
        let mut pending = Vec::new();
        let mut exposed = bases.is_open();
        // Only a caller can supply a deferred projection. The module has none.
        let defer = self.origins.module != Some(reader);
        if bases.is_open() {
            sources.push(Provenance::UNKNOWN);
        }
        for base in self.origins.ids(bases) {
            let object = &self.origins.objects[base];
            debug_assert_eq!(self.origins.owner(object.name), reader);
            // The caller can send a value into a frame allocated in this body.
            if defer && (key == Selector::Sent || !matches!(object.name, Origin::Alloc(_))) {
                pending.push(Provenance::one(base));
            }
            exposed |= object.visibility.exposed();
            sources.extend(
                self.projections(subscriptions, reader, base, key)
                    .map(|(_, value)| value.origin),
            );
        }
        if exposed {
            subscriptions.read(reader, Fact::Effects(reader));
            for slot in self.origins.residuals(reader, key) {
                subscriptions.read(reader, Fact::Storage(slot));
                sources.push(self.values[slot].origin);
            }
        }
        if !pending.is_empty() {
            let bases = self.origins.union(&pending);
            // The lexical slot identifies a capture even when several expressions
            // read it. Once a closure supplies the frame, keep its call context.
            let site = if let Members::One(id) = bases.members() {
                let frame = Site::new(reader, Operation::Frame);
                match (self.origins.objects[id].name, key) {
                    (Origin::Input(_, Port::Environment(_)), Selector::Capture(_)) => frame,
                    (Origin::Load(source, Selector::Capture(local), _), _) if source == frame => {
                        Site::new(reader, Operation::Binding(local))
                    }
                    _ => site,
                }
            } else {
                site
            };
            let load = self.intern(Origin::Load(site, key, bases));
            sources.push(Provenance::one(load));
        }
        self.origins.union(&sources)
    }
}
