//! Reference facts live on value locations. Layout representatives never enter a set of objects.
use super::*;
use crate::engine::types::{ExprIdx, NameId, OriginId};
use indexmap::IndexSet;

mod apply;
mod exposure;
mod values;

#[cfg(test)]
mod tests;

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
                (Any, Field(_) | Item(_) | Element | Index)
                    | (Field(_) | Item(_) | Element | Index, Any)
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
    Recursive,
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Exposed,
    All,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    Named(OriginId),
    Unknown(Scope),
}

#[derive(Clone, Copy)]
struct Write {
    target: Target,
    key: Selector,
    slot: LocId,
}

struct Object {
    exposed: bool,
    name: Origin,
    slots: Vec<(Selector, LocId)>,
}

#[derive(Default)]
pub(super) struct Origins {
    ids: HashMap<Origin, OriginId>,
    objects: IdxVec<OriginId, Object>,
    sets: IndexSet<Box<[OriginId]>>,
    effects: HashMap<InstanceId, Vec<Write>>,
    exposed: HashMap<InstanceId, Vec<OriginId>>,
    inventory: HashMap<InstanceId, Vec<OriginId>>,
    edges: IndexSet<Edge>,
    bases: HashMap<OriginId, LocId>,
    images: HashMap<(u32, OriginId), LocId>,
    pub(super) open_reads: HashMap<(InstanceId, Selector), Refs>,
}

impl Origins {
    pub(super) fn sizes(&self) -> [usize; 9] {
        [
            self.ids.len(),
            self.sets.len(),
            self.objects.iter().map(|o| o.slots.len()).sum(),
            self.effects.values().map(Vec::len).sum(),
            self.edges.len(),
            self.bases.len(),
            self.images.len(),
            self.exposed.values().map(Vec::len).sum(),
            self.inventory.values().map(Vec::len).sum(),
        ]
    }

    fn owner(&self, name: Origin) -> InstanceId {
        match name {
            Origin::Input(owner, _) => owner,
            Origin::Alloc(site) | Origin::Load(site, _) => {
                site.context[0].map_or(site.owner, |edge| self.edges[edge as usize].caller)
            }
        }
    }

    fn outward(&self, id: OriginId) -> Option<InstanceId> {
        let name = self.objects[id].name;
        (!matches!(name, Origin::Alloc(_))).then(|| self.owner(name))
    }

    fn residuals(&self, owner: InstanceId, key: Selector) -> impl Iterator<Item = LocId> + '_ {
        self.effects
            .get(&owner)
            .into_iter()
            .flatten()
            .filter_map(move |row| {
                (matches!(row.target, Target::Unknown(_)) && key.overlaps(row.key))
                    .then_some(row.slot)
            })
    }

    fn candidates(&self, owner: InstanceId, scope: Scope) -> &[OriginId] {
        let members = match scope {
            Scope::Exposed => &self.exposed,
            Scope::All => &self.inventory,
        };
        members.get(&owner).map_or(&[], Vec::as_slice)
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
        self.union(&[a, b])
    }

    /// Intern only the final set, even when a projection reads many overlapping slots.
    fn union(&mut self, sources: &[Refs]) -> Refs {
        match sources {
            [] => return Refs::Pending,
            [only] => return *only,
            _ => {}
        }
        let mut open = false;
        let mut present = false;
        let mut members = Members::Empty;
        let mut merged = Vec::new();
        for &source in sources {
            let (Refs::Open(next) | Refs::Known(next)) = source else {
                continue;
            };
            present = true;
            open |= source.is_open();
            if next == Members::Empty || next == members {
                continue;
            }
            if members == Members::Empty {
                members = next;
            } else {
                if merged.is_empty() {
                    merged.extend_from_slice(self.members(&Refs::Known(members)));
                }
                merged.extend_from_slice(self.members(&source));
            }
        }
        if !merged.is_empty() {
            merged.sort_unstable();
            merged.dedup();
            let index = self
                .sets
                .get_index_of(merged.as_slice())
                .unwrap_or_else(|| self.sets.insert_full(merged.into_boxed_slice()).0);
            members = Members::Set(index as u32);
        }
        if open {
            Refs::Open(members)
        } else if present {
            Refs::Known(members)
        } else {
            Refs::Pending
        }
    }
}

impl Facts {
    fn intern(&mut self, name: Origin) -> OriginId {
        if let Some(&id) = self.origins.ids.get(&name) {
            return id;
        }
        let owner = self.origins.owner(name);
        let id = self.origins.objects.push(Object {
            name,
            exposed: false,
            slots: Vec::new(),
        });
        self.origins.ids.insert(name, id);
        self.origins.inventory.entry(owner).or_default().push(id);
        self.mark(Fact::Inventory(owner));
        id
    }

    fn input(&mut self, owner: InstanceId, port: Port) -> Refs {
        Refs::one(self.intern(Origin::Input(owner, port)))
    }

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
                let storage = &origins.objects[object];
                if storage.exposed {
                    let owner = origins.owner(storage.name);
                    for slot in origins.residuals(owner, Selector::Element) {
                        element = types.join(element, self.values[slot].ty);
                    }
                }
                for &(key, slot) in &storage.slots {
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

    fn write_slot(&mut self, types: &mut TypeTable, slot: LocId, value: Value) -> bool {
        let old = self.values[slot];
        self.write(types, slot, value.ty);
        self.write_refs(slot, value.refs);
        old != self.values[slot]
    }

    fn publish(&mut self, owner: InstanceId, target: Target, key: Selector, slot: LocId) {
        self.origins
            .effects
            .entry(owner)
            .or_default()
            .push(Write { target, key, slot });
        self.mark(Fact::Effects(owner));
    }

    fn read_slots(
        &self,
        subscriptions: &mut Subscriptions,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
        sources: &mut Vec<Refs>,
    ) {
        subscriptions.read(reader, Fact::Origin(base));
        for &(stored, loc) in &self.origins.objects[base].slots {
            if key.overlaps(stored) {
                subscriptions.read(reader, Fact::Storage(loc));
                sources.push(self.values[loc].refs);
            }
        }
    }

    /// The open remainder has the same candidates at every site in a body.
    /// Its first read subscribes to all of them. Later writes requeue this reader.
    fn open_projection(
        &mut self,
        subscriptions: &mut Subscriptions,
        reader: InstanceId,
        key: Selector,
    ) -> Refs {
        if let Some(&refs) = self.origins.open_reads.get(&(reader, key)) {
            return refs;
        }
        subscriptions.read(reader, Fact::Exposed(reader));
        let mut sources = vec![Refs::UNKNOWN];
        for &base in self.origins.candidates(reader, Scope::Exposed) {
            self.read_slots(subscriptions, reader, base, key, &mut sources);
        }
        let refs = self.origins.union(&sources);
        self.origins.open_reads.insert((reader, key), refs);
        refs
    }

    fn load(
        &mut self,
        subscriptions: &mut Subscriptions,
        reader: InstanceId,
        site: Site,
        bases: Refs,
        key: Selector,
    ) -> Refs {
        let mut sources = Vec::new();
        let mut pending = Vec::new();
        let mut exposed = bases.is_open();
        if bases.is_open() {
            sources.push(self.open_projection(subscriptions, reader, key));
        }
        for &base in self.origins.members(&bases) {
            if self.origins.outward(base).is_some() {
                pending.push(Refs::one(base));
            }
            exposed |= self.origins.objects[base].exposed;
            if !bases.is_open() || !self.origins.objects[base].exposed {
                self.read_slots(subscriptions, reader, base, key, &mut sources);
            }
        }
        if exposed {
            subscriptions.read(reader, Fact::Effects(reader));
            for slot in self.origins.residuals(reader, key) {
                subscriptions.read(reader, Fact::Storage(slot));
                sources.push(self.values[slot].refs);
            }
        }
        if !pending.is_empty() {
            let load = self.intern(Origin::Load(site, key));
            let loc = if let Some(&loc) = self.origins.bases.get(&load) {
                loc
            } else {
                let loc = self.alloc(Ty::BOTTOM);
                self.origins.bases.insert(load, loc);
                loc
            };
            let bases = self.origins.union(&pending);
            self.write_refs(loc, bases);
            sources.push(Refs::one(load));
        }
        self.origins.union(&sources)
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
