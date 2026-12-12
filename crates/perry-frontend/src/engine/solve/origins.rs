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
        let known = self.origins.members(&bases).len();
        let candidates = if bases.is_open() {
            subscriptions.read(reader, Fact::Exposed(reader));
            self.origins.candidates(reader, Scope::Exposed).len()
        } else {
            0
        };
        for i in 0..known + candidates {
            let base = if i < known {
                self.origins.members(&bases)[i]
            } else {
                self.origins.candidates(reader, Scope::Exposed)[i - known]
            };
            if self.origins.outward(base).is_some() {
                pending = self.origins.join(pending, Refs::one(base));
            }
            if i < known {
                self.slot(base, key);
            }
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
            let load = self.intern(Origin::Load(site, key));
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
