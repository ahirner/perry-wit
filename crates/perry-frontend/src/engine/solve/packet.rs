use super::{
    HashMap, InstanceId, Reader, Slot, TypeTable, Value,
    agenda::Agenda,
    fact::Fact,
    index::Node,
    member::{Access, Object, Port},
    property::{Property, Provenance, Selector},
    transfer::Transfer,
};
use crate::engine::relation::OriginId;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum PortId {
    Register(u32),
    Field(usize, Selector, Option<OriginId>),
}

#[derive(Default)]
pub(super) struct Interface(pub(super) Vec<(PortId, Value)>);

pub(super) type Word = (
    (usize, Option<(u32, u32)>),
    (u32, (u32, u32)),
    (usize, u32),
    Option<Atom>,
);

impl PortId {
    pub(super) fn word(self, value: Value, index: Option<usize>) -> Word {
        let (position, destination, property) = match self {
            Self::Register(r) => (r as usize, None, (0, (0, 0))),
            Self::Field(i, p, route) => (
                i,
                match route {
                    Some(o) => Some(o.0),
                    None => None,
                },
                match p {
                    Selector::Member(part, k) => (8 + part as u32, k.name()),
                    Selector::Prototype => (1, (0, 0)),
                    Selector::Absent(k) => (2, k.name()),
                    Selector::Has(k) => (3, k.name()),
                    Selector::Holes => (4, (0, 0)),
                    Selector::Fulfilled => (5, (0, 0)),
                    Selector::Rejected => (6, (0, 0)),
                    Selector::Capture(id) => (7, (id.0, 0)),
                },
            ),
        };
        match (value, index) {
            (v, Some(i)) => ((position, destination), property, (i, v.ty.0), None),
            (d, _) => ((position, destination), property, (0, 0), Some(d.atom())),
        }
    }
}

impl Interface {
    pub(super) fn signature(&self, names: &Names, spare: &mut Vec<Word>) -> Vec<Word> {
        let mut words = Vec::new();
        if spare.len() < self.0.len() {
            words = Vec::with_capacity(self.0.len());
        } else {
            std::mem::swap(&mut words, spare);
            words.clear();
        }
        for i in 0..self.0.len() {
            let (port, payload) = self.0[i];
            words.push(port.word(payload, names.position(payload)));
        }
        words
    }
}

pub(super) struct Names {
    pub(super) objects: Vec<OriginId>,
    pub(super) ids: HashMap<(u32, u32), usize>,
}

impl Names {
    fn position(&self, d: Value) -> Option<usize> {
        match d.object() {
            Some(o) if !o.shared() => Some(*self.ids.get(&o.0).unwrap()),
            _ => None,
        }
    }

    pub(super) fn new() -> Self {
        Self {
            objects: Vec::new(),
            ids: HashMap::default(),
        }
    }
    pub(super) fn bind(&mut self, o: OriginId) -> usize {
        if let Some(&v) = self.ids.get(&o.0) {
            return v;
        }
        let n = self.objects.len();
        self.ids.insert(o.0, n);
        self.objects.push(o);
        n
    }
}

impl Property {
    pub(super) fn name(self) -> (u32, u32) {
        match self {
            Self::Field(id) => (0, id.0),
            Self::Symbol(id) => (2, id.0),
            Self::AnySymbol => (3, 0),
            Self::Item(i) => (4, i),
            Self::Element => (5, 0),
            Self::Index => (6, 0),
            Self::Any => (7, 0),
        }
    }
}

pub(super) type Atom = (u32, u32, (u32, u32));
impl Value {
    pub(super) fn atom(self) -> Atom {
        let (tag, data) = match self.origin {
            Provenance::Scalar => (0, (0, 0)),
            Provenance::Missing => (1, (0, 0)),
            Provenance::Open => (2, (0, 0)),
            Provenance::Object(o) => (3, o.0),
            Provenance::Key(k) => (4, k.name()),
            Provenance::Inherited(id, name) => (5, (id, name.0)),
        };
        (tag, self.ty.0, data)
    }
    pub(super) fn object(self) -> Option<OriginId> {
        match self.origin {
            Provenance::Object(o) => Some(o),
            _ => None,
        }
    }
    pub(super) fn on(self, o: OriginId) -> Self {
        Self {
            origin: Provenance::Object(o),
            ..self
        }
    }
}

impl Interface {
    pub(super) fn observe(
        &mut self,
        rows: &mut Transfer,
        roots: &[(u32, Slot)],
        names: &mut Names,
        formals: usize,
        reader: Reader,
        t: &TypeTable,
    ) {
        self.0.clear();
        for j in 0..roots.len() {
            let (reg, at) = roots[j];
            rows.subscribe(Node::Slot(at), reader, t);
            self.row(&mut rows.index, at, PortId::Register(reg), names, t);
        }
        let mut i = 0;
        while i < names.objects.len() {
            let o = names.objects[i];
            rows.subscribe(Node::Object(Object::Local(o)), reader, t);
            let mut cursor = 0;
            while let Some(Fact::Site(access)) =
                rows.index
                    .next(Node::Object(Object::Local(o)), &mut cursor, t)
            {
                let Port::Write(slot) = access.port else {
                    unreachable!()
                };
                if i < formals && slot.0.0 == u32::MAX - 1 {
                    continue;
                }
                rows.subscribe(Node::Slot(slot), reader, t);
                self.row(
                    &mut rows.index,
                    slot,
                    PortId::Field(i, access.property, access.writeback()),
                    names,
                    t,
                );
            }
            i += 1;
        }
    }
    fn row(
        &mut self,
        index: &mut super::index::Index,
        at: Slot,
        port: PortId,
        names: &mut Names,
        t: &TypeTable,
    ) {
        let mut cursor = 0;
        while let Some(Fact::Publish(_, d)) = index.next(Node::Slot(at), &mut cursor, t) {
            if let Some(o) = d.object() {
                if !o.shared() {
                    names.bind(o);
                }
            }
            self.0.push((port, d));
        }
    }

    pub(super) fn send(
        &self,
        dst: InstanceId,
        exits: Option<[Slot; 3]>,
        objects: Binding,
        names: &Names,
        store: &mut Store,
        q: &mut Agenda,
    ) -> Option<Vec<(OriginId, Slot)>> {
        let mut fields = Vec::new();
        let input = exits.is_none();
        for j in 0..self.0.len() {
            let (p, x) = self.0[j];
            let value = match names.position(x) {
                Some(i) => x.on(objects.get(i)),
                None => x,
            };
            let at = match p {
                PortId::Register(r) => match exits {
                    Some(e) => e[r as usize],
                    None => dst.local(r),
                },
                PortId::Field(i, property, destination) => {
                    let n = u32::try_from(store.atoms.len()).ok()?;
                    let id = *store.atoms.entry(value.atom()).or_insert(n);
                    let slot = Slot((u32::MAX - if input { 1 } else { 2 }, id));
                    if let (false, Some(o)) = (input, x.object()) {
                        if !o.shared() {
                            fields.push((o, slot));
                        }
                    }
                    let (object, group) = match destination {
                        Some(o) => (o, objects.get(i).0.0),
                        None => (objects.get(i), 0),
                    };
                    q.push(Fact::Site(Access {
                        group,
                        object: Object::Local(object),
                        property,
                        port: Port::Write(slot),
                    }));
                    slot
                }
            };
            q.push(Fact::Publish(at, value));
        }
        Some(fields)
    }
}

pub(super) struct Store {
    pub(super) atoms: HashMap<Atom, u32>,
}

impl Store {
    pub(super) fn new() -> Self {
        Self {
            atoms: HashMap::default(),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Binding<'a> {
    Entry(&'a [OriginId]),
    Reply {
        actuals: &'a [OriginId],
        group: usize,
        site: u32,
        _count: usize,
    },
}

impl Binding<'_> {
    fn get(self, i: usize) -> OriginId {
        match self {
            Self::Entry(xs) => xs[i],
            Self::Reply {
                actuals,
                group,
                site,
                ..
            } => {
                if i < actuals.len() {
                    actuals[i]
                } else if i == actuals.len() {
                    OriginId::module(group)
                } else {
                    OriginId::returned(site, (i - actuals.len() - 1) as u32, group == 0)
                }
            }
        }
    }
}
