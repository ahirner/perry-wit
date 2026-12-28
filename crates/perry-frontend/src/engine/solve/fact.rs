use super::{
    InventoryId,
    member::{Access, Key, Object, Port, Reference},
    property::{Part, Property, Provenance, Selector, Value},
};
use crate::engine::types::TypeTable;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Datum {
    Value(Value),
    Descriptor(Part, Property),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Use {
    Copy(InventoryId),
    Select(Key, Part, Port<InventoryId>),
    Name(Object, Part, Port<InventoryId>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Publish(InventoryId, Datum),
    Consume(InventoryId, Use),
    Site(Access),
    Declare(InventoryId, Part, Property),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==select(r)))]
    pub(super) fn member(r: Reference) -> Self {
        Self::Consume(r.storage(), Use::Select(r.key, r.part, r.port))
    }
}

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures forall |f:Fact| out==Some(f) <==> #[trigger] interaction(t,self,other,f)))]
    pub(super) fn interact(self, other: Self, t: &TypeTable) -> Option<Self> {
        use Fact::*;
        match (self, other) {
            (Publish(i, d), Consume(j, u)) | (Consume(j, u), Publish(i, d)) => {
                if i == j {
                    u.receive(d)
                } else {
                    None
                }
            }
            (Site(a), Site(b)) => {
                let edge = a.connect(b, t)?;
                Some(Consume(edge.source, Use::Copy(edge.target)))
            }
            (Declare(i, p, k), Declare(j, q, w)) if i == j && p == q && k == w => {
                Some(Publish(i, Datum::Descriptor(p, k.unresolved())))
            }
            _ => None,
        }
    }
}

impl Use {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |f:Fact| out==Some(f) <==> #[trigger] delivery(self,d,f)))]
    fn receive(self, d: Datum) -> Option<Fact> {
        use Fact::*;
        let value = match (self, d) {
            (Self::Copy(t), Datum::Descriptor(part, key)) => return Some(Declare(t, part, key)),
            (Self::Copy(t), _) => return Some(Publish(t, d)),
            (_, Datum::Descriptor(..)) => return None,
            (_, Datum::Value(v)) => v,
        };
        let (object, part, key, port) = match self {
            Self::Select(key, part, port) => {
                let object = match value.origin {
                    Provenance::Object(id) => Object::Local(id),
                    Provenance::Open => Object::Exposed,
                    _ => return None,
                };

                match key {
                    Key::Fixed(k) => (object, part, k, port),
                    Key::Computed(i) => return Some(Consume(i, Self::Name(object, part, port))),
                }
            }
            Self::Name(object, part, port) => {
                let k = match value.origin {
                    Provenance::Key(k) => k,
                    _ => Property::Any,
                };
                (object, part, k, port)
            }
            Self::Copy(_) => return None,
        };
        Some(Site(Access {
            object,
            property: Selector::Member(part, key),
            port,
        }))
    }
}
