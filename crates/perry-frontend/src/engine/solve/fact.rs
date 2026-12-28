use super::{
    InventoryId,
    member::{Access, Key, Object, Port, Reference},
    property::{Part, Property, Provenance, Selector, Value},
};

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

impl Use {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |f:Fact| out==Some(f) <==> #[trigger] delivery(self,d,f)))]
    pub(super) fn receive(self, d: Datum) -> Option<Fact> {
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
                proof_decl! { assert(identifies(value,object)); }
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
