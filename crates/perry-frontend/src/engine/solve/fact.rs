use super::{
    Slot,
    arithmetic::{Apply, Binary, Operand},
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
    Copy(Slot),
    Unary(Apply, Slot),
    Binary(Binary, Slot, Slot),
    Select(Key, Part, Port<Slot>),
    Name(Object, Part, Port<Slot>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Publish(Slot, Datum),
    Consume(Slot, Use),
    Site(Access),
    Declare(Slot, Part, Property),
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
                    u.receive(d, t)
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |f:Fact| out==Some(f) <==> #[trigger] delivery(t,self,d,f)))]
    fn receive(self, d: Datum, t: &TypeTable) -> Option<Fact> {
        use Fact::*;
        let value = match (self, d) {
            (Self::Copy(t), Datum::Descriptor(part, key)) => return Some(Declare(t, part, key)),
            (Self::Copy(t), _) => return Some(Publish(t, d)),
            (_, Datum::Descriptor(..)) => return None,
            (Self::Binary(op, r, out), Datum::Value(v)) => {
                let lhs = Operand::of(t.kind(v.ty));
                return Some(Consume(r, Use::Unary(Apply::Right(op, lhs), out)));
            }
            (Self::Unary(op, out), Datum::Value(v)) => {
                return Some(Publish(
                    out,
                    Datum::Value(Value::scalar(op.result(t.kind(v.ty)))),
                ));
            }
            (_, Datum::Value(v)) => v,
        };
        let (object, part, key, port) = match self {
            Self::Select(key, part, port) => {
                let object = value.identity()?;
                match key {
                    Key::Fixed(k) => (object, part, k, port),
                    Key::Capture(id) => {
                        return Some(Site(Access {
                            object,
                            property: Selector::Capture(id),
                            port,
                        }));
                    }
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
            Self::Copy(_) | Self::Unary(..) | Self::Binary(..) => return None,
        };
        Some(Site(Access {
            object,
            property: Selector::Member(part, key),
            port,
        }))
    }
}
