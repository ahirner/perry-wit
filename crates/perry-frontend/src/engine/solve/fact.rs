use super::{
    Idx,
    root::{Addressing, Directories},
};
use super::{
    Slot,
    arithmetic::{Apply, Binary, Operand},
    member::{Access, Key, Object, Port, Reference},
    property::{Part, Property, Provenance, Selector, Value},
};
use crate::engine::types::{Aggregate, TyKind, TypeTable};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Datum {
    Value(Value),
    Descriptor(Part, Property),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Use {
    Copy(Slot),
    Resume(Selector, Slot),
    Resolve(crate::engine::relation::OriginId, Slot),
    Callable(Slot),
    Builtin(Property, Slot),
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
        match (r.edit.part(), r.edit.port()) {
            (Part::Presence, Port::Read(at)) => Self::Publish(
                at,
                Datum::Value(Value::scalar(crate::engine::types::Ty::BOOLEAN)),
            ),
            _ => Self::Consume(
                r.storage(),
                Use::Select(r.key, r.edit.part(), r.edit.port()),
            ),
        }
    }
}

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires crate::root::current(old(dirs),t),ensures crate::root::current(final(dirs),t), forall |f:Fact| out==Some(f) <==> #[trigger] interaction(t,self,other,f)))]
    pub(super) fn interact(
        self,
        other: Self,
        t: &TypeTable,
        dirs: &mut Directories,
    ) -> Option<Self> {
        use Fact::*;
        match (self, other) {
            (Publish(i, d), Consume(j, u)) | (Consume(j, u), Publish(i, d)) => {
                if i == j {
                    receive(u, d, t, dirs)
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires crate::root::current(old(dirs),t),ensures crate::root::current(final(dirs),t), forall |f:Fact| out==Some(f) <==> #[trigger] delivery(t,rule,d,f)))]
fn receive(rule: Use, d: Datum, t: &TypeTable, dirs: &mut Directories) -> Option<Fact> {
    use Fact::*;
    let value = match (rule, d) {
        (Use::Copy(t), Datum::Descriptor(part, key)) => return Some(Declare(t, part, key)),
        (Use::Copy(t), _) => return Some(Publish(t, d)),
        (_, Datum::Descriptor(..)) => return None,
        (Use::Resolve(id, out), Datum::Value(v)) => {
            let value = if v.ty == crate::engine::types::Ty::PENDING {
                v
            } else {
                Value {
                    ty: crate::engine::types::Ty::PENDING,
                    origin: Provenance::Object(id),
                }
            };
            return Some(Publish(out, Datum::Value(value)));
        }
        (Use::Resume(property, out), Datum::Value(v)) => {
            if v.ty == crate::engine::types::Ty::PENDING {
                return Some(Site(Access {
                    object: v.identity()?,
                    property,
                    port: Port::Read(out),
                }));
            }
            return if property == Selector::Fulfilled {
                Some(Publish(out, d))
            } else {
                None
            };
        }
        (Use::Callable(out), Datum::Value(v)) => {
            return if matches!(t.kind(v.ty), crate::engine::types::TyKind::Func(_)) {
                Some(Publish(out, d))
            } else {
                None
            };
        }
        (Use::Binary(op, r, out), Datum::Value(v)) => {
            let lhs = Operand::of(t.kind(v.ty));
            return Some(Consume(r, Use::Unary(Apply::Right(op, lhs), out)));
        }
        (Use::Builtin(key, dst), Datum::Value(v)) => {
            proof_decl! { reveal(builtin); }
            use crate::engine::types::Ty;
            let k = t.kind(v.ty);
            if matches!(k, TyKind::Open | TyKind::Dynamic) {
                return Some(Publish(dst, Datum::Value(Value::dynamic(Provenance::Open))));
            }
            let list = matches!(
                k,
                TyKind::ListLiteral | TyKind::Fixed(Aggregate::Array(_) | Aggregate::Tuple(_))
            );
            if let (
                Property::Field(n),
                TyKind::RecordLiteral(id) | TyKind::Fixed(Aggregate::Record(id)),
            ) = (key, k)
            {
                let fields = Addressing::declared(t, id, dirs);
                return if fields.get(&(n.index() as u32)) == Some(&true) {
                    None
                } else {
                    Some(Publish(dst, Datum::Value(Value::scalar(Ty::VOID))))
                };
            }
            let ty = match key {
                Property::Field(n)
                    if (list
                        || matches!(
                            k,
                            TyKind::Literal(_) | TyKind::Scalar(perry_mir::Primitive::String)
                        ))
                        && t.is_length(n) =>
                {
                    Ty::NUMBER
                }
                _ if list && matches!(key, Property::Item(_) | Property::Index) => Ty::VOID,
                _ => return None,
            };
            return Some(Publish(dst, Datum::Value(Value::scalar(ty))));
        }
        (Use::Unary(op, out), Datum::Value(v)) => {
            return Some(Publish(
                out,
                Datum::Value(op.result(t.kind(v.ty), v.origin)),
            ));
        }
        (_, Datum::Value(v)) => v,
    };
    let (object, part, key, port) = match rule {
        Use::Select(key, part, port) => {
            let object = value.identity()?;
            if part == Part::Gap
                && !matches!(
                    t.kind(value.ty),
                    TyKind::ListLiteral | TyKind::Fixed(Aggregate::Array(_))
                )
            {
                return None;
            }
            match key {
                Key::Fixed(k) => (object, part, k, port),
                Key::Capture(id) => {
                    return Some(Site(Access {
                        object,
                        property: Selector::Capture(id),
                        port,
                    }));
                }
                Key::Computed(i) => return Some(Consume(i, Use::Name(object, part, port))),
            }
        }
        Use::Name(object, part, port) => {
            let k = match value.origin {
                Provenance::Key(k) => k,
                _ => Property::Any,
            };
            if part == Part::Gap
                && !match k {
                    Property::Field(n) => {
                        matches!(perry_mir::array_index(t.bytes(n)),Some(i) if i>0)
                    }
                    Property::Symbol(_) | Property::AnySymbol | Property::Item(0) => false,
                    _ => true,
                }
            {
                return None;
            }
            (object, part, k, port)
        }
        Use::Resolve(..)
        | Use::Resume(..)
        | Use::Callable(_)
        | Use::Builtin(..)
        | Use::Copy(_)
        | Use::Unary(..)
        | Use::Binary(..) => {
            return None;
        }
    };
    Some(Site(Access {
        object,
        property: part.selector(key),
        port,
    }))
}
