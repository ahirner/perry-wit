use super::{
    Slot,
    arithmetic::{Apply, Binary, Operand},
    member::{Access, Key, Object, Port},
    property::{Part, Property, Provenance, Selector, Value},
};
use crate::engine::types::{Aggregate, Fields, TyKind, TypeTable};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Use {
    Copy(Slot),
    Resume(Selector, Slot),
    Resolve(crate::engine::relation::OriginId, Slot),
    Callable(Slot, Option<(u32, bool)>),
    Builtin(Property, Slot),
    Unary(Apply, Slot),
    Binary(Binary, Slot, Slot),
    Select(u32, Key, Part, Port<Slot>),
    Capability(u32, Slot, Part, Port<Slot>),
    Name(u32, Object, Part, Port<Slot>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Publish(Slot, Value),
    Consume(Slot, Use),
    Site(Access),
}

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(dirs).ready(t),ensures final(dirs).ready(t), forall |f:Fact| out==Some(f) <==> #[trigger] interaction(t,self,other,f)))]
    pub(super) fn interact(self, other: Self, t: &TypeTable, dirs: &mut Fields) -> Option<Self> {
        use Fact::*;
        proof_decl! {reveal(interaction);}
        match (self, other) {
            (Publish(i, d), Consume(j, u)) | (Consume(j, u), Publish(i, d)) => {
                if i == j {
                    receive(u, d, t, dirs)
                } else {
                    None
                }
            }
            (Site(a), Site(b)) => {
                let (read, write, source, target) = match (a.port, b.port) {
                    (Port::Read(r), Port::Write(w)) => (a, b, w, r),
                    (Port::Write(w), Port::Read(r)) => (b, a, w, r),
                    _ => return None,
                };
                if matches!(read.object, Object::Exposed)
                    || read.object != write.object
                    || write.writeback().is_some()
                    || !read.property.overlaps(write.property, t)
                {
                    return None;
                }
                Some(match write.property {
                    Selector::Member(Part::Retained, _)
                        if matches!(
                            read.property,
                            Selector::Member(Part::Getter | Part::Setter, _)
                        ) =>
                    {
                        let object = Object::Local(crate::engine::relation::OriginId::module(0));
                        Site(Access { object, ..read })
                    }
                    _ if matches!(
                        write.property,
                        Selector::Member(Part::Redefined | Part::Descriptor | Part::Retained, _)
                    ) && !matches!(
                        read.property,
                        Selector::Member(Part::Getter | Part::Setter, _)
                    ) =>
                    {
                        Publish(target, Value::dynamic(Provenance::Open))
                    }
                    _ => Consume(source, Use::Copy(target)),
                })
            }
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==access(site)))]
fn observe(site: Access) -> Fact {
    match (site.object, site.port) {
        (Object::Exposed, Port::Read(r)) => Fact::Publish(r, Value::dynamic(Provenance::Open)),
        _ => Fact::Site(site),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(dirs).ready(t),ensures final(dirs).ready(t), forall |f:Fact| out==Some(f) <==> #[trigger] delivery(t,rule,v,f)))]
fn receive(rule: Use, v: Value, t: &TypeTable, dirs: &mut Fields) -> Option<Fact> {
    use crate::engine::types::Ty;
    use Fact::*;
    Some(match rule {
        Use::Copy(out) => Publish(out, v),
        Use::Resolve(id, out) if v.ty != Ty::PENDING => Publish(
            out,
            Value {
                ty: Ty::PENDING,
                origin: Provenance::Object(id),
            },
        ),
        Use::Resolve(_, out) => Publish(out, v),
        Use::Resume(property, out) if v.ty == Ty::PENDING => observe(Access {
            group: 0,
            object: v.identity()?,
            property,
            port: Port::Read(out),
        }),
        Use::Resume(Selector::Fulfilled, out) => Publish(out, v),
        Use::Callable(out, test) => {
            use crate::engine::types::FuncIdentity::*;
            let TyKind::Func(Static(f) | Fresh(f) | Capturing(f)) = t.kind(v.ty) else {
                return None;
            };
            if let Some((mask, yes)) = test {
                if (f.0 & mask != 0) != yes {
                    return None;
                }
            }
            Publish(out, v)
        }
        Use::Resume(..) => return None,
        Use::Unary(op, out) => Publish(out, op.result(t.kind(v.ty), v)),
        Use::Binary(op, r, out) => {
            let lhs = Operand::of(t.kind(v.ty));
            Consume(r, Use::Unary(Apply::Right(op, lhs), out))
        }
        Use::Builtin(key, out) => {
            proof_decl! { reveal(builtin); }
            let k = t.kind(v.ty);
            if matches!(
                k,
                TyKind::Null | TyKind::Void | TyKind::Never | TyKind::Bottom
            ) {
                return None;
            }
            let list = matches!(
                k,
                TyKind::ListLiteral | TyKind::Fixed(Aggregate::Array(_) | Aggregate::Tuple(_))
            );
            if let (
                Property::Field(n),
                TyKind::RecordLiteral(id)
                | TyKind::Instance(_, id)
                | TyKind::Fixed(Aggregate::Record(id)),
            ) = (key, k)
            {
                let known = t.required(dirs, id, n);
                let fallback = match k {
                    TyKind::Instance(owner, _) if !known => {
                        Value::dynamic(Provenance::Inherited(owner, n))
                    }
                    TyKind::Instance(..) => Value::scalar(Ty::VOID),
                    _ if known => return None,
                    _ => Value::scalar(Ty::VOID),
                };
                return Some(Publish(out, fallback));
            }
            if let (Property::Field(n), TyKind::Native(h)) = (key, k) {
                use super::root::Getter;
                if let Some(g) = Getter::select(t, h, n) {
                    let value = if matches!(g, Getter::Buffer) {
                        Value {
                            ty: t.buffer,
                            origin: Provenance::Open,
                        }
                    } else {
                        Value::scalar(Ty::NUMBER)
                    };
                    return Some(Publish(out, value));
                }
            }
            let value = match key {
                Property::Field(n)
                    if (list
                        || matches!(
                            k,
                            TyKind::Literal(_) | TyKind::Scalar(perry_mir::Primitive::String)
                        ))
                        && t.is_length(n) =>
                {
                    Value::scalar(Ty::NUMBER)
                }
                _ if list && matches!(key, Property::Item(_) | Property::Index) => {
                    Value::scalar(Ty::VOID)
                }
                _ => Value::dynamic(Provenance::Open),
            };
            Publish(out, value)
        }
        Use::Capability(group, key, part, port) => {
            let object = match v.identity()? {
                Object::Exposed => Object::Local(crate::engine::relation::OriginId::module(0)),
                local => local,
            };
            Consume(key, Use::Name(group, object, part, port))
        }
        Use::Select(group, key, part, port) => {
            let object = v.identity()?;
            if part == Part::Gap
                && !matches!(
                    t.kind(v.ty),
                    TyKind::ListLiteral | TyKind::Fixed(Aggregate::Array(_))
                )
            {
                return None;
            }
            let property = match key {
                Key::Fixed(k) => part.selector(k),
                Key::Capture(id) => Selector::Capture(id),
                Key::Computed(i) => return Some(Consume(i, Use::Name(group, object, part, port))),
            };
            observe(Access {
                group,
                object,
                property,
                port,
            })
        }
        Use::Name(group, object, part, port) => {
            let k = match v.origin {
                Provenance::Key(k) => k,
                Provenance::Scalar => match t.kind(v.ty) {
                    TyKind::Literal(n) => Property::Field(n),
                    _ => Property::Any,
                },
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
            observe(Access {
                group,
                object,
                property: part.selector(k),
                port,
            })
        }
    })
}
