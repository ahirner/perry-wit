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
    Callable(Slot, Option<(u32, bool)>),
    Builtin(Property, Slot),
    Unary(Apply, Slot),
    Binary(Binary, Slot, Slot),
    Select(u32, Key, Part, Port<Slot>),
    Capability(
        u32,
        crate::engine::relation::OriginId,
        Slot,
        Part,
        Port<Slot>,
    ),
    Name(u32, Object, Part, Port<Slot>),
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==select(group,r)))]
    pub(super) fn member(group: u32, r: Reference) -> Self {
        match (r.edit.part(), r.edit.port()) {
            (Part::Presence, Port::Read(at)) => Self::Publish(
                at,
                Datum::Value(Value::scalar(crate::engine::types::Ty::BOOLEAN)),
            ),
            _ => Self::Consume(
                r.storage(),
                Use::Select(
                    if matches!(r.edit.port(), Port::Write(_)) {
                        group
                    } else {
                        0
                    },
                    r.key,
                    r.edit.part(),
                    r.edit.port(),
                ),
            ),
        }
    }
}

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self!=other,crate::root::current(old(dirs),t),ensures crate::root::current(final(dirs),t), forall |f:Fact| out==Some(f) <==> #[trigger] interaction(t,self,other,f)))]
    pub(super) fn interact(
        self,
        other: Self,
        t: &TypeTable,
        dirs: &mut Directories,
    ) -> Option<Self> {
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
                    _ if matches!(
                        write.property,
                        Selector::Member(Part::Redefined | Part::Descriptor, _)
                    ) && !matches!(
                        read.property,
                        Selector::Member(Part::Getter | Part::Setter, _)
                    ) =>
                    {
                        Publish(target, Datum::Value(Value::dynamic(Provenance::Open)))
                    }
                    _ => Consume(source, Use::Copy(target)),
                })
            }
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Use {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.output()))]
    pub(super) fn output(self) -> Slot {
        match self {
            Self::Copy(i)
            | Self::Resume(_, i)
            | Self::Resolve(_, i)
            | Self::Callable(i, _)
            | Self::Builtin(_, i)
            | Self::Unary(_, i)
            | Self::Binary(_, _, i)
            | Self::Select(_, _, _, Port::Read(i) | Port::Write(i))
            | Self::Capability(_, _, _, _, Port::Read(i) | Port::Write(i))
            | Self::Name(_, _, _, Port::Read(i) | Port::Write(i)) => i,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==access(site)))]
fn observe(site: Access) -> Fact {
    match (site.object, site.port) {
        (Object::Exposed, Port::Read(r)) => {
            Fact::Publish(r, Datum::Value(Value::dynamic(Provenance::Open)))
        }
        _ => Fact::Site(site),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires crate::root::current(old(dirs),t),ensures crate::root::current(final(dirs),t), forall |f:Fact| out==Some(f) <==> #[trigger] delivery(t,rule,d,f)))]
fn receive(rule: Use, d: Datum, t: &TypeTable, dirs: &mut Directories) -> Option<Fact> {
    use crate::engine::types::Ty;
    use Fact::*;
    let out = rule.output();
    let v = match d {
        Datum::Descriptor(p, k) if matches!(rule, Use::Copy(_)) => return Some(Declare(out, p, k)),
        Datum::Descriptor(..) => return None,
        Datum::Value(v) => v,
    };
    let value = match rule {
        Use::Copy(_) => v,
        Use::Resolve(id, _) if v.ty != Ty::PENDING => Value {
            ty: Ty::PENDING,
            origin: Provenance::Object(id),
        },
        Use::Resolve(..) => v,
        Use::Resume(property, _) if v.ty == Ty::PENDING => {
            return Some(observe(Access {
                group: 0,
                object: v.identity()?,
                property,
                port: Port::Read(out),
            }));
        }
        Use::Resume(Selector::Fulfilled, _) => v,
        Use::Callable(_, test) => {
            use crate::engine::types::FuncIdentity::*;
            let TyKind::Func(Static(f) | Fresh(f) | Capturing(f)) = t.kind(v.ty) else {
                return None;
            };
            if let Some((mask, yes)) = test {
                if (f.0 & mask != 0) != yes {
                    return None;
                }
            }
            v
        }
        Use::Resume(..) => return None,
        Use::Unary(op, _) => op.result(t.kind(v.ty), v),
        Use::Binary(op, r, _) => {
            let lhs = Operand::of(t.kind(v.ty));
            return Some(Consume(r, Use::Unary(Apply::Right(op, lhs), out)));
        }
        Use::Builtin(key, _) => {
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
                let fields = Addressing::declared(t, id, dirs);
                let known = fields.get(&(n.index() as u32)) == Some(&true);
                let fallback = match k {
                    TyKind::Instance(owner, _) if !known => {
                        Value::dynamic(Provenance::Inherited(owner, n))
                    }
                    TyKind::Instance(..) => Value::scalar(Ty::VOID),
                    _ if known => return None,
                    _ => Value::scalar(Ty::VOID),
                };
                return Some(Publish(out, Datum::Value(fallback)));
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
                    return Some(Publish(out, Datum::Value(value)));
                }
            }
            match key {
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
            }
        }
        Use::Capability(group, registry, key, part, port) => {
            let object = match v.identity()? {
                Object::Exposed => Object::Local(registry),
                local => local,
            };
            return Some(Consume(key, Use::Name(group, object, part, port)));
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
            return Some(observe(Access {
                group,
                object,
                property,
                port,
            }));
        }
        Use::Name(group, object, part, port) => {
            let k = match v.origin {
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
            return Some(observe(Access {
                group,
                object,
                property: part.selector(k),
                port,
            }));
        }
    };
    Some(Publish(out, Datum::Value(value)))
}
