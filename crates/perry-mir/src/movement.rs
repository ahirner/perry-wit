use crate::{
    Carrier, RegisterTypes,
    join::Monotone,
    site::{Crossing, Wire},
};
use pliron::r#type::TypeHandle;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Movement {
    pub source: TypeHandle,
    pub target: TypeHandle,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Payload {
    Empty,
    Keep,
    Number,
    View,
    Boxed,
    Inject { case: usize, payload: TypeHandle },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Packing {
    Alias,
    Dynamic,
    Change {
        from: Carrier<TypeHandle>,
        into: Carrier<TypeHandle>,
        payload: Payload,
    },
}

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Description;

pub trait Layouts: Description {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.shape(h)))]
    fn carrier(&self, h: TypeHandle) -> Carrier<TypeHandle>;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.shared(a,b)))]
    fn compatible(&self, a: TypeHandle, b: TypeHandle) -> bool;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.variant(a,b)))]
    fn member(&self, a: TypeHandle, b: TypeHandle) -> Option<usize>;
}

impl Movement {
    /// A dynamic property read can recover a proved scalar without
    /// reconstructing an object that might still have live aliases.
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.is_some()==self.scalar_read(*layouts,*types),
        out matches Some(h) ==> h==if self.target==types.integer{types.number}else{self.target}))]
    pub fn scalar_transport(
        self,
        layouts: &impl Layouts,
        types: &RegisterTypes,
    ) -> Option<TypeHandle> {
        if self.source != types.dynamic || self.target == types.dynamic {
            return None;
        }
        let h = layouts.carrier(self.target).present;
        if self.target == types.integer {
            Some(types.number)
        } else if h == types.number || h == types.string || h == types.boolean {
            Some(self.target)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.preserves(*layouts,*types,out)))]
    pub fn packing(self, layouts: &impl Layouts, types: &RegisterTypes) -> Option<Packing> {
        if self.source == self.target {
            return Some(Packing::Alias);
        }
        if self.target == types.dynamic {
            return Some(Packing::Dynamic);
        }
        let from = layouts.carrier(self.source);
        let into = layouts.carrier(self.target);
        if !from.absent.is_subset_of(into.absent) {
            return None;
        }
        let (a, b) = (from.present, into.present);
        let payload = if a == b {
            Payload::Keep
        } else if a == types.never {
            Payload::Empty
        } else if a == types.integer && b == types.number {
            Payload::Number
        } else if b == types.dynamic {
            Payload::Boxed
        } else if layouts.compatible(a, b) {
            Payload::View
        } else {
            let payload = if a == types.integer { types.number } else { a };
            Payload::Inject {
                case: layouts.member(payload, b)?,
                payload,
            }
        };
        Some(Packing::Change {
            from,
            into,
            payload,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Expression;
#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Machine;

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Operand;

pub enum Step {
    Graph(TypeHandle),
    Float(TypeHandle),
    View(TypeHandle),
    Inject(usize, TypeHandle),
    Wrap(TypeHandle),
    Extend(TypeHandle),
    Literal(crate::Absent, TypeHandle),
}

pub trait Write {
    type Value: Operand;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.image()==op.perform(v.image())))]
    fn apply(&mut self, op: Step, v: Self::Value) -> Self::Value;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out matches Some(a) ==> v.image().bits==Bits::Missing(a)))]
    fn literal(&self, v: &Self::Value) -> Option<crate::Absent>;
}

impl Packing {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.admits(v.image(),target),
        ensures out matches Some(x) && self.recovers(v.image(),target,x.image())))]
    pub fn write<W: Write>(self, mut w: W, v: W::Value, target: TypeHandle) -> Option<W::Value> {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(Bits::read,3); }
        let Self::Change {
            from,
            into,
            payload,
        } = self
        else {
            return Some(if matches!(self, Self::Alias) {
                v
            } else {
                w.apply(Step::Graph(target), v)
            });
        };
        if from.absent.is_some() {
            return Some(match payload {
                Payload::Keep => w.apply(Step::Extend(target), v),
                Payload::Empty => {
                    let a = w.literal(&v)?;
                    w.apply(Step::Literal(a, target), v)
                }
                _ => return None,
            });
        }
        let p = match payload {
            Payload::Keep => v,
            Payload::Empty => return None,
            Payload::Number => w.apply(Step::Float(into.present), v),
            Payload::View => w.apply(Step::View(into.present), v),
            Payload::Boxed => w.apply(Step::Graph(into.present), v),
            Payload::Inject { case, payload } => {
                let x = if from.present == payload {
                    v
                } else {
                    w.apply(Step::Float(payload), v)
                };
                w.apply(Step::Inject(case, into.present), x)
            }
        };
        Some(if into.absent.is_some() {
            w.apply(Step::Wrap(target), p)
        } else {
            p
        })
    }
}

pub enum Decoder {
    Json,
    Wire,
}

pub trait Projection: Machine {
    type Value: Expression;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.origin()==v.origin()))]
    fn graph(&mut self, v: Self::Value) -> Self::Value;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.instruction()==(v.origin(),ty,decoder)))]
    fn decode(self, v: Self::Value, ty: TypeHandle, decoder: Decoder) -> Self::Value;
}

pub enum Transport {
    Direct(Packing),
    Import,
    Export,
}

impl<T, V> Crossing<T, V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
        readback::<W::Reader>(out.instruction(), v.origin(), self.target)))]
    pub fn project<W: Projection>(&self, mut writer: W, v: W::Value) -> W::Value {
        let graph = writer.graph(v);
        writer.decode(graph, self.target, Decoder::Wire)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.delivers(*layouts,*types,Some(out))))]
    pub fn transport(&self, layouts: &impl Layouts, types: &RegisterTypes) -> Transport {
        let edge = Movement {
            source: self.source,
            target: self.target,
        };
        if matches!(self.port, Wire::Parameter(_))
            && self.source != self.target
            && (self.target == types.dynamic
                || layouts.carrier(self.target).present == types.dynamic)
        {
            return Transport::Import;
        }
        match edge.packing(layouts, types) {
            Some(p) => Transport::Direct(p),
            None => match self.port {
                Wire::Parameter(_) => Transport::Import,
                Wire::Result => Transport::Export,
            },
        }
    }
}
