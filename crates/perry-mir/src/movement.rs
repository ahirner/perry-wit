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
