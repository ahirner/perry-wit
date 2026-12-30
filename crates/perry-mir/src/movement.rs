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

#[pliron::derive::pliron_attr(name = "perry.payload", format, verifier = "succ")]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Payload {
    Empty,
    Keep,
    Number,
    View,
    Boxed,
    Inject { case: usize, payload: TypeHandle },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Use {
    Store,
    Read { direct: bool },
}

impl Use {
    pub fn read<T>(access: &crate::site::Access<T>) -> Self {
        Self::Read {
            direct: matches!(access, crate::site::Access::Direct),
        }
    }
}

use std::marker::Sized as Description;

pub trait Layouts: Description {
    fn promise(&self, h: TypeHandle) -> TypeHandle;
    fn carrier(&self, h: TypeHandle) -> Carrier<TypeHandle>;
    fn compatible(&self, a: TypeHandle, b: TypeHandle) -> bool;
    fn member(&self, a: TypeHandle, b: TypeHandle) -> Option<usize>;
}

impl Movement {
    pub fn payload(
        layouts: &impl Layouts,
        types: &RegisterTypes,
        from: Carrier<TypeHandle>,
        into: Carrier<TypeHandle>,
    ) -> Option<Payload> {
        if !from.absent.is_subset_of(into.absent) {
            return None;
        }
        let (a, b) = (from.present, into.present);
        Some(if a == b {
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
        })
    }

    pub fn transfer<W: Write>(
        self,
        w: &mut W,
        mut v: W::Value,
        types: &RegisterTypes,
        mode: Use,
    ) -> Result<W::Value, W::Value> {
        use Operation::*;
        let target = self.target;
        let source = self.source;
        if source == target {
            return Ok(v);
        }
        if matches!(mode, Use::Read { direct: true })
            && source == types.number
            && target == types.integer
            && source != types.dynamic
            && target != types.never
        {
            return Ok(w.apply(Integer(target), v));
        }
        if target == types.dynamic {
            return Ok(w.apply(Apply(Payload::Boxed, target), v));
        }
        let layouts = w.layouts();
        let from = layouts.carrier(source);
        let into = layouts.carrier(target);
        let guarded = matches!(mode, Use::Read { .. }) && target != types.never;
        let payload = if guarded && source == types.dynamic {
            None
        } else {
            Self::payload(layouts, types, from, into)
        };
        let Some(payload) = payload else {
            if !guarded {
                return Err(v);
            }
            if source != types.dynamic {
                v = w.apply(Apply(Payload::Boxed, types.dynamic), v);
            }
            let number = if target == types.integer {
                Some(types.number)
            } else {
                None
            };
            return Ok(w.apply(Open(target, number), v));
        };
        let source = from.present;
        if let Some(states) = from.absent {
            let op = match payload {
                Payload::Keep => Extend(target),
                _ => Map(OptionalMap {
                    states,
                    source,
                    target,
                    payload,
                }),
            };
            return Ok(w.apply(op, v));
        }
        if matches!(payload, Payload::Empty) {
            return Err(v);
        }
        let (p, _) = payload.emit(w, v, source, into.present);
        Ok(if into.absent.is_some() {
            w.apply(Wrap(target), p)
        } else {
            p
        })
    }
}

pub trait Machine {
    type Table: Layouts;
}

use std::marker::Sized as Operand;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OptionalMap {
    pub states: crate::Absence,
    pub source: TypeHandle,
    pub target: TypeHandle,
    pub payload: Payload,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operation {
    Apply(Payload, TypeHandle),
    Open(TypeHandle, Option<TypeHandle>),
    Integer(TypeHandle),
    Wrap(TypeHandle),
    Extend(TypeHandle),
    Map(OptionalMap),
}

pub trait Write: Machine {
    fn layouts(&self) -> &Self::Table;
    type Value: Operand;
    fn apply(&mut self, op: Operation, v: Self::Value) -> Self::Value;
}

pub trait Control: Write {
    fn guard(
        &mut self,
        v: Self::Value,
        test: crate::Absent,
        translated: crate::Absent,
        target: TypeHandle,
    ) -> Self::Value;
    fn close(self, v: Self::Value, target: TypeHandle, present: bool) -> Self::Value;
}

impl Payload {
    fn emit<W: Write>(
        self,
        w: &mut W,
        mut v: W::Value,
        source: TypeHandle,
        target: TypeHandle,
    ) -> (W::Value, bool) {
        match self {
            Payload::Empty => return (v, false),
            Payload::Keep => return (v, true),
            Payload::Inject { payload, .. } if payload != source => {
                v = w.apply(Operation::Apply(Payload::Number, payload), v);
            }
            _ => {}
        }
        (w.apply(Operation::Apply(self, target), v), true)
    }

    pub fn emit_optional<W: Control>(
        self,
        mut w: W,
        mut v: W::Value,
        states: crate::Absence,
        source: TypeHandle,
        into: TypeHandle,
        target: TypeHandle,
    ) -> W::Value {
        use crate::Absent::*;
        if states.admits(Undefined) {
            v = w.guard(v, Undefined, Undefined, target);
            v = w.guard(v, Omitted, Omitted, target);
        }
        if states.admits(Null) {
            v = w.guard(v, Null, Null, target);
        }
        let (p, present) = self.emit(&mut w, v, source, into);
        w.close(p, target, present)
    }
}

pub enum Decoder {
    Json,
    Wire,
}

pub trait Projection: Write {
    fn import(self, v: Self::Value, ty: TypeHandle) -> Self::Value;
    fn graph(&mut self, v: Self::Value) -> Self::Value;
    fn decode(self, v: Self::Value, ty: TypeHandle, decoder: Decoder) -> Self::Value;
}

impl<T, V> Crossing<T, V> {
    pub fn send<W: Projection>(
        &self,
        mut writer: W,
        v: W::Value,
        types: &RegisterTypes,
    ) -> Option<W::Value> {
        let input = matches!(self.port, Wire::Parameter(_) | Wire::Reply);
        let layouts = writer.layouts();
        if input
            && self.source != self.target
            && (self.target == types.dynamic
                || layouts.carrier(self.target).present == types.dynamic)
        {
            return Some(writer.import(v, self.target));
        }
        let edge = Movement {
            source: self.source,
            target: self.target,
        };
        let v = match edge.transfer(&mut writer, v, types, Use::Store) {
            Ok(out) => return Some(out),
            Err(v) => v,
        };
        Some(if input {
            writer.import(v, self.target)
        } else {
            let graph = writer.graph(v);
            writer.decode(graph, self.target, Decoder::Wire)
        })
    }
}
