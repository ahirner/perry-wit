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

#[cfg_attr(
    not(verus_keep_ghost),
    pliron::derive::pliron_attr(name = "perry.payload", format, verifier = "succ")
)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Use {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==(Use::Read{direct:access is Direct})))]
    pub fn read<T>(access: &crate::site::Access<T>) -> Self {
        Self::Read {
            direct: matches!(access, crate::site::Access::Direct),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Description;

pub trait Layouts: Description {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.promise_type(h)))]
    fn promise(&self, h: TypeHandle) -> TypeHandle;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.shape(h)))]
    fn carrier(&self, h: TypeHandle) -> Carrier<TypeHandle>;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.shared(a,b)))]
    fn compatible(&self, a: TypeHandle, b: TypeHandle) -> bool;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.variant(a,b)))]
    fn member(&self, a: TypeHandle, b: TypeHandle) -> Option<usize>;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Movement {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
        out matches Some(p) ==> p.carries(*layouts,*types,from.present,into.present) && from.absent.le(into.absent),
        out is None ==> (from.absent.le(into.absent) ==> forall |p:Payload| !#[trigger] p.carries(*layouts,*types,from.present,into.present))))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.accepts(old(w).table(),*types,mode,v.image()),
        ensures out.is_ok()==self.executable(old(w).table(),*types,mode),
            out matches Ok(y) ==> self.delivers(old(w).table(),*types,mode,v.image(),y.image()),
            out matches Err(y) ==> y==v && *final(w)==*old(w)))]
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {reveal_with_fuel(Bits::read,3);}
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

#[cfg(not(verus_keep_ghost))]
pub trait Machine {
    type Table: Layouts;
}

#[cfg(not(verus_keep_ghost))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures *out==self.table()))]
    fn layouts(&self) -> &Self::Table;
    type Value: Operand;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.image()==op.perform(v.image())))]
    fn apply(&mut self, op: Operation, v: Self::Value) -> Self::Value;
}

pub trait Control: Write {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.image()==v.image().branch(test,translated,target)))]
    fn guard(
        &mut self,
        v: Self::Value,
        test: crate::Absent,
        translated: crate::Absent,
        target: TypeHandle,
    ) -> Self::Value;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.image()==v.image().join(target,present)))]
    fn close(self, v: Self::Value, target: TypeHandle, present: bool) -> Self::Value;
}

impl Payload {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.1==!(self is Empty),out.0.image()==self.act(source,target,v.image())))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires v.image().ty==source,
        !(v.image().bits is Bypass || v.image().bits is Fault),
        ensures out.image()==(Image{code:self.act(source,into,v.image()).code,..Operation::Map(OptionalMap{states,source,target,payload:self}).perform(v.image())})))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.snapshot(v.origin(),ty)))]
    fn import(self, v: Self::Value, ty: TypeHandle) -> Self::Value;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.origin()==v.origin()))]
    fn graph(&mut self, v: Self::Value) -> Self::Value;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.instruction()==(v.origin(),ty,decoder)))]
    fn decode(self, v: Self::Value, ty: TypeHandle, decoder: Decoder) -> Self::Value;
}

impl<T, V> Crossing<T, V> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.inhabits(writer.table(),*types,v.image()),
        ensures out matches Some(y) && self.observed::<W>(writer,*types,v,y)))]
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
