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
pub enum Packing {
    Alias,
    RecoverInteger(Movement),
    Open {
        read: Movement,
        graph: Option<TypeHandle>,
        number: Option<TypeHandle>,
    },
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.promise_type(h)))]
    fn promise(&self, h: TypeHandle) -> TypeHandle;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.shape(h)))]
    fn carrier(&self, h: TypeHandle) -> Carrier<TypeHandle>;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.shared(a,b)))]
    fn compatible(&self, a: TypeHandle, b: TypeHandle) -> bool;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.variant(a,b)))]
    fn member(&self, a: TypeHandle, b: TypeHandle) -> Option<usize>;
}

impl Movement {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.reads(*layouts,*types,*access,out)))]
    pub fn reading<T>(
        self,
        layouts: &impl Layouts,
        types: &RegisterTypes,
        access: &crate::site::Access<T>,
    ) -> Option<Packing> {
        if matches!(access, crate::site::Access::Direct)
            && self.source == types.number
            && self.target == types.integer
            && self.source != self.target
            && self.source != types.dynamic
        {
            return Some(Packing::RecoverInteger(self));
        }
        let direct = self.packing(layouts, types);
        if self.target == types.never
            || self.target == types.dynamic
            || (self.source != types.dynamic && direct.is_some())
        {
            return direct;
        }
        let graph = if self.source == types.dynamic {
            None
        } else {
            Some(types.dynamic)
        };
        let number = if self.target == types.integer {
            Some(types.number)
        } else {
            None
        };
        Some(Packing::Open {
            read: self,
            graph,
            number,
        })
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
pub trait Machine {
    type Table: Layouts;
}

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Operand;

pub enum Step {
    Graph(TypeHandle),
    Open(TypeHandle, Option<TypeHandle>),
    Float(TypeHandle),
    Integer(TypeHandle),
    View(TypeHandle),
    Inject(usize, TypeHandle),
    Wrap(TypeHandle),
    Extend(TypeHandle),
    Map {
        states: crate::Absence,
        source: TypeHandle,
        target: TypeHandle,
        payload: Payload,
    },
}

pub trait Write {
    type Value: Operand;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.image()==op.perform(v.image())))]
    fn apply(&mut self, op: Step, v: Self::Value) -> Self::Value;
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires v.image().ty==from || v.image().bits is Bypass,
        ensures out.1==!(self is Empty),
            out.0.image()==self.compiled(v.image(),from,into)))]
    fn present<W: Write>(
        self,
        w: &mut W,
        v: W::Value,
        from: TypeHandle,
        into: TypeHandle,
    ) -> (W::Value, bool) {
        let p = match self {
            Payload::Keep => v,
            Payload::Empty => return (v, false),
            Payload::Number => w.apply(Step::Float(into), v),
            Payload::View => w.apply(Step::View(into), v),
            Payload::Boxed => w.apply(Step::Graph(into), v),
            Payload::Inject { case, payload } => {
                let x = if from == payload {
                    v
                } else {
                    w.apply(Step::Float(payload), v)
                };
                w.apply(Step::Inject(case, into), x)
            }
        };
        (p, true)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires v.image().ty==source,
        !(v.image().bits is Bypass || v.image().bits is Fault),
        ensures out.image()==(Image{code:self.compiled(v.image(),source,into).code,..(Step::Map{states,source,target,payload:self}).perform(v.image())})))]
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
        #[cfg(verus_keep_ghost)]
        proof_decl! { reveal_with_fuel(Step::perform,3); }
        if states.admits(Undefined) {
            v = w.guard(v, Undefined, Undefined, target);
            v = w.guard(v, Omitted, Omitted, target);
        }
        if states.admits(Null) {
            v = w.guard(v, Null, Null, target);
        }
        let (p, present) = self.present(&mut w, v, source, into);
        w.close(p, target, present)
    }
}

impl Packing {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.admits(v.image(),target),
        ensures out matches Some(x) && self.recovers(v.image(),target,x.image())))]
    pub fn write<W: Write>(self, mut w: W, v: W::Value, target: TypeHandle) -> Option<W::Value> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { reveal_with_fuel(Bits::read,3); reveal_with_fuel(Step::perform,3); }
        if let Self::Open { graph, number, .. } = self {
            let v = match graph {
                Some(t) => w.apply(Step::Graph(t), v),
                None => v,
            };
            return Some(w.apply(Step::Open(target, number), v));
        }
        if let Self::RecoverInteger(_) = self {
            return Some(w.apply(Step::Integer(target), v));
        }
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
        if let Some(states) = from.absent {
            return Some(match payload {
                Payload::Keep => w.apply(Step::Extend(target), v),
                _ => w.apply(
                    Step::Map {
                        states,
                        source: from.present,
                        target,
                        payload,
                    },
                    v,
                ),
            });
        }
        let (p, valid) = payload.present(&mut w, v, from.present, into.present);
        if !valid {
            return None;
        }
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
    type Value: Operand;
    type Writer: Write<Value = Self::Value>;
    fn direct(self) -> Self::Writer;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures *out==self.table()))]
    fn layouts(&self) -> &Self::Table;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.snapshot(v.origin(),ty)))]
    fn import(self, v: Self::Value, ty: TypeHandle) -> Self::Value;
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.inhabits(writer.table(),*types,v.image()),
        ensures out matches Some(y) && self.observed::<W>(writer,*types,v,y)))]
    pub fn send<W: Projection>(
        &self,
        writer: W,
        v: W::Value,
        types: &RegisterTypes,
    ) -> Option<W::Value> {
        match self.transport(writer.layouts(), types) {
            Transport::Direct(p) => p.write(writer.direct(), v, self.target),
            Transport::Import => Some(writer.import(v, self.target)),
            Transport::Export => Some(self.project(writer, v)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
        readback::<W::Reader>(out.instruction(), v.origin(), self.target)))]
    pub fn project<W: Projection>(&self, mut writer: W, v: W::Value) -> W::Value {
        let graph = writer.graph(v);
        writer.decode(graph, self.target, Decoder::Wire)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.delivers(*layouts,*types,out)))]
    pub fn transport(&self, layouts: &impl Layouts, types: &RegisterTypes) -> Transport {
        let edge = Movement {
            source: self.source,
            target: self.target,
        };
        if matches!(self.port, Wire::Parameter(_) | Wire::Reply)
            && self.source != self.target
            && (self.target == types.dynamic
                || layouts.carrier(self.target).present == types.dynamic)
        {
            return Transport::Import;
        }
        match edge.packing(layouts, types) {
            Some(p) => Transport::Direct(p),
            None => match self.port {
                Wire::Parameter(_) | Wire::Reply => Transport::Import,
                Wire::Result | Wire::Argument(_) => Transport::Export,
            },
        }
    }
}
