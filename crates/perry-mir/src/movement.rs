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
    Empty,
    Map(OptionalMap),
    Steps {
        prepare: Option<Prepare>,
        action: Option<Step>,
        wrap: Option<TypeHandle>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prepare {
    Box(TypeHandle),
    Float(TypeHandle),
}

impl Packing {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns Self::only(action)))]
    pub fn only(action: Option<Step>) -> Self {
        Self::Steps {
            prepare: None,
            action,
            wrap: None,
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
            return Some(Packing::only(Some(Step::Integer(self.target))));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {reveal_with_fuel(Bits::read,3);}
        let direct = self.packing(layouts, types);
        if self.target == types.never
            || self.target == types.dynamic
            || (self.source != types.dynamic && direct.is_some())
        {
            return direct;
        }
        let prepare = if self.source == types.dynamic {
            None
        } else {
            Some(Prepare::Box(types.dynamic))
        };
        let number = if self.target == types.integer {
            Some(types.number)
        } else {
            None
        };
        Some(Packing::Steps {
            prepare,
            action: Some(Step::Open(self.target, number)),
            wrap: None,
        })
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.preserves(*layouts,*types,out)))]
    pub fn packing(self, layouts: &impl Layouts, types: &RegisterTypes) -> Option<Packing> {
        if self.source == self.target {
            return Some(Packing::only(None));
        }
        if self.target == types.dynamic {
            return Some(Packing::only(Some(Step::Graph(self.target))));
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {assert(payload.carries(*layouts,*types,a,b));reveal_with_fuel(Bits::read,3);}
        let target = self.target;
        if let Some(states) = from.absent {
            return Some(match payload {
                Payload::Keep => Packing::only(Some(Step::Extend(target))),
                _ => Packing::Map(OptionalMap {
                    states,
                    source: a,
                    target,
                    payload,
                }),
            });
        }
        let wrap = if into.absent.is_some() {
            Some(target)
        } else {
            None
        };
        Some(payload.steps(a, b, wrap))
    }
}

#[cfg(not(verus_keep_ghost))]
pub trait Machine {
    type Table: Layouts;
}

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Operand;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    Graph(TypeHandle),
    Open(TypeHandle, Option<TypeHandle>),
    Float(TypeHandle),
    Integer(TypeHandle),
    View(TypeHandle),
    Inject(usize, TypeHandle),
    Wrap(TypeHandle),
    Extend(TypeHandle),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OptionalMap {
    pub states: crate::Absence,
    pub source: TypeHandle,
    pub target: TypeHandle,
    pub payload: Payload,
}

pub enum Operation {
    Apply(Step),
    Map(OptionalMap),
}

pub trait Write {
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.plan(from,into,wrap)))]
    fn steps(self, from: TypeHandle, into: TypeHandle, wrap: Option<TypeHandle>) -> Packing {
        let mut prepare = None;
        let action = match self {
            Payload::Empty => return Packing::Empty,
            Payload::Keep => None,
            Payload::Number => Some(Step::Float(into)),
            Payload::View => Some(Step::View(into)),
            Payload::Boxed => Some(Step::Graph(into)),
            Payload::Inject { case, payload } => {
                if from != payload {
                    prepare = Some(Prepare::Float(payload));
                }
                Some(Step::Inject(case, into))
            }
        };
        Packing::Steps {
            prepare,
            action,
            wrap,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires v.image().ty==source,
        !(v.image().bits is Bypass || v.image().bits is Fault),
        ensures out.image()==(Image{code:self.plan(source,into,None).run_on(v.image()).code,..Operation::Map(OptionalMap{states,source,target,payload:self}).perform(v.image())})))]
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
        let (p, present) = self.steps(source, into, None).run(&mut w, v);
        w.close(p, target, present)
    }
}

impl Packing {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.1==!(self is Empty),out.0.image()==self.run_on(v.image())))]
    fn run<W: Write>(self, w: &mut W, mut v: W::Value) -> (W::Value, bool) {
        let (prepare, action, wrap) = match self {
            Self::Empty => return (v, false),
            Self::Map(m) => return (w.apply(Operation::Map(m), v), true),
            Self::Steps {
                prepare,
                action,
                wrap,
            } => (prepare, action, wrap),
        };
        if let Some(pre) = prepare {
            v = w.apply(
                Operation::Apply(match pre {
                    Prepare::Float(t) => Step::Float(t),
                    Prepare::Box(t) => Step::Graph(t),
                }),
                v,
            );
        }
        if let Some(s) = action {
            v = w.apply(Operation::Apply(s), v);
        }
        if let Some(t) = wrap {
            v = w.apply(Operation::Apply(Step::Wrap(t)), v);
        }
        (v, true)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.is_some()==!(self is Empty),out matches Some(x) ==> x.image()==self.run_on(v.image())))]
    pub fn write<W: Write>(self, mut w: W, v: W::Value) -> Option<W::Value> {
        let (y, present) = self.run(&mut w, v);
        if present { Some(y) } else { None }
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
        if let Some(p) = edge.packing(layouts, types) {
            return p.write(writer.direct(), v);
        }
        Some(if input {
            writer.import(v, self.target)
        } else {
            let graph = writer.graph(v);
            writer.decode(graph, self.target, Decoder::Wire)
        })
    }
}
