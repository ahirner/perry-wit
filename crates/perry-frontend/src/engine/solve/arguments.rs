use super::{
    TemplateId, Ty, TypeTable,
    arithmetic::Expression,
    body::{Effect, Summary},
    member::{Key, Port},
    property::{Property, Provenance, Value},
    root::Contract,
};
use crate::engine::types::Aggregate;
use crate::engine::{
    relation::{LOCAL_LIMIT, Place, Register},
    types::TyKind,
};

impl Summary {
    pub(super) fn adapt(
        &mut self,
        t: &TypeTable,
        callee: TemplateId,
        observer: Option<TemplateId>,
        contract: Option<Contract>,
        body: &Summary,
    ) -> bool {
        let inputs = match contract {
            Some(c) => {
                let mut v = Vec::new();
                v.extend_from_slice(t.ty_slice(c.params));
                v
            }
            None => {
                let mut v = Vec::with_capacity(body.arity as usize);
                for i in 0..body.arity as usize {
                    let ty = body.requests[i];
                    v.push(if ty == Ty::OPEN { Ty::DYNAMIC } else { ty });
                }
                v
            }
        };
        let arity = inputs.len();
        if !self.expand(t, inputs, 0)
            || self.requests.len()
                >= LOCAL_LIMIT as usize
                    - (body.asynchronous as usize)
                    - (observer.is_some() as usize)
        {
            return false;
        }
        let mut arguments = Vec::with_capacity(arity);
        for i in 0..arity {
            arguments.push(i as Register);
        }
        let result = self.call(super::body::Callee::Direct(callee), arguments, None, None);
        let result = if body.asynchronous {
            self.resume(result, super::body::Suspension::Forward)
        } else {
            result
        };
        let result = if let Some(id) = observer {
            self.call(super::body::Callee::Direct(id), vec![result], None, None)
        } else {
            result
        };
        self.effects.push(Effect::Copy(result, Place::Result));
        self.asynchronous = body.asynchronous;
        self.contract = contract;
        true
    }

    pub(super) fn import(&mut self, t: &TypeTable, contract: Contract, asynchronous: bool) -> bool {
        let mut inputs = Vec::new();
        inputs.extend_from_slice(t.ty_slice(contract.params));
        let n = inputs.len();
        if n >= LOCAL_LIMIT as usize {
            return false;
        }
        inputs.push(contract.result);
        if !self.expand(t, inputs, n) {
            return false;
        }
        self.arity = n as u32;
        self.contract = Some(contract);
        self.asynchronous = asynchronous;
        self.effects.push(Effect::Copy(self.arity, Place::Result));
        true
    }

    fn expand(&mut self, t: &TypeTable, mut inputs: Vec<Ty>, first: usize) -> bool {
        let mut i = first;
        while i < inputs.len() {
            if inputs.len() >= LOCAL_LIMIT as usize {
                return false;
            }
            let reg = i as Register;
            let ty = inputs[i];
            let kind = t.kind(ty);
            match kind {
                TyKind::Union(_) => {}
                TyKind::Fixed(_)
                | TyKind::Indexed { .. }
                | TyKind::Promise(..)
                | TyKind::Native(_) => self.effects.push(Effect::Allocate(reg, ty)),
                TyKind::Open | TyKind::Dynamic => self.effects.push(Effect::Compute(
                    Expression::Constant(Value {
                        ty,
                        origin: Provenance::Open,
                    }),
                    reg,
                )),
                _ => self.effects.push(Effect::Compute(
                    Expression::Constant(Value::scalar(ty)),
                    reg,
                )),
            }
            let n = match kind {
                TyKind::Union(s) | TyKind::Fixed(Aggregate::Tuple(s)) => t.ty_slice(s).len(),
                TyKind::Fixed(Aggregate::Array(_)) => 1,
                TyKind::Fixed(Aggregate::Record(props)) | TyKind::Indexed { props, .. } => {
                    t.object_slice(props).len()
                }
                _ => 0,
            };
            if n >= LOCAL_LIMIT as usize - inputs.len() {
                return false;
            }
            for j in 0..n {
                let child = inputs.len() as Register;
                let (ty, key, optional) = match kind {
                    TyKind::Fixed(Aggregate::Record(props)) | TyKind::Indexed { props, .. } => {
                        let f = t.object_slice(props)[j];
                        (f.ty, Some(Property::Field(f.name)), f.optional)
                    }
                    TyKind::Fixed(Aggregate::Array(x)) => (x, Some(Property::Element), false),
                    TyKind::Fixed(Aggregate::Tuple(s)) => {
                        (t.ty_slice(s)[j], Some(Property::Item(j as u32)), false)
                    }
                    TyKind::Union(s) => (t.ty_slice(s)[j], None, false),
                    _ => unreachable!(),
                };
                inputs.push(ty);
                if optional {
                    self.effects.push(Effect::Compute(
                        Expression::Constant(Value::scalar(Ty::VOID)),
                        child,
                    ));
                }
                match key {
                    Some(k) => self.member(reg, Key::Fixed(k), Port::Write(child)),
                    None => self.effects.push(Effect::Copy(child, Place::Local(reg))),
                }
            }
            i += 1;
        }
        if i >= LOCAL_LIMIT as usize {
            return false;
        }
        self.entry = self.effects.len();
        self.requests = inputs;
        true
    }
}
